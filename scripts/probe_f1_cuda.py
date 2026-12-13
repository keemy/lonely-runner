#!/usr/bin/env python3
"""Campaign F Wave F1 CUDA microarchitecture, SASS, host-GPU pipeline & parity probe harness.

Safely runs reproducible Track G CUDA benchmarks, offline ptxas/nvdisasm SASS spill audits,
and 8/8 bit-exact 128-bit l1_hash parity checks on `cafe-1` (`RTX 5060 Ti sm_120`):
- Creates/removes `%USERPROFILE%\\.f1_cafe1_timing.lock` inside `try/finally` around every
  active `cafe-1` timing window so concurrent staging builds coordinate cleanly.
- Never touches live `lr-fleet\\lr-solver-fast.exe` or fleet boxes running `k = 17` work.

Supported actions:
  --action bench        Run 8-prime Track G benchmark (exact PROD_SOLVER_ENV) & save JSON.
  --action ab           Run per-prime interleaved A/B (A, B[, B, A]) benchmark on cafe-1.
  --action parity       Verify 8/8 bit-exact 128-bit l1_hash parity vs local --ref-cpu.
  --action probe-sass   Run offline nvcc --ptxas-options=-v + nvdisasm -g spill audit on cafe-1.
  --action compare      Compare candidate benchmark JSON against baseline benchmark JSON.
  --action waterfall    Print Markdown ablation table across multiple saved benchmark JSONs.
  --action hybrid-bench Run quick `lr_hybrid.exe --gpu` profile benchmark on cafe-1.

Python 3.9+ stdlib only.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "scripts"))
import bench_solver_1_5x as bench  # noqa: E402

DEFAULT_STAGE_BIN = r"%USERPROFILE%\lr-f1-cuda\target\release\lr-solver.exe"
DEFAULT_HYBRID_BIN = r"%USERPROFILE%\lr-f1-cuda\target\release\lr_hybrid.exe"


def ssh_run(host: str, cmd: str, timeout: int = 180) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", host, cmd],
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def set_timing_lock(host: str, acquire: bool) -> None:
    if host != "cafe-1":
        return
    if acquire:
        ssh_run(
            host,
            r'cmd /c "echo f1-cuda-microarch>%USERPROFILE%\.f1_cafe1_timing.lock"',
            timeout=15,
        )
    else:
        ssh_run(
            host,
            r'cmd /c "if exist %USERPROFILE%\.f1_cafe1_timing.lock del /q %USERPROFILE%\.f1_cafe1_timing.lock"',
            timeout=15,
        )


def wait_no_compiler(host: str, max_wait_s: int = 120) -> None:
    if host != "cafe-1":
        return
    t0 = time.monotonic()
    while time.monotonic() - t0 < max_wait_s:
        p = ssh_run(
            host,
            r'cmd /c "tasklist /NH /FI "IMAGENAME eq nvcc.exe" & tasklist /NH /FI "IMAGENAME eq cargo.exe" & tasklist /NH /FI "IMAGENAME eq cl.exe""',
            timeout=15,
        )
        out = p.stdout.lower()
        if "nvcc.exe" not in out and "cargo.exe" not in out and "cl.exe" not in out:
            return
        time.sleep(2.0)


def summarize_results(results: List[Dict[str, Any]]) -> Dict[str, float]:
    ws = [float(r["solver_time_s"]) for r in results]
    gs = [float(r["gpu_total_ms"] or 0.0) / 1000.0 for r in results]
    nodes = [int(r["total_nodes"]) for r in results]
    gpu_nodes = [int(r["gpu_nodes"]) for r in results]
    wall_sum = sum(ws)
    gpu_sum = sum(gs)
    wall_gm = bench.geometric_mean(ws)
    gpu_gm = bench.geometric_mean([max(x, 1e-6) for x in gs])
    return {
        "wall_sum": wall_sum,
        "wall_gm": wall_gm,
        "gpu_sum": gpu_sum,
        "gpu_gm": gpu_gm,
        "non_gpu_sum": wall_sum - gpu_sum,
        "total_nodes": float(sum(nodes)),
        "gpu_nodes": float(sum(gpu_nodes)),
    }


def compare_jsons(base_path: str, cand_path: str) -> int:
    with open(base_path, "r", encoding="utf-8") as f:
        base_d = json.load(f)
    with open(cand_path, "r", encoding="utf-8") as f:
        cand_d = json.load(f)
    bmap = {r["id"]: r for r in base_d["results"]}
    cmap = {r["id"]: r for r in cand_d["results"]}
    ids = [r["id"] for r in cand_d["results"] if r["id"] in bmap]
    hdr = (
        f"{'case':<10s} {'nw':>2s} {'base_w':>7s} {'cand_w':>7s} {'w_spd':>6s} "
        f"{'base_g':>7s} {'cand_g':>7s} {'g_spd':>6s} {'b_ng':>6s} {'c_ng':>6s} "
        f"{'b_gmps':>7s} {'c_gmps':>7s} {'dN%':>6s}"
    )
    print(hdr)
    print("-" * len(hdr))
    bw, cw, bg, cg = [], [], [], []
    bn_tot, cn_tot = 0, 0
    for cid in ids:
        br, cr = bmap[cid], cmap[cid]
        bws, cws = float(br["solver_time_s"]), float(cr["solver_time_s"])
        bgm, cgm = float(br["gpu_total_ms"] or 0.0), float(cr["gpu_total_ms"] or 0.0)
        bng, cng = max(0.0, bws * 1000.0 - bgm), max(0.0, cws * 1000.0 - cgm)
        bw.append(bws)
        cw.append(cws)
        bg.append(bgm / 1000.0)
        cg.append(cgm / 1000.0)
        bn_tot += int(br["total_nodes"])
        cn_tot += int(cr["total_nodes"])
        bmps = (br["gpu_nodes"] / (bgm / 1000.0) / 1e6) if bgm > 0 else 0.0
        cmps = (cr["gpu_nodes"] / (cgm / 1000.0) / 1e6) if cgm > 0 else 0.0
        dn_pct = ((cr["total_nodes"] - br["total_nodes"]) / max(1, br["total_nodes"])) * 100.0
        gspd = (bgm / cgm) if (bgm > 0 and cgm > 0) else 0.0
        print(
            f"{cid:<10s} {int(cr['nw']):>2d} {bws:>7.3f} {cws:>7.3f} {bws/cws:>5.3f}x "
            f"{bgm:>7.1f} {cgm:>7.1f} {gspd:>5.3f}x {bng:>6.0f} {cng:>6.0f} "
            f"{bmps:>7.2f} {cmps:>7.2f} {dn_pct:>+5.1f}%"
        )
    print("-" * len(hdr))
    print(
        f"WALL sum: {sum(bw):.3f}s -> {sum(cw):.3f}s ({sum(bw)/sum(cw):.3f}x) | "
        f"gm: {bench.geometric_mean(bw):.4f}s -> {bench.geometric_mean(cw):.4f}s "
        f"({bench.geometric_mean(bw)/bench.geometric_mean(cw):.3f}x)"
    )
    if sum(bg) > 0 and sum(cg) > 0:
        print(
            f"GPU  sum: {sum(bg):.3f}s -> {sum(cg):.3f}s ({sum(bg)/sum(cg):.3f}x) | "
            f"gm: {bench.geometric_mean(bg):.4f}s -> {bench.geometric_mean(cg):.4f}s "
            f"({bench.geometric_mean(bg)/bench.geometric_mean(cg):.3f}x)"
        )
        print(
            f"NONGPU  : {sum(bw)-sum(bg):.3f}s -> {sum(cw)-sum(cg):.3f}s "
            f"({((sum(cw)-sum(cg)) - (sum(bw)-sum(bg))):+.3f}s)"
        )
    print(
        f"NODES   : {bn_tot/1e6:.2f}M -> {cn_tot/1e6:.2f}M "
        f"({(cn_tot-bn_tot)/max(1,bn_tot)*100:+.2f}%)"
    )
    return 0


def print_waterfall(specs: List[str]) -> int:
    rows: List[Tuple[str, Dict[str, float]]] = []
    for sp in specs:
        if "=" in sp:
            label, path = sp.split("=", 1)
        else:
            label, path = os.path.basename(sp), sp
        with open(path, "r", encoding="utf-8") as f:
            d = json.load(f)
        rows.append((label, summarize_results(d["results"])))
    if not rows:
        return 1
    b = rows[0][1]
    print("| Variant | `wall_sum` | `wall_gm` | `gpu_sum` | `non_gpu` | Nodes | Wall Speedup | GPU Speedup |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for label, s in rows:
        wspd = b["wall_sum"] / s["wall_sum"]
        gspd = (b["gpu_sum"] / s["gpu_sum"]) if s["gpu_sum"] > 0 else 0.0
        print(
            f"| {label} | {s['wall_sum']:.3f}s | {s['wall_gm']:.4f}s | {s['gpu_sum']:.3f}s | "
            f"{s['non_gpu_sum']:.3f}s | {s['total_nodes']/1e6:.2f}M | **{wspd:.3f}x** | {gspd:.3f}x |"
        )
    return 0


def run_bench(
    host: str,
    bin_path: str,
    cases: List[Dict[str, Any]],
    threads: int,
    gpu_pct: int,
    env_overrides: Dict[str, str],
    out_json: Optional[str],
    debug_gpu: bool = True,
) -> List[Dict[str, Any]]:
    base_env = dict(bench.PROD_SOLVER_ENV)
    if debug_gpu:
        base_env["LR_GPU_DEBUG"] = "1"
    base_env.update(env_overrides)

    wait_no_compiler(host)
    set_timing_lock(host, True)
    results: List[Dict[str, Any]] = []
    try:
        time.sleep(0.15)
        hdr = (
            f"{'case':<10s} {'nw':>2s} {'wall_s':>7s} {'gpu_ms':>7s} {'non_gpu':>7s} "
            f"{'gpu%':>5s} {'tot_M/s':>7s} {'gpu_M/s':>7s} {'nodes_M':>7s} {'cpu_M':>6s} "
            f"{'stl_it':>7s} {'bat':>4s} {'ov':>7s} {'verd':>6s}"
        )
        print(hdr)
        print("-" * len(hdr))
        for case in cases:
            res = bench.run_case(
                mode=host,
                bin_path=bin_path,
                case=case,
                threads=threads,
                gpu_pct=gpu_pct,
                base_env=base_env,
                timeout_s=180,
            )
            results.append(res)
            wall_s = float(res["solver_time_s"])
            gpu_ms = float(res["gpu_total_ms"] or 0.0)
            non_gpu_ms = max(0.0, wall_s * 1000.0 - gpu_ms)
            gpu_frac = (gpu_ms / (wall_s * 1000.0) * 100.0) if wall_s > 0 else 0.0
            tot_m = res["total_nodes"] / 1e6
            cpu_m = res["cpu_nodes"] / 1e6
            tot_mps = (res["total_nodes"] / wall_s / 1e6) if wall_s > 0 else 0.0
            gpu_mps = (res["gpu_nodes"] / (gpu_ms / 1000.0) / 1e6) if gpu_ms > 0 else 0.0
            print(
                f"{case['id']:<10s} {case['nw']:>2d} {wall_s:>7.3f} {gpu_ms:>7.1f} {non_gpu_ms:>7.1f} "
                f"{gpu_frac:>4.1f}% {tot_mps:>7.2f} {gpu_mps:>7.2f} {tot_m:>7.2f} {cpu_m:>6.2f} "
                f"{res['gpu_steal_items']:>7d} {res['gpu_batches']:>4d} {res['gpu_ov_total']:>7d} {res['verdict']:>6s}"
            )
        s = summarize_results(results)
        print("-" * len(hdr))
        print(
            f"SUMMARY ({host}): wall_sum={s['wall_sum']:.3f}s wall_gm={s['wall_gm']:.4f}s | "
            f"gpu_sum={s['gpu_sum']:.3f}s gpu_gm={s['gpu_gm']:.4f}s | "
            f"non_gpu_sum={s['non_gpu_sum']:.3f}s ({s['non_gpu_sum'] / max(s['wall_sum'], 1e-9) * 100:.1f}%) | "
            f"nodes={s['total_nodes']/1e6:.2f}M"
        )
    finally:
        set_timing_lock(host, False)

    if out_json:
        os.makedirs(os.path.dirname(os.path.abspath(out_json)), exist_ok=True)
        with open(out_json, "w", encoding="utf-8") as f:
            json.dump(
                {
                    "host": host,
                    "bin_path": bin_path,
                    "threads": threads,
                    "gpu_pct": gpu_pct,
                    "env_overrides": env_overrides,
                    "summary": summarize_results(results),
                    "results": results,
                },
                f,
                indent=2,
            )
    return results


def run_ab_interleaved(
    host: str,
    bin_a: str,
    bin_b: str,
    cases: List[Dict[str, Any]],
    threads: int,
    gpu_pct: int,
    env_overrides: Dict[str, str],
    reps: int,
    out_json: Optional[str],
    debug_gpu: bool = True,
) -> int:
    base_env = dict(bench.PROD_SOLVER_ENV)
    if debug_gpu:
        base_env["LR_GPU_DEBUG"] = "1"
    base_env.update(env_overrides)

    wait_no_compiler(host)
    set_timing_lock(host, True)
    rows: List[Dict[str, Any]] = []
    try:
        time.sleep(0.15)
        hdr = (
            f"{'case':<10s} {'nw':>2s} {'A_wall':>7s} {'B_wall':>7s} {'w_spd':>6s} "
            f"{'A_gpu':>7s} {'B_gpu':>7s} {'g_spd':>6s} {'A_gmps':>7s} {'B_gmps':>7s} "
            f"{'gmps_x':>6s} {'A_ng':>5s} {'B_ng':>5s} {'dN%':>6s}"
        )
        print(hdr)
        print("-" * len(hdr))
        aw_all, bw_all, ag_all, bg_all = [], [], [], []
        an_tot, bn_tot = 0.0, 0.0
        for case in cases:
            order = [("A", bin_a), ("B", bin_b)]
            if reps >= 2:
                order = [("A", bin_a), ("B", bin_b), ("B", bin_b), ("A", bin_a)]
            a_runs, b_runs = [], []
            for lbl, bpath in order:
                r = bench.run_case(
                    mode=host,
                    bin_path=bpath,
                    case=case,
                    threads=threads,
                    gpu_pct=gpu_pct,
                    base_env=base_env,
                    timeout_s=180,
                )
                if lbl == "A":
                    a_runs.append(r)
                else:
                    b_runs.append(r)
            aw = sum(float(r["solver_time_s"]) for r in a_runs) / len(a_runs)
            bw = sum(float(r["solver_time_s"]) for r in b_runs) / len(b_runs)
            ag = sum(float(r["gpu_total_ms"] or 0.0) for r in a_runs) / len(a_runs)
            bg = sum(float(r["gpu_total_ms"] or 0.0) for r in b_runs) / len(b_runs)
            ang = max(0.0, aw * 1000.0 - ag)
            bng = max(0.0, bw * 1000.0 - bg)
            an = sum(float(r["total_nodes"]) for r in a_runs) / len(a_runs)
            bn = sum(float(r["total_nodes"]) for r in b_runs) / len(b_runs)
            agn = sum(float(r["gpu_nodes"]) for r in a_runs) / len(a_runs)
            bgn = sum(float(r["gpu_nodes"]) for r in b_runs) / len(b_runs)
            agmps = (agn / (ag / 1000.0) / 1e6) if ag > 0 else 0.0
            bgmps = (bgn / (bg / 1000.0) / 1e6) if bg > 0 else 0.0
            aw_all.append(aw)
            bw_all.append(bw)
            ag_all.append(ag / 1000.0)
            bg_all.append(bg / 1000.0)
            an_tot += an
            bn_tot += bn
            wspd = aw / bw if bw > 0 else 0.0
            gspd = ag / bg if bg > 0 else 0.0
            gmps_x = bgmps / agmps if agmps > 0 else 0.0
            dn_pct = (bn - an) / max(1.0, an) * 100.0
            print(
                f"{case['id']:<10s} {int(case['nw']):>2d} {aw:>7.3f} {bw:>7.3f} {wspd:>5.3f}x "
                f"{ag:>7.1f} {bg:>7.1f} {gspd:>5.3f}x {agmps:>7.2f} {bgmps:>7.2f} "
                f"{gmps_x:>5.3f}x {ang:>5.0f} {bng:>5.0f} {dn_pct:>+5.1f}%"
            )
            rows.append({
                "id": case["id"], "nw": case["nw"],
                "a_wall": aw, "b_wall": bw, "a_gpu_ms": ag, "b_gpu_ms": bg,
                "a_gmps": agmps, "b_gmps": bgmps, "a_nodes": an, "b_nodes": bn,
                "a_runs": a_runs, "b_runs": b_runs,
            })
        print("-" * len(hdr))
        print(
            f"WALL sum: {sum(aw_all):.3f}s -> {sum(bw_all):.3f}s ({sum(aw_all)/sum(bw_all):.3f}x) | "
            f"gm: {bench.geometric_mean(aw_all):.4f}s -> {bench.geometric_mean(bw_all):.4f}s "
            f"({bench.geometric_mean(aw_all)/bench.geometric_mean(bw_all):.3f}x)"
        )
        if sum(bg_all) > 0.0:
            print(
                f"GPU  sum: {sum(ag_all):.3f}s -> {sum(bg_all):.3f}s ({sum(ag_all)/sum(bg_all):.3f}x) | "
                f"gm: {bench.geometric_mean(ag_all):.4f}s -> {bench.geometric_mean(bg_all):.4f}s "
                f"({bench.geometric_mean(ag_all)/bench.geometric_mean(bg_all):.3f}x)"
            )
            print(
                f"NONGPU  : {sum(aw_all)-sum(ag_all):.3f}s -> {sum(bw_all)-sum(bg_all):.3f}s "
                f"({(sum(bw_all)-sum(bg_all)) - (sum(aw_all)-sum(ag_all)):+.3f}s) | "
                f"NODES: {an_tot/1e6:.2f}M -> {bn_tot/1e6:.2f}M ({(bn_tot-an_tot)/max(1.0,an_tot)*100:+.2f}%)"
            )
        else:
            print(
                f"NODES   : {an_tot/1e6:.2f}M -> {bn_tot/1e6:.2f}M ({(bn_tot-an_tot)/max(1.0,an_tot)*100:+.2f}%)"
            )
    finally:
        set_timing_lock(host, False)
    if out_json:
        os.makedirs(os.path.dirname(os.path.abspath(out_json)), exist_ok=True)
        with open(out_json, "w", encoding="utf-8") as f:
            json.dump({"host": host, "bin_a": bin_a, "bin_b": bin_b, "reps": reps, "rows": rows}, f, indent=2)
    return 0


def probe_sass(tag: str, archs: str, nws: str, defines: List[str]) -> int:
    args_str = " ".join(defines)
    cmd = f"python %USERPROFILE%\\lr-f1-cuda\\f1_nvcc_probe.py {tag} {archs} {nws} {args_str}"
    p = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "cafe-1", cmd],
        text=True,
        timeout=240,
    )
    return p.returncode


def run_hybrid_bench(host: str, bin_path: str, threads: int, gpu_pct: int) -> int:
    # Quick representative k=16/17/18 prime hybrid --gpu profile cases
    _ = gpu_pct
    cases = [
        ("k16_p109", "15", "109", "--timeout-ms 10000"),
        ("k17_p191_t5s", "16", "191", "--shard 0/16 --timeout-ms 5000"),
        ("k18_p227_t5s", "17", "227", "--shard 0/64 --timeout-ms 5000"),
    ]
    wait_no_compiler(host)
    set_timing_lock(host, True)
    try:
        for cid, n, p, extra in cases:
            cmd = (
                f'cmd /c "set LR_GPU_DEBUG=1&&{bin_path} {n} {p} '
                f'--gpu --threads {threads} {extra} --verbose"'
            )
            t0 = time.monotonic()
            proc = ssh_run(host, cmd, timeout=30)
            dt = time.monotonic() - t0
            print(f"=== {cid} (rc={proc.returncode}, wall={dt:.3f}s) ===")
            for ln in (proc.stdout + "\n" + proc.stderr).splitlines():
                if ln.strip():
                    print("  ", ln)
    finally:
        set_timing_lock(host, False)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Campaign F Wave F1 CUDA microarchitecture probe harness")
    ap.add_argument(
        "--action",
        required=True,
        choices=("bench", "ab", "parity", "probe-sass", "compare", "waterfall", "hybrid-bench"),
    )
    ap.add_argument("--host", default="cafe-1", choices=("cafe-1",))
    ap.add_argument("--bin", default="", help="Remote solver binary path")
    ap.add_argument("--bin-a", default="", help="Baseline binary path for --action ab")
    ap.add_argument("--bin-b", default="", help="Candidate binary path for --action ab")
    ap.add_argument("--reps", type=int, default=1, help="Reps per binary in --action ab (1=A,B; 2=A,B,B,A)")
    ap.add_argument("--cases", default="", help="Comma-separated Track G case IDs (empty = all 8)")
    ap.add_argument("--threads", type=int, default=19)
    ap.add_argument("--gpu-pct", type=int, default=95)
    ap.add_argument("--env", action="append", default=[], help="Extra KEY=VAL env override")
    ap.add_argument("--no-debug", action="store_true", help="Omit LR_GPU_DEBUG=1")
    ap.add_argument("--out-json", default="")
    ap.add_argument("--ref-cpu", default="")
    ap.add_argument("--tag", default="probe")
    ap.add_argument("--archs", default="sm_120,sm_86")
    ap.add_argument("--nws", default="nw12,nw14,nw16")
    ap.add_argument("--define", action="append", default=[], help="nvcc -D macro for probe-sass")
    ap.add_argument("--base", default="", help="Baseline JSON for --action compare")
    ap.add_argument("--cand", default="", help="Candidate JSON for --action compare")
    ap.add_argument("--item", action="append", default=[], help="label=path.json for --action waterfall")
    args = ap.parse_args()

    if args.action == "probe-sass":
        return probe_sass(args.tag, args.archs, args.nws, args.define)
    if args.action == "compare":
        return compare_jsons(args.base, args.cand)
    if args.action == "waterfall":
        return print_waterfall(args.item)
    if args.action == "hybrid-bench":
        hbin = args.bin or DEFAULT_HYBRID_BIN
        return run_hybrid_bench(args.host, hbin, args.threads, args.gpu_pct)

    env_overrides: Dict[str, str] = {}
    for kv in args.env:
        if "=" not in kv:
            raise ValueError(f"Expected KEY=VAL, got {kv!r}")
        k, v = kv.split("=", 1)
        env_overrides[k] = v

    bin_path = args.bin or DEFAULT_STAGE_BIN

    if args.action == "parity":
        ref_bin = args.ref_cpu or bench.default_local_binary()
        if not os.path.exists(ref_bin):
            ref_bin = bench.default_local_binary()
        wait_no_compiler(args.host)
        set_timing_lock(args.host, True)
        try:
            time.sleep(0.15)
            return bench.run_parity_suite(
                mode=args.host,
                bin_path=bin_path,
                ref_bin_path=ref_bin,
                threads=args.threads,
                gpu_pct=args.gpu_pct,
                env_overrides=env_overrides,
                timeout_s=180,
            )
        finally:
            set_timing_lock(args.host, False)

    cases = list(bench.BENCH_SUITE)
    if args.cases:
        want = {x.strip() for x in args.cases.split(",") if x.strip()}
        cases = [c for c in cases if c["id"] in want]
        if not cases:
            raise ValueError(f"No Track G cases matched {args.cases!r}")

    if args.action == "ab":
        return run_ab_interleaved(
            host=args.host,
            bin_a=args.bin_a or r"%USERPROFILE%\lr-f1-cuda\lr-solver-e2-base.exe",
            bin_b=args.bin_b or bin_path,
            cases=cases,
            threads=args.threads,
            gpu_pct=args.gpu_pct,
            env_overrides=env_overrides,
            reps=args.reps,
            out_json=args.out_json or None,
            debug_gpu=not args.no_debug,
        )

    run_bench(
        host=args.host,
        bin_path=bin_path,
        cases=cases,
        threads=args.threads,
        gpu_pct=args.gpu_pct,
        env_overrides=env_overrides,
        out_json=args.out_json or None,
        debug_gpu=not args.no_debug,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
