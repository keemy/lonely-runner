#!/usr/bin/env python3
"""Campaign E Wave E1 CUDA microarchitecture, SASS, WDDM pipeline & parity probe harness.

Safely isolates Track G CUDA benchmarks on remote fleet workers (`cafe-1`, `office-1`):
- Offline `nvcc --ptxas-options=-v` + `cuobjdump --dump-sass` probes run on `cafe-1` without
  disturbing live fleet workers.
- Isolated CUDA A/B benchmarks and 8/8 parity runs suspend ONLY `lr_tree_pure.exe` via Win32
  `NtSuspendProcess` inside a `try/finally` block that unconditionally calls `NtResumeProcess`,
  keeping `LRFleetWorker` alive with zero lost work.

Supported actions:
  --action bench       Run isolated 8-prime Track G benchmark (exact PROD_SOLVER_ENV) & save JSON.
  --action parity      Verify 8/8 bit-exact 128-bit l1_hash parity vs local --ref-cpu.
  --action check-fleet Verify LRFleetWorker and advancing lr_tree_pure.exe CPU across all 3 PCs.
  --action probe-sass  Run offline ptxas/cuobjdump SASS opcode analysis on cafe-1.
  --action compare     Compare candidate benchmark JSON against baseline benchmark JSON.
  --action waterfall   Print Markdown ablation table across multiple saved benchmark JSONs.

Python 3.9+ stdlib only.
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "scripts"))
import bench_solver_1_5x as bench  # noqa: E402


PS_SUSPEND_RESUME = r"""
$code = @"
using System;
using System.Runtime.InteropServices;
public static class ProcPause {
    [DllImport("ntdll.dll")] public static extern int NtSuspendProcess(IntPtr h);
    [DllImport("ntdll.dll")] public static extern int NtResumeProcess(IntPtr h);
    [DllImport("kernel32.dll")] public static extern IntPtr OpenProcess(uint a, bool b, int pid);
    [DllImport("kernel32.dll")] public static extern bool CloseHandle(IntPtr h);
    public static int Act(int pid, bool suspend) {
        IntPtr h = OpenProcess(0x0800, false, pid);
        if (h == IntPtr.Zero) return -1;
        int rc = suspend ? NtSuspendProcess(h) : NtResumeProcess(h);
        CloseHandle(h);
        return rc;
    }
}
"@
Add-Type -TypeDefinition $code -ErrorAction SilentlyContinue
$procs = Get-Process -Name "lr_tree_pure" -ErrorAction SilentlyContinue
foreach ($p in $procs) {
    $rc = [ProcPause]::Act($p.Id, $SUSPEND_BOOL)
    Write-Output ("PID=" + $p.Id + " RC=" + $rc)
}
"""


def run_remote_ps(host: str, ps_script: str, timeout: int = 20) -> str:
    enc = base64.b64encode(ps_script.encode("utf-16le")).decode("ascii")
    p = subprocess.run(
        [
            "ssh",
            "-o",
            "BatchMode=yes",
            "-o",
            "ConnectTimeout=10",
            host,
            "powershell",
            "-NoProfile",
            "-EncodedCommand",
            enc,
        ],
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    return p.stdout.strip()


def set_cherry_pause(host: str, suspend: bool) -> str:
    ps = PS_SUSPEND_RESUME.replace("$SUSPEND_BOOL", "$true" if suspend else "$false")
    return run_remote_ps(host, ps, timeout=20)


def check_fleet() -> int:
    print("=== Fleet Worker Health Check (cafe-1, cafe-2, office-1) ===")
    ok_all = True
    ps = (
        "$t = (schtasks /Query /TN LRFleetWorker /FO LIST 2>&1 | Select-String 'Status:' | Out-String).Trim();"
        "$p1 = Get-Process -Name 'lr_tree_pure' -ErrorAction SilentlyContinue | Select-Object -First 1;"
        "$c1 = if ($p1) { [math]::Round($p1.CPU, 2) } else { -1 };"
        "Start-Sleep -Milliseconds 600;"
        "$p2 = Get-Process -Name 'lr_tree_pure' -ErrorAction SilentlyContinue | Select-Object -First 1;"
        "$c2 = if ($p2) { [math]::Round($p2.CPU, 2) } else { -1 };"
        "$py = (Get-Process -Name 'python' -ErrorAction SilentlyContinue | Measure-Object).Count;"
        "Write-Output (\"TASK=\" + $t + \" | PY=\" + $py + \" | CHERRY_CPU=\" + $c1 + \"->\" + $c2)"
    )
    for host in ("cafe-1", "cafe-2", "office-1"):
        out = run_remote_ps(host, ps, timeout=20)
        print(f"  {host:8s}: {out}")
        if "Running" not in out or "PY=0" in out:
            ok_all = False
    return 0 if ok_all else 1


def probe_sass(tag: str, archs: str, nws: str, defines: List[str]) -> int:
    args_str = " ".join(defines)
    cmd = f"python C:\\Users\\user\\lr-e1-cuda\\e1_nvcc_probe.py {tag} {archs} {nws} {args_str}"
    p = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "cafe-1", cmd],
        text=True,
        timeout=240,
    )
    return p.returncode


def summarize_results(results: List[Dict[str, Any]]) -> Dict[str, float]:
    ws = [float(r["solver_time_s"]) for r in results]
    gs = [float(r["gpu_total_ms"] or 0.0) / 1000.0 for r in results]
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
        f"{'b_gmps':>7s} {'c_gmps':>7s}"
    )
    print(hdr)
    print("-" * len(hdr))
    bw, cw, bg, cg = [], [], [], []
    for cid in ids:
        br, cr = bmap[cid], cmap[cid]
        bws, cws = float(br["solver_time_s"]), float(cr["solver_time_s"])
        bgm, cgm = float(br["gpu_total_ms"] or 0.0), float(cr["gpu_total_ms"] or 0.0)
        bng, cng = max(0.0, bws * 1000.0 - bgm), max(0.0, cws * 1000.0 - cgm)
        bw.append(bws)
        cw.append(cws)
        bg.append(bgm / 1000.0)
        cg.append(cgm / 1000.0)
        bmps = (br["gpu_nodes"] / (bgm / 1000.0) / 1e6) if bgm > 0 else 0.0
        cmps = (cr["gpu_nodes"] / (cgm / 1000.0) / 1e6) if cgm > 0 else 0.0
        print(
            f"{cid:<10s} {int(cr['nw']):>2d} {bws:>7.3f} {cws:>7.3f} {bws/cws:>5.3f}x "
            f"{bgm:>7.1f} {cgm:>7.1f} {bgm/cgm:>5.3f}x {bng:>6.0f} {cng:>6.0f} "
            f"{bmps:>7.2f} {cmps:>7.2f}"
        )
    print("-" * len(hdr))
    print(
        f"WALL sum: {sum(bw):.3f}s -> {sum(cw):.3f}s ({sum(bw)/sum(cw):.3f}x) | "
        f"gm: {bench.geometric_mean(bw):.4f}s -> {bench.geometric_mean(cw):.4f}s "
        f"({bench.geometric_mean(bw)/bench.geometric_mean(cw):.3f}x)"
    )
    print(
        f"GPU  sum: {sum(bg):.3f}s -> {sum(cg):.3f}s ({sum(bg)/sum(cg):.3f}x) | "
        f"gm: {bench.geometric_mean(bg):.4f}s -> {bench.geometric_mean(cg):.4f}s "
        f"({bench.geometric_mean(bg)/bench.geometric_mean(cg):.3f}x)"
    )
    print(
        f"NONGPU  : {sum(bw)-sum(bg):.3f}s -> {sum(cw)-sum(cg):.3f}s "
        f"({((sum(cw)-sum(cg)) - (sum(bw)-sum(bg))):+.3f}s)"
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
    print("| Variant | `wall_sum` | `wall_gm` | `gpu_sum` | `gpu_gm` | `non_gpu` | Wall Speedup | GPU Speedup |")
    print("|---|---:|---:|---:|---:|---:|---:|---:|")
    for label, s in rows:
        wspd = b["wall_sum"] / s["wall_sum"]
        gspd = b["gpu_sum"] / s["gpu_sum"]
        print(
            f"| {label} | {s['wall_sum']:.3f}s | {s['wall_gm']:.4f}s | {s['gpu_sum']:.3f}s | "
            f"{s['gpu_gm']:.4f}s | {s['non_gpu_sum']:.3f}s | **{wspd:.3f}x** | {gspd:.3f}x |"
        )
    return 0


def run_isolated_bench(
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

    results: List[Dict[str, Any]] = []
    pause_msg = set_cherry_pause(host, True)
    print(f"[{host}] Suspended cherry workers: {pause_msg or 'none'}")
    try:
        time.sleep(0.3)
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
            f"non_gpu_sum={s['non_gpu_sum']:.3f}s ({s['non_gpu_sum'] / s['wall_sum'] * 100:.1f}%)"
        )
    finally:
        res_msg = set_cherry_pause(host, False)
        print(f"[{host}] Resumed cherry workers: {res_msg or 'none'}")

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


def main() -> int:
    ap = argparse.ArgumentParser(description="Campaign E Wave E1 CUDA microarchitecture probe harness")
    ap.add_argument(
        "--action",
        required=True,
        choices=("bench", "parity", "check-fleet", "probe-sass", "compare", "waterfall"),
    )
    ap.add_argument("--host", default="cafe-1", choices=("cafe-1", "office-1"))
    ap.add_argument("--bin", default="", help="Remote solver binary path")
    ap.add_argument("--cases", default="", help="Comma-separated Track G case IDs (empty = all 8)")
    ap.add_argument("--threads", type=int, default=19)
    ap.add_argument("--gpu-pct", type=int, default=95)
    ap.add_argument("--env", action="append", default=[], help="Extra KEY=VAL env override")
    ap.add_argument("--no-debug", action="store_true", help="Omit LR_GPU_DEBUG=1")
    ap.add_argument("--out-json", default="")
    ap.add_argument("--ref-cpu", default="tools/solver/target/release/lr-solver")
    ap.add_argument("--tag", default="probe")
    ap.add_argument("--archs", default="sm_120,sm_86")
    ap.add_argument("--nws", default="nw12,nw14,nw16")
    ap.add_argument("--define", action="append", default=[], help="nvcc -D macro for probe-sass")
    ap.add_argument("--base", default="", help="Baseline JSON for --action compare")
    ap.add_argument("--cand", default="", help="Candidate JSON for --action compare")
    ap.add_argument("--item", action="append", default=[], help="label=path.json for --action waterfall")
    args = ap.parse_args()

    if args.action == "check-fleet":
        return check_fleet()
    if args.action == "probe-sass":
        return probe_sass(args.tag, args.archs, args.nws, args.define)
    if args.action == "compare":
        return compare_jsons(args.base, args.cand)
    if args.action == "waterfall":
        return print_waterfall(args.item)

    env_overrides: Dict[str, str] = {}
    for kv in args.env:
        if "=" not in kv:
            raise ValueError(f"Expected KEY=VAL, got {kv!r}")
        k, v = kv.split("=", 1)
        env_overrides[k] = v

    bin_path = args.bin or bench.default_binary_for_mode(args.host)

    if args.action == "parity":
        ref_bin = args.ref_cpu or bench.default_local_binary()
        if not os.path.exists(ref_bin):
            ref_bin = bench.default_local_binary()
        pause_msg = set_cherry_pause(args.host, True)
        print(f"[{args.host}] Suspended cherry workers for parity: {pause_msg or 'none'}")
        try:
            time.sleep(0.3)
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
            res_msg = set_cherry_pause(args.host, False)
            print(f"[{args.host}] Resumed cherry workers: {res_msg or 'none'}")

    cases = list(bench.BENCH_SUITE)
    if args.cases:
        want = {x.strip() for x in args.cases.split(",") if x.strip()}
        cases = [c for c in cases if c["id"] in want]
        if not cases:
            raise ValueError(f"No Track G cases matched {args.cases!r}")

    run_isolated_bench(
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
