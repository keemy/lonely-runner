#!/usr/bin/env python3
"""Probe, parity-verify, and benchmark hybrid CPU-prefix DUALINH/DIFIX and GPU_REM
interaction for lr-solver across the fixed Track G benchmark suite (nw12-nw16, k=18..21).

Python 3.9+ compatible, zero third-party dependencies.
"""
from __future__ import annotations

import argparse
import base64
import json
import math
import os
import re
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

# Fixed Track G benchmark suite (nw12-nw16, k=18..21).
# Each entry is chosen to complete EMPTY in ~1-8s on Metal M5 Max and CUDA sm_120
# with deterministic sharding (sd=4 for k=18..19; sd=2 + LR_SAMPLE for k=20..21).
TRACK_G_CASES: List[Dict[str, Any]] = [
    {"label": "k18_p647", "k": 18, "n": 17, "p": 647, "nw": "nw12", "steps": "2,2,2,2", "sd": 4, "shard": "5000/100000", "sample": ""},
    {"label": "k18_p701", "k": 18, "n": 17, "p": 701, "nw": "nw12", "steps": "2,2,2,2", "sd": 4, "shard": "5000/100000", "sample": ""},
    {"label": "k19_p683", "k": 19, "n": 18, "p": 683, "nw": "nw12", "steps": "2,2,2,2", "sd": 4, "shard": "10000/500000", "sample": ""},
    {"label": "k19_p701", "k": 19, "n": 18, "p": 701, "nw": "nw12", "steps": "2,2,2,2", "sd": 5, "shard": "500000/10000000", "sample": ""},
    {"label": "k20_p797", "k": 20, "n": 19, "p": 797, "nw": "nw14", "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "11:6"},
    {"label": "k20_p859", "k": 20, "n": 19, "p": 859, "nw": "nw14", "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "3:6"},
    {"label": "k21_p881", "k": 21, "n": 20, "p": 881, "nw": "nw14", "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "2:7"},
    {"label": "k21_p941", "k": 21, "n": 20, "p": 941, "nw": "nw16", "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "7:7"},
]

# Full prime (k=12..15) + shard (k=18..21) bit-exact parity cases vs minimal scalar --ref-cpu.
PARITY_CASES: List[Dict[str, Any]] = [
    {"label": "k12_p163_full", "n": 11, "p": 163, "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "", "di": 8, "grem": 5},
    {"label": "k12_p191_full", "n": 11, "p": 191, "steps": "2,2", "sd": 2, "shard": "", "sample": "", "di": 8, "grem": 5},
    {"label": "k13_p191_full", "n": 12, "p": 191, "steps": "2,2,2", "sd": 2, "shard": "", "sample": "", "di": 8, "grem": 6},
    {"label": "k14_p139_full", "n": 13, "p": 139, "steps": "2,2,2,2,7", "sd": 2, "shard": "", "sample": "", "di": 8, "grem": 6},
    {"label": "k15_p211_sh",   "n": 14, "p": 211, "steps": "2,3,5", "sd": 3, "shard": "10/500", "sample": "", "di": 9, "grem": 7},
    {"label": "k18_p647_sh",   "n": 17, "p": 647, "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "10:7", "di": 9, "grem": 8},
    {"label": "k19_p683_sh",   "n": 18, "p": 683, "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "22:8", "di": 9, "grem": 8},
    {"label": "k20_p797_sh",   "n": 19, "p": 797, "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "11:8", "di": 10, "grem": 9},
    {"label": "k21_p881_sh",   "n": 20, "p": 881, "steps": "2,2,2,2", "sd": 2, "shard": "", "sample": "2:9", "di": 10, "grem": 9},
]

BASE_GPU_ENV: Dict[str, str] = {
    "LR_ORDERLY": "4",
    "LR_ORDERLY_LEAF": "1",
    "LR_WSHIFT": "1",
    "LR_BRANCH": "4",
    "LR_WGAIN": "4",
    "LR_WGAIN_ROUNDS": "9",
    "LR_WGAIN_MIN_REM": "2",
    "LR_WGAIN_PATTAB": "2",
    "LR_HW": "0",
    "LR_CPU_STEAL": "1",
    "LR_GPU_CPU_STEAL": "1",
    "LR_DOM_LIFT": "1",
    "LR_GPU": "1",
    "LR_GPU_BATCH": "65536",
    "LR_GPU_STEPS": "1024",
    "LR_GPU_UTIL": "100",
    "LR_Q0": "1",
}

REF_CPU_ENV: Dict[str, str] = {
    "LR_ORDERLY": "4",
    "LR_ORDERLY_LEAF": "1",
    "LR_WSHIFT": "1",
    "LR_GPU": "0",
    "LR_WGAIN": "0",
    "LR_HW": "0",
    "LR_CLIQUE": "0",
    "LR_BRANCH": "0",
    "LR_DUALINH": "0",
    "LR_IRRED": "0",
    "LR_NOGOOD": "0",
    "LR_DOM_LIFT": "1",
    "LR_Q0": "1",
}


def parse_solver_output(text: str) -> Dict[str, Any]:
    out: Dict[str, Any] = {
        "verdict": "UNKNOWN",
        "time_ms": 0.0,
        "cover_nodes": 0,
        "l1_covers": 0,
        "l1_hash": "",
        "gpu_items": 0,
        "gpu_batches": 0,
        "gpu_nodes": 0,
        "gpu_prunes": 0,
        "steal_items": 0,
        "steal_nodes": 0,
        "di_lps": 0,
        "di_lp_prunes": 0,
        "di_dual_prunes": 0,
        "di_fix_prunes": 0,
        "di_gpu_pre_prunes": 0,
        "di_gpu_pre_fixed": 0,
        "di_repairs": 0,
        "di_fixed": 0,
        "di_lp_ms": 0.0,
        "di_repair_ms": 0.0,
    }
    for line in text.splitlines():
        m = re.match(
            r"^\s*(EMPTY|SURVIVOR|TIMEOUT)\s+.*time=([0-9.]+)ms\s+cover_nodes=(\d+)\s+.*l1_covers=(\d+)\s+l1_hash=([0-9a-f]+)",
            line,
        )
        if m:
            out["verdict"] = m.group(1)
            out["time_ms"] = float(m.group(2))
            out["cover_nodes"] = int(m.group(3))
            out["l1_covers"] = int(m.group(4))
            out["l1_hash"] = m.group(5)
        gm = re.search(
            r"GPUSTATS\s+.*items=(\d+)\s+batches=(\d+)\s+nodes=(\d+)\s+prunes=(\d+)\s+steal_items=(\d+)\s+steal_cnt=(\d+)",
            line,
        )
        if gm:
            out["gpu_items"] = int(gm.group(1))
            out["gpu_batches"] = int(gm.group(2))
            out["gpu_nodes"] = int(gm.group(3))
            out["gpu_prunes"] = int(gm.group(4))
            out["steal_items"] = int(gm.group(5))
            out["steal_nodes"] = int(gm.group(6))
        dm = re.search(
            r"DUALINH\s+lps=(\d+)\s+lp_prunes=(\d+)\s+inh_prunes=(\d+)\s+dual_prunes=(\d+)\s+fix_prunes=(\d+)\s+sg_prunes=(\d+)\s+gpu_pre_prunes=(\d+)\s+gpu_pre_fixed=(\d+)\s+repairs=(\d+)\s+fixed=(\d+)\s+lp_ms=([0-9.]+)\s+repair_ms=([0-9.]+)",
            line,
        )
        if dm:
            out["di_lps"] += int(dm.group(1))
            out["di_lp_prunes"] += int(dm.group(2))
            out["di_dual_prunes"] += int(dm.group(4))
            out["di_fix_prunes"] += int(dm.group(5))
            out["di_gpu_pre_prunes"] += int(dm.group(7))
            out["di_gpu_pre_fixed"] += int(dm.group(8))
            out["di_repairs"] += int(dm.group(9))
            out["di_fixed"] += int(dm.group(10))
            out["di_lp_ms"] += float(dm.group(11))
            out["di_repair_ms"] += float(dm.group(12))
    return out


def run_local(
    bin_path: str,
    case: Dict[str, Any],
    env_extra: Dict[str, str],
    threads: int,
    timeout_ms: int,
) -> Dict[str, Any]:
    env = os.environ.copy()
    env.update(env_extra)
    env["LR_SPLIT_DEPTH"] = str(case["sd"])
    if case.get("shard"):
        env["LR_SHARD"] = str(case["shard"])
    else:
        env.pop("LR_SHARD", None)
    if case.get("sample"):
        env["LR_SAMPLE"] = str(case["sample"])
    else:
        env.pop("LR_SAMPLE", None)
    cmd = [
        bin_path,
        "solve",
        str(case["n"]),
        str(case["p"]),
        str(case["steps"]),
        "--threads",
        str(threads),
    ]
    if timeout_ms > 0:
        cmd.extend(["--timeout-ms", str(timeout_ms)])
    t0 = time.monotonic()
    proc = subprocess.run(cmd, env=env, text=True, capture_output=True)
    wall_s = time.monotonic() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"solver exited {proc.returncode}: {proc.stderr[:400]}")
    res = parse_solver_output(proc.stdout + "\n" + proc.stderr)
    res["wall_s"] = wall_s
    return res


def run_ssh_windows(
    host: str,
    win_bin: str,
    case: Dict[str, Any],
    env_extra: Dict[str, str],
    threads: int,
    timeout_ms: int,
) -> Dict[str, Any]:
    full_env = dict(env_extra)
    full_env["LR_SPLIT_DEPTH"] = str(case["sd"])
    if case.get("shard"):
        full_env["LR_SHARD"] = str(case["shard"])
    if case.get("sample"):
        full_env["LR_SAMPLE"] = str(case["sample"])
    env_stmts = "; ".join(f"$env:{k}='{v}'" for k, v in sorted(full_env.items()))
    clear_keys = [
        "LR_SHARD", "LR_SAMPLE", "LR_DUALINH", "LR_DUALINH_LP", "LR_DUALINH_GPU_PRE",
        "LR_DUALINH_MIN_REM", "LR_DUALINH_PAD", "LR_DUALINH_SKIP_WG", "LR_DUALINH_SEED_WG",
        "LR_DUALINH_STAT", "LR_GPU_REM", "LR_GPU_PREPRUNE", "LR_DIFIX", "LR_DIBRANCH",
    ]
    clear_stmts = "; ".join(
        f"Remove-Item Env:{k} -ErrorAction SilentlyContinue" for k in clear_keys if k not in full_env
    )
    to_arg = f" --timeout-ms {timeout_ms}" if timeout_ms > 0 else ""
    ps_cmd = (
        f"{clear_stmts}; {env_stmts}; "
        f"& '{win_bin}' solve {case['n']} {case['p']} {case['steps']} --threads {threads}{to_arg}"
    )
    enc = base64.b64encode(ps_cmd.encode("utf-16le")).decode("ascii")
    t0 = time.monotonic()
    proc = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", host, "powershell", "-NoProfile", "-EncodedCommand", enc],
        text=True,
        capture_output=True,
    )
    wall_s = time.monotonic() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"ssh {host} exited {proc.returncode}: {proc.stderr[:400]}")
    res = parse_solver_output(proc.stdout + "\n" + proc.stderr)
    res["wall_s"] = wall_s
    return res


def geomean(vals: List[float]) -> float:
    pos = [v for v in vals if v > 0.0]
    if not pos:
        return 0.0
    return math.exp(sum(math.log(v) for v in pos) / len(pos))


def do_parity(bin_path: str, threads: int) -> int:
    print("=== Running 100% Bit-Exact Parity Check vs Scalar --ref-cpu ===")
    failures = 0
    for c in PARITY_CASES:
        ref = run_local(bin_path, c, REF_CPU_ENV, threads=1, timeout_ms=60000)
        modes = [
            ("GPU_grem", dict(BASE_GPU_ENV, LR_GPU_REM=str(c["grem"]))),
            ("GPU_DI_lp1", dict(BASE_GPU_ENV, LR_GPU_REM=str(c["grem"]), LR_DUALINH=str(c["di"]), LR_DUALINH_LP="1")),
            ("GPU_DI_pre", dict(BASE_GPU_ENV, LR_GPU_REM=str(c["grem"]), LR_DUALINH=str(c["di"]), LR_DUALINH_LP="1", LR_DUALINH_GPU_PRE="1")),
            ("GPU_DI_seed", dict(BASE_GPU_ENV, LR_GPU_REM=str(c["grem"]), LR_DUALINH=str(c["di"]), LR_DUALINH_LP="1", LR_DUALINH_SEED_WG="1")),
        ]
        ok_all = ref["verdict"] != "TIMEOUT"
        details = []
        for mname, menv in modes:
            got = run_local(bin_path, c, menv, threads=threads, timeout_ms=60000)
            match = (
                got["verdict"] == ref["verdict"]
                and got["l1_covers"] == ref["l1_covers"]
                and got["l1_hash"] == ref["l1_hash"]
            )
            if not match:
                ok_all = False
                failures += 1
            details.append(f"{mname}={'MATCH' if match else 'MISMATCH'}")
        status = "PASS" if ok_all else "FAIL"
        print(
            f"  [{status}] {c['label']:14s} ref=({ref['verdict']} l1={ref['l1_covers']} hash={ref['l1_hash'][:16]} {ref['time_ms']:.1f}ms) | "
            + ", ".join(details),
            flush=True,
        )
    print(f"Parity summary: {len(PARITY_CASES) * 4 - failures}/{len(PARITY_CASES) * 4} EXACT MATCH (failures={failures})")
    return 1 if failures else 0


def build_bench_configs(include_di: bool) -> List[Tuple[str, Dict[str, str]]]:
    cfgs: List[Tuple[str, Dict[str, str]]] = [
        ("BASE_g8", dict(BASE_GPU_ENV, LR_GPU_REM="8")),
        ("AUTO", dict(BASE_GPU_ENV)),
        ("GREM9", dict(BASE_GPU_ENV, LR_GPU_REM="9")),
    ]
    if include_di:
        cfgs.extend([
            ("DI10_g8", dict(BASE_GPU_ENV, LR_GPU_REM="8", LR_DUALINH="10", LR_DUALINH_LP="1", LR_DUALINH_STAT="1")),
            ("DI11_g9", dict(BASE_GPU_ENV, LR_GPU_REM="9", LR_DUALINH="11", LR_DUALINH_LP="1", LR_DUALINH_STAT="1")),
            ("DI11_pre_g9", dict(BASE_GPU_ENV, LR_GPU_REM="9", LR_DUALINH="11", LR_DUALINH_LP="1", LR_DUALINH_GPU_PRE="1", LR_DUALINH_STAT="1")),
        ])
    return cfgs


def do_bench(
    mode: str,
    bin_path: str,
    host: str,
    win_bin: str,
    threads: int,
    timeout_ms: int,
    include_di: bool,
    json_out: Optional[str],
) -> int:
    cfgs = build_bench_configs(include_di)
    results: Dict[str, Dict[str, Any]] = {}
    print(f"=== Benchmarking Track G Suite ({mode}, threads={threads}) ===", flush=True)
    for c in TRACK_G_CASES:
        lbl = c["label"]
        results[lbl] = {"case": c, "runs": {}}
        print(f"\n[{lbl}] k={c['k']} p={c['p']} ({c['nw']})", flush=True)
        base_ms: Optional[float] = None
        base_items: Optional[int] = None
        for cname, cenv in cfgs:
            if mode == "local":
                r = run_local(bin_path, c, cenv, threads=threads, timeout_ms=timeout_ms)
            else:
                r = run_ssh_windows(host, win_bin, c, cenv, threads=threads, timeout_ms=timeout_ms)
            results[lbl]["runs"][cname] = r
            if cname == "BASE_g8":
                base_ms = r["time_ms"]
                base_items = r["gpu_items"]
            sp = (base_ms / r["time_ms"]) if (base_ms and r["time_ms"] > 0) else 0.0
            ic = (100.0 * (1.0 - r["gpu_items"] / base_items)) if (base_items and base_items > 0) else 0.0
            extra = ""
            if r["di_lps"] > 0:
                extra = (
                    f" di_lps={r['di_lps']} lp_p={r['di_lp_prunes']} d_p={r['di_dual_prunes']} "
                    f"pre_p={r['di_gpu_pre_prunes']} fix={r['di_fixed']} lp_ms={r['di_lp_ms']:.0f} rep_ms={r['di_repair_ms']:.0f}"
                )
            print(
                f"  {cname:12s}: {r['verdict']:7s} {r['time_ms']:8.1f}ms ({sp:5.2f}x) "
                f"items={r['gpu_items']:8d} ({ic:+5.1f}%) batches={r['gpu_batches']:4d} "
                f"gpu_nd={r['gpu_nodes']:9d} cpu_nd={r['cover_nodes']:8d}{extra}",
                flush=True,
            )

    print("\n=== Geometric Mean Speedup vs BASE_g8 ===", flush=True)
    summary: Dict[str, Any] = {}
    for cname, _ in cfgs:
        ratios = []
        k20_21_ratios = []
        for c in TRACK_G_CASES:
            lbl = c["label"]
            b = results[lbl]["runs"]["BASE_g8"]
            r = results[lbl]["runs"][cname]
            if b["verdict"] == "EMPTY" and r["verdict"] == "EMPTY" and r["time_ms"] > 0:
                rat = b["time_ms"] / r["time_ms"]
                ratios.append(rat)
                if c["k"] >= 20:
                    k20_21_ratios.append(rat)
        gm_all = geomean(ratios)
        gm_hi = geomean(k20_21_ratios)
        summary[cname] = {
            "completed": len(ratios),
            "total": len(TRACK_G_CASES),
            "geomean_all8": gm_all,
            "geomean_k20_21": gm_hi,
        }
        print(
            f"  {cname:12s}: completed={len(ratios)}/{len(TRACK_G_CASES)}  "
            f"geomean_all8={gm_all:.3f}x  geomean_k20_21={gm_hi:.3f}x",
            flush=True,
        )

    if json_out:
        payload = {"mode": mode, "threads": threads, "summary": summary, "results": results}
        with open(json_out, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2)
        print(f"Saved JSON report to {json_out}", flush=True)
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="DUALINH/DIFIX + GPU_REM prefix probe & benchmark")
    ap.add_argument("--mode", choices=("parity", "bench-local", "bench-cuda"), required=True)
    ap.add_argument("--bin", default="tools/solver/target/release/lr-solver")
    ap.add_argument("--host", default="cafe-1")
    ap.add_argument("--win-bin", default=r"C:\Users\user\lr-dualinh-tmp\target\release\lr-solver.exe")
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--timeout-ms", type=int, default=20000)
    ap.add_argument("--no-di", action="store_true", help="Skip slow DUALINH configs")
    ap.add_argument("--json", default=None)
    args = ap.parse_args()

    if args.mode == "parity":
        return do_parity(args.bin, args.threads)
    return do_bench(
        mode="local" if args.mode == "bench-local" else "cuda",
        bin_path=args.bin,
        host=args.host,
        win_bin=args.win_bin,
        threads=args.threads,
        timeout_ms=args.timeout_ms,
        include_di=not args.no_di,
        json_out=args.json,
    )


if __name__ == "__main__":
    sys.exit(main())
