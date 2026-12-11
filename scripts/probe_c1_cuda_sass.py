#!/usr/bin/env python3
"""Campaign C CUDA microarchitecture, SASS, occupancy, and host/GPU dispatch probe harness.

Strictly respects active CPU-only cherry workers (`lr_tree_pure.exe`) on cafe-1/office-1:
- Offline `nvcc --ptxas-options=-v` + `cuobjdump -sass` probes run on cafe-1 without pausing workers.
- Isolated CUDA A/B benchmarks suspend ONLY `lr_tree_pure.exe` via Win32 NtSuspendProcess
  for the short benchmark window (keeping `LRFleetWorker` heartbeats alive with zero lost
  cherry progress) and unconditionally resume `lr_tree_pure.exe` in a `finally:` block.

Supported actions:
  --action bench       Run isolated Track G benchmark with LR_GPU_DEBUG=1 and save JSON.
  --action parity      Verify 8/8 bit-exact 128-bit l1_hash parity vs local --ref-cpu.
  --action check-fleet Verify LRFleetWorker and active CPU progress across cafe-1, cafe-2, office-1.
  --action probe-sass  Run offline nvcc --ptxas-options=-v + cuobjdump -sass opcode analysis on cafe-1.
  --action compare     Compare candidate benchmark JSON against baseline benchmark JSON.

Python 3.9+ stdlib only.
"""
from __future__ import annotations

import argparse
import base64
import json
import math
import os
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional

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
    cmd = (
        f"python C:\\Users\\user\\lr-c1-sass\\nvcc_probe.py {tag} {archs} {nws} {args_str} && "
        f"python C:\\Users\\user\\lr-c1-sass\\sass_analyze.py {tag}"
    )
    p = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "cafe-1", cmd],
        text=True,
        timeout=180,
    )
    return p.returncode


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
        f"{'base_g':>7s} {'cand_g':>7s} {'g_spd':>6s} {'b_gmps':>7s} {'c_gmps':>7s}"
    )
    print(hdr)
    print("-" * len(hdr))
    bw, cw, bg, cg = [], [], [], []
    for cid in ids:
        br, cr = bmap[cid], cmap[cid]
        bws, cws = float(br["solver_time_s"]), float(cr["solver_time_s"])
        bgm, cgm = float(br["gpu_total_ms"] or 0.0), float(cr["gpu_total_ms"] or 0.0)
        bw.append(bws)
        cw.append(cws)
        bg.append(bgm / 1000.0)
        cg.append(cgm / 1000.0)
        bmps = (br["gpu_nodes"] / (bgm / 1000.0) / 1e6) if bgm > 0 else 0.0
        cmps = (cr["gpu_nodes"] / (cgm / 1000.0) / 1e6) if cgm > 0 else 0.0
        print(
            f"{cid:<10s} {int(cr['nw']):>2d} {bws:>7.3f} {cws:>7.3f} {bws/cws:>5.3f}x "
            f"{bgm:>7.1f} {cgm:>7.1f} {bgm/cgm:>5.3f}x {bmps:>7.2f} {cmps:>7.2f}"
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
        wall_sum = sum(float(r["solver_time_s"]) for r in results)
        gpu_sum = sum(float(r["gpu_total_ms"] or 0.0) for r in results) / 1000.0
        wall_gm = bench.geometric_mean([float(r["solver_time_s"]) for r in results])
        gpu_gm = bench.geometric_mean([float(r["gpu_total_ms"] or 0.0) / 1000.0 for r in results])
        print("-" * len(hdr))
        print(
            f"SUMMARY ({host}): wall_sum={wall_sum:.3f}s wall_gm={wall_gm:.4f}s | "
            f"gpu_sum={gpu_sum:.3f}s gpu_gm={gpu_gm:.4f}s | non_gpu_sum={wall_sum - gpu_sum:.3f}s ({(1 - gpu_sum / wall_sum)*100:.1f}%)"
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
                    "results": results,
                },
                f,
                indent=2,
            )
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="Campaign C CUDA/SASS/microarch probe harness")
    ap.add_argument(
        "--action",
        choices=("bench", "parity", "check-fleet", "probe-sass", "compare"),
        required=True,
    )
    ap.add_argument("--host", choices=("cafe-1", "office-1"), default="cafe-1")
    ap.add_argument("--bin", dest="bin_path", default=None)
    ap.add_argument("--cases", default=None, help="Comma-separated case IDs (default: all 8)")
    ap.add_argument("--threads", type=int, default=19)
    ap.add_argument("--gpu-pct", type=int, default=95)
    ap.add_argument("--env", action="append", default=[])
    ap.add_argument("--out", default=None)
    ap.add_argument("--tag", default="probe")
    ap.add_argument("--archs", default="sm_120,sm_86")
    ap.add_argument("--nws", default="nw12,nw14,nw16")
    ap.add_argument("--define", action="append", default=[])
    ap.add_argument("--base-json", default=None)
    ap.add_argument("--cand-json", default=None)
    args = ap.parse_args()

    if args.action == "check-fleet":
        return check_fleet()
    if args.action == "probe-sass":
        return probe_sass(args.tag, args.archs, args.nws, args.define)
    if args.action == "compare":
        if not args.base_json or not args.cand_json:
            ap.error("--compare requires --base-json and --cand-json")
        return compare_jsons(args.base_json, args.cand_json)

    bin_path = args.bin_path or bench.default_binary_for_mode(args.host)
    env_ov = bench.parse_env_overrides(args.env)

    if args.action == "parity":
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
                env_overrides=env_ov,
                timeout_s=180,
            )
        finally:
            res_msg = set_cherry_pause(args.host, False)
            print(f"[{args.host}] Resumed cherry workers: {res_msg or 'none'}")

    cases = list(bench.BENCH_SUITE)
    if args.cases:
        want = set(args.cases.split(","))
        cases = [c for c in cases if c["id"] in want]
    run_isolated_bench(
        host=args.host,
        bin_path=bin_path,
        cases=cases,
        threads=args.threads,
        gpu_pct=args.gpu_pct,
        env_overrides=env_ov,
        out_json=args.out,
        debug_gpu=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
