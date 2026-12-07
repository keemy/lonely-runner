#!/usr/bin/env python3
"""Two-stage low-false-positive timeout-gated prime selector + U-curve 0-1 knapsack
+ Hybrid CPU+GPU solver & benchmark driver.

Strategy (designed for ~0% false positives on genuinely good primes):
  Step A: Calibrate R_top = t_cal / ln(p_cal) and model_scale = t_cal / prime_cost_model(k, p_cal)
          on the initial top boundary prime p_cal (already useful proof work).
  Step B (Stage 1 — klift pre-filter, ~0.02s/prime):
          Reject p in [p_scan_min..p_small_max] ONLY if:
            (1) klift directly hits a non-tight survivor (non_tight > 0 -> 0% FP), OR
            (2) 3-sigma lower bound (lift_core_s - 3*se) / threads > 2.5 * R_top * ln(p)
                (massive bulk lifting blowup -> near-0% FP), OR
            (3) klift itself exceeds a 3.0s hard timeout.
  Step C (Stage 2 — break-even timeout-gated solve):
          For every Stage-1 survivor p, run lr-solver with
            T_cap(p) = max(min_cap_s, alpha * R_top * ln(p))  (default alpha = 1.15).
          Because alpha > 1.0, any prime cheaper per nat than R_top finishes with >= 15%
          headroom (~0% FP on good primes). Passing primes are ALREADY SOLVED and their
          exact wall times enter --costs; failing or timed-out primes enter --exclude.
          (Includes the R25 TIGHT-mode deadline guard: elapsed >= 0.95*T_cap => TIMEOUT.)
  Step D (Stage 3 — U-curve exact 0-1 knapsack):
          Run `lr-wbounds pick-primes --costs <file> --model-scale <scale> --exclude <excl>`
          using the best sound bound (S6 Track G), automatically selecting cheap small primes
          and dropping both slow bottom-end lifting outliers and slow top-end 1-mod-k peaks.
  Step E (Stage 4 — Solve remaining top primes & verify 100%):
          Solve all primes in opt_primes not already solved in Step A / Step C, assert 100%
          verdict match, and report both pure optimal-list wall time and cold end-to-end time.
"""
from __future__ import annotations

import argparse
import math
import os
import re
import subprocess
import tempfile
import time
from typing import Dict, List, Tuple

SOLVER = "tools/solver/target/release/lr-solver"
WBOUNDS = "tools/wbounds/target/release/lr-wbounds"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_cost_model(k: int, p: int) -> float:
    n = max(1, k - 1)
    b = 0.46 * n
    beta = 2.2 * n
    r_minus_1 = (p - 1) % k
    return ((p / 100.0) ** b) * math.exp(-beta * r_minus_1 / (p - 1))


# Best sound S6 Track G presets (BOUNDS.md)
PRESETS = {
    12: {
        "n": 11,
        "bound": 173.7268,
        "d": 27720,
        "chain": "2,2,3",
        "expect": "EMPTY",
        "p_scan_min": 13,
        "p_small_max": 109,
        "safe_p_min": 47,
        "gpu_thresh": 200,
        "prev_consec": 2.37,
        "prev_top_opt": 2.15,
    },
    13: {
        "n": 12,
        "bound": 214.5499,
        "d": 360360,
        "chain": "2,2,2,2",
        "expect": "TIGHT",
        "p_scan_min": 149,
        "p_small_max": 223,
        "safe_p_min": 167,
        "gpu_thresh": 270,
        "prev_consec": 17.39,
        "prev_top_opt": 16.96,
    },
    14: {
        "n": 13,
        "bound": 265.3835,
        "d": 360360,
        "chain": "2,2,2,2,7",
        "expect": "EMPTY",
        "p_scan_min": 71,
        "p_small_max": 181,
        "safe_p_min": 131,
        "gpu_thresh": 270,
        "prev_consec": 167.33,
        "prev_top_opt": 165.17,
    },
}


def make_env(use_gpu: bool, shard: str | None = None) -> Dict[str, str]:
    env = os.environ.copy()
    env.update({
        "LR_ORDERLY": "4",
        "LR_ORDERLY_LEAF": "1",
        "LR_WSHIFT": "1",
        "LR_BRANCH": "4",
        "LR_WGAIN": "4",
        "LR_WGAIN_ROUNDS": "9",
        "LR_WGAIN_MIN_REM": "2",
        "LR_WGAIN_PATTAB": "2",
        "LR_WGAIN_STEP": "1",
        "LR_HW": "0",
        "LR_CPU_STEAL": "1",
        "LR_DOM_LIFT": "1",
        "LR_GPU": "1" if use_gpu else "0",
    })
    if use_gpu:
        env["LR_GPU_FLAGS"] = "2876485"
        env["LR_GPU_BATCH"] = "32768"
        env["LR_GPU_STEPS"] = "1024"
    env.pop("LR_GPU_REM", None)
    env.pop("LR_SPLIT_DEPTH", None)
    if shard is not None:
        env["LR_SHARD"] = shard
    else:
        env.pop("LR_SHARD", None)
    return env


def run_pick_primes(
    k: int,
    bound: float,
    d_val: int,
    p_min: int,
    exclude: List[int],
    costs_path: str | None = None,
    model_scale: float | None = None,
) -> Tuple[List[int], str]:
    cmd = [
        WBOUNDS, "pick-primes",
        "--k", str(k),
        "--bound", f"{bound:.4f}",
        "--d", str(d_val),
        "--p-min", str(p_min),
    ]
    if exclude:
        cmd += ["--exclude", ",".join(str(x) for x in sorted(set(exclude)))]
    if costs_path is not None:
        cmd += ["--costs", costs_path]
    if model_scale is not None:
        cmd += ["--model-scale", f"{model_scale:.8e}"]
    out = subprocess.check_output(cmd, text=True)
    if "verify_log_bound_cert_sub: PASS" not in out:
        raise RuntimeError(f"verify_log_bound_cert_sub failed:\n{out}")
    m = re.search(r"Primes:\s*\[([^\]]+)\]", out)
    if not m:
        raise RuntimeError(f"Failed to parse pick-primes output:\n{out}")
    ps = [int(x.strip()) for x in m.group(1).split(",") if x.strip()]
    return ps, out


def run_klift(n: int, p: int, chain: str, probes: int, threads: int, hard_timeout_s: float = 3.0):
    env = make_env(use_gpu=False)
    t0 = time.perf_counter()
    try:
        pr = subprocess.run(
            [SOLVER, "klift", str(n), str(p), chain, str(probes), str(threads)],
            env=env, capture_output=True, text=True, timeout=hard_timeout_s
        )
        dt = time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        return "KLIFT_TIMEOUT", None, None, None, time.perf_counter() - t0
    if pr.returncode != 0:
        return f"KLIFT_ERR({pr.returncode})", None, None, None, dt
    out = pr.stdout
    m_nt = re.search(r"non_tight=([0-9.eE+-]+)", out)
    m_lc = re.search(r"lift_core_s=([0-9.eE+-]+)±([0-9.eE+-]+)", out)
    nt = float(m_nt.group(1)) if m_nt else 0.0
    lc_m = float(m_lc.group(1)) if m_lc else 0.0
    lc_se = float(m_lc.group(2)) if m_lc else 0.0
    return "OK", nt, lc_m, lc_se, dt


def run_solve(
    n: int,
    p: int,
    chain: str,
    use_gpu: bool,
    expect: str,
    threads: int,
    timeout_s: float | None = None,
    require_gpu: bool = False,
    shard: str | None = None,
):
    env = make_env(use_gpu=use_gpu, shard=shard)
    max_surv = 1 if (expect == "EMPTY" and timeout_s is not None) else 1000
    cmd = [SOLVER, "solve", str(n), str(p), chain, "--threads", str(threads), "--max-survivors", str(max_surv)]
    timeout_ms = None
    if timeout_s is not None:
        timeout_ms = max(50, int(round(timeout_s * 1000.0)))
        cmd += ["--timeout-ms", str(timeout_ms)]

    t0 = time.perf_counter()
    try:
        pr = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=(timeout_s + 1.5) if timeout_s is not None else None,
        )
        dt = time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        return "TIMEOUT_HARD", time.perf_counter() - t0, 0, 0, ""

    if pr.returncode != 0:
        raise RuntimeError(f"Solver failed on n={n} p={p}: {pr.stderr}")
    if use_gpu and require_gpu and "Metal init failed" in pr.stderr:
        raise RuntimeError(f"METAL_INIT_FAILED: {pr.stderr.strip()}")

    lines = pr.stdout.splitlines()
    l0 = lines[0] if lines else ""
    verdict = l0.split()[0] if l0 else "NONE"
    m_nd = re.search(r"cover_nodes=(\d+)", pr.stdout)
    nodes = int(m_nd.group(1)) if m_nd else 0
    m_gn = re.search(r"GPUSTATS[^\n]*nodes=(\d+)", pr.stdout)
    gpu_nd = int(m_gn.group(1)) if m_gn else 0

    # R25 TIGHT-mode deadline guard: if --timeout-ms was set and elapsed >= 0.95*T_cap,
    # treat as TIMEOUT even if lr-solver printed SURVIVOR tight_only=true!
    if timeout_s is not None:
        if verdict == "TIMEOUT" or dt >= 0.95 * timeout_s:
            return "TIMEOUT_CAP", dt, nodes, gpu_nd, l0

    if expect == "EMPTY":
        status = "PASS" if verdict == "EMPTY" else "FAIL_SURV"
    else:
        ok = (verdict == "EMPTY") or (
            verdict == "SURVIVOR" and "tight_only=true" in pr.stdout and "non_tight=0" in pr.stdout
        )
        status = "PASS" if ok else "FAIL_SURV"
    return status, dt, nodes, gpu_nd, l0


def run_k(k: int, alpha: float, min_cap_s: float, klift_probes: int, threads: int, require_gpu: bool):
    cfg = PRESETS[k]
    n = cfg["n"]
    bound = cfg["bound"]
    d_val = cfg["d"]
    chain = cfg["chain"]
    expect = cfg["expect"]
    p_scan_min = cfg["p_scan_min"]
    p_small_max = cfg["p_small_max"]
    safe_p_min = cfg["safe_p_min"]
    gpu_thresh = cfg["gpu_thresh"]

    print(
        f"================ k={k} Track G (n={n}, B={bound:.4f}, D={d_val}, chain={chain}, expect={expect}) ================",
        flush=True,
    )

    # Step A: Identify top boundary calibration prime p_cal and measure real R_top & model_scale
    init_ps, _ = run_pick_primes(k, bound, d_val, safe_p_min, exclude=[])
    p_cal = init_ps[-1]
    use_gpu_cal = p_cal >= gpu_thresh
    if use_gpu_cal:
        # Warm up Metal binary archive on p_cal with an empty shard (~0.15s)
        run_solve(n, p_cal, chain, True, expect, threads, require_gpu=require_gpu, shard="99999999/100000000")
    st_cal, t_cal, nd_cal, gnd_cal, _ = run_solve(n, p_cal, chain, use_gpu_cal, expect, threads, require_gpu=require_gpu)
    if st_cal != "PASS":
        raise RuntimeError(f"Calibration prime p_cal={p_cal} did not pass: {st_cal}")

    r_top = t_cal / math.log(p_cal)
    model_scale = t_cal / prime_cost_model(k, p_cal)
    print(
        f"[Step A] Calibrated on p_cal={p_cal} (≡{p_cal%k} mod {k}): {t_cal:.3f}s "
        f"(R_top={r_top:.4f} s/nat, model_scale={model_scale:.3e}, gpu_nd={gnd_cal})",
        flush=True,
    )

    measured_costs: Dict[int, float] = {p_cal: t_cal}
    solved_pass: Dict[int, float] = {p_cal: t_cal}
    excluded: List[int] = []
    screen_reasons: Dict[int, str] = {}
    klift_time_s = 0.0
    rejected_solve_time_s = 0.0

    # Step B & C: Two-stage low-FP small-prime screening over [p_scan_min..p_small_max]
    scan_primes = [p for p in range(p_scan_min, p_small_max + 1) if is_prime(p) and d_val % p != 0]
    stage1_pass: List[int] = []
    print(f"\n[Step B] Stage 1 klift pre-filter ({len(scan_primes)} primes in [{p_scan_min}..{p_small_max}], {klift_probes} probes):", flush=True)
    for p in scan_primes:
        ks, nt, lc_m, lc_se, dt_k = run_klift(n, p, chain, klift_probes, threads)
        klift_time_s += dt_k
        if ks != "OK":
            excluded.append(p)
            screen_reasons[p] = f"{ks} ({dt_k:.2f}s)"
            print(f"  REJECT p={p:3d} (≡{p%k:2d}): {screen_reasons[p]}", flush=True)
        elif nt is not None and nt > 0.0:
            excluded.append(p)
            screen_reasons[p] = f"KLIFT_NONTIGHT(nt={nt:.1e}, {dt_k:.2f}s)"
            print(f"  REJECT p={p:3d} (≡{p%k:2d}): {screen_reasons[p]}", flush=True)
        elif lc_m is not None and lc_se is not None and ((lc_m - 3.0 * lc_se) / threads) > 2.5 * r_top * math.log(p):
            lcb_wall = (lc_m - 3.0 * lc_se) / threads
            excluded.append(p)
            screen_reasons[p] = f"KLIFT_BULK_BLOWUP(lcb={lcb_wall:.2f}s > {2.5*r_top*math.log(p):.2f}s)"
            print(f"  REJECT p={p:3d} (≡{p%k:2d}): {screen_reasons[p]}", flush=True)
        else:
            stage1_pass.append(p)

    print(f"  Stage 1 kept {len(stage1_pass)}/{len(scan_primes)} primes in {klift_time_s:.2f}s.", flush=True)

    print(f"\n[Step C] Stage 2 timeout-gated solve (alpha={alpha:.2f}, min_cap={min_cap_s:.2f}s):", flush=True)
    for p in stage1_pass:
        t_cap = max(min_cap_s, alpha * r_top * math.log(p))
        st, dt, nd, gnd, _ = run_solve(n, p, chain, False, expect, threads, timeout_s=t_cap)
        if st == "PASS":
            measured_costs[p] = dt
            solved_pass[p] = dt
            print(f"  PASS   p={p:3d} (≡{p%k:2d}): {dt:6.3f}s <= cap {t_cap:5.2f}s  (s/nat={dt/math.log(p):.4f})", flush=True)
        else:
            excluded.append(p)
            rejected_solve_time_s += dt
            screen_reasons[p] = f"{st} ({dt:.2f}s / cap {t_cap:.2f}s)"
            print(f"  REJECT p={p:3d} (≡{p%k:2d}): {screen_reasons[p]}", flush=True)

    # Step D: U-curve exact 0-1 knapsack via lr-wbounds pick-primes --costs
    with tempfile.NamedTemporaryFile("w", suffix=".costs", delete=False) as tf:
        costs_file = tf.name
        for p in sorted(measured_costs):
            tf.write(f"{p} {measured_costs[p]:.6f}\n")
    try:
        opt_primes, pp_out = run_pick_primes(
            k, bound, d_val, p_scan_min, exclude=excluded, costs_path=costs_file, model_scale=model_scale
        )
    finally:
        os.unlink(costs_file)

    print(f"\n[Step D] U-curve 0-1 knapsack output:", flush=True)
    for line in pp_out.strip().splitlines():
        print(f"  {line}", flush=True)

    # Step E: Solve remaining primes in opt_primes and verify 100%
    remaining = [p for p in opt_primes if p not in solved_pass]
    print(f"\n[Step E] Solving {len(remaining)} remaining primes in optimal list ({len(opt_primes)} total):", flush=True)
    for p in remaining:
        use_gpu = p >= gpu_thresh
        st, dt, nd, gnd, l0 = run_solve(n, p, chain, use_gpu, expect, threads, require_gpu=require_gpu)
        if st != "PASS":
            raise RuntimeError(f"VERIFICATION FAILED on selected prime k={k} p={p}: {st} {l0}")
        solved_pass[p] = dt
        if dt >= 0.25 or p >= opt_primes[-5]:
            mode_s = "GPU" if use_gpu else "CPU"
            print(f"  OK     p={p:3d} (≡{p%k:2d}) [{mode_s}]: {dt:7.3f}s  nodes={nd:10d}  gpu_nd={gnd:10d}", flush=True)

    opt_list_time = sum(solved_pass[p] for p in opt_primes)
    dropped_solved = sorted(set(solved_pass.keys()) - set(opt_primes))
    dropped_solved_time = sum(solved_pass[p] for p in dropped_solved)
    cold_total_time = opt_list_time + klift_time_s + rejected_solve_time_s + dropped_solved_time

    prev_c = cfg["prev_consec"]
    prev_t = cfg["prev_top_opt"]
    sav_c = (1.0 - opt_list_time / prev_c) * 100.0
    sav_t = (1.0 - opt_list_time / prev_t) * 100.0

    # False-positive audit: check if any TIMEOUT_CAP prime had T_cap / ln(p) < R_top_final
    p_top_final = max(opt_primes, key=lambda q: solved_pass[q] / math.log(q))
    r_top_final = solved_pass[p_top_final] / math.log(p_top_final)
    timeout_primes = [p for p, r in screen_reasons.items() if "TIMEOUT" in r]
    fp_risk = [p for p in timeout_primes if max(min_cap_s, alpha * r_top * math.log(p)) / math.log(p) < r_top_final]

    print(f"\n=== SUMMARY k={k} Track G (B={bound:.4f}, 100% verified {expect}) ===", flush=True)
    print(f"  Final prime set ({len(opt_primes)}p, p_min={opt_primes[0]}, p_max={opt_primes[-1]}): {opt_primes}")
    print(f"  Accepted-but-dropped by U-curve knapsack: {[(p, round(solved_pass[p], 3)) for p in dropped_solved]}")
    print(f"  Pure optimal-list wall time : {opt_list_time:7.2f}s  (vs prev Track G consec {prev_c:.2f}s: {sav_c:+.1f}%, vs top-only {prev_t:.2f}s: {sav_t:+.1f}%)")
    print(f"  Cold discovery+solve total  : {cold_total_time:7.2f}s  (klift={klift_time_s:.2f}s, rej={rejected_solve_time_s:.2f}s, dropped_solved={dropped_solved_time:.2f}s)")
    print(f"  False-positive audit        : {len(timeout_primes)} timed-out primes, {len(fp_risk)} below final R_top={r_top_final:.4f} s/nat ({fp_risk})\n", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, nargs="+", required=True)
    ap.add_argument("--alpha", type=float, default=1.15)
    ap.add_argument("--min-cap-s", type=float, default=0.25)
    ap.add_argument("--klift-probes", type=int, default=10000)
    ap.add_argument("--threads", type=int, default=18)
    ap.add_argument("--require-gpu", action="store_true")
    args = ap.parse_args()
    for k in args.k:
        run_k(k, args.alpha, args.min_cap_s, args.klift_probes, args.threads, args.require_gpu)


if __name__ == "__main__":
    main()
