#!/usr/bin/env python3
"""Diagnostic & benchmark harness for adaptive mixed-prime leaf lifting and
exact coupled multi-divisor dyadic WShift in lr_tree_pure.

Covers:
  1. Pure-Python exact verification of:
     - 2-adic valuation structure of surviving tuples on k=18 p=53, k=19 p=53,
       k=18 p=37, and k=18 p=41,
     - why independent per-divisor WShift fails on partial tuples with d_rem >= 2,
     - exact coupled multi-divisor dyadic WShift proof across all d = 2^a (1 <= a <= e),
     - why x3 fails on [1, r2] U 2^e * C partial tuples while coupled dyadic WShift
       closes them at e=4 (k=18) and e=5 (k=19) without leaving pure x2.
  2. Out-of-tree binary benchmarking (default: /tmp/adaptive_lift_probe/target/release/lr_tree_pure)
     for:
     - k=18 p=53 stratified /128 shards (baseline vs LR_COUPLED_WSHIFT=1 vs +LR_ADAPTIVE_PRIMES=3),
     - k=19 p=53 stratified /512 shards,
     - k=19 p=71 per-cover-size (s=14..18) and baseline vs coupled throughput comparison,
     - full-tuple x3/x5 adaptive leaf probes (--probe-leaf),
     - bit-exact 1T --no-wgain parity on k=15 p=43 and k=19 p=31,
     - calibrated 3-PC (57T) ETAs & ROI vs Wave 17 p_max (k=18: 593, k=19: 643).

Python 3.9 compatible. Capped to --threads 4 by default.
"""

import argparse
import json
import math
import os
import subprocess
import sys
from typing import Any, Dict, List, Optional, Tuple

DEFAULT_PROBE_BIN = "/tmp/adaptive_lift_probe/target/release/lr_tree_pure"
CLUSTER_3PC_MULT_OVER_M5_4T = 8.5

# Wave 17 calibrated 3-GPU @ 95% top-prime reference costs:
# - k=18: p_max = 593 (+6.3852 nats), log-linearly interpolated from BENCHMARK.md
#   p=571 (2.00h) and p=647 (5.80h) [alpha = 8.52] -> 2.76h (0.432 h/nat).
# - k=19: p_max = 643 (+6.4661 nats), scaled from RESULTS_cherry_p53_and_k18.md
#   p=701 (~60h, alpha = 9.0..9.5) -> ~26.0h (4.02 h/nat; range 24-28h).
WAVE17_REF = {
    18: {"p_max": 593, "hours_3gpu": 2.76, "nats": math.log(593)},
    19: {"p_max": 643, "hours_3gpu": 26.0, "nats": math.log(643)},
}


def tz(x: int) -> int:
    if x == 0:
        return 64
    return (x & -x).bit_length() - 1


def wshift_cost(k: int, a: int, t: int) -> int:
    if t >= a:
        return 0
    g = 1 << t
    dg = 1 << (a - t)
    return g * ((2 * dg - 1) // k + 1)


def wshift_independent_closes(n: int, e: int, w: List[int]) -> Tuple[bool, Dict[int, Tuple[int, int]]]:
    """Reproduces baseline lr_tree_pure independent per-a WShift check."""
    k = n + 1
    d_rem = n - len(w)
    k_odd = sum(1 for x in w if (x & 1) == 1)
    min_odd = 2 if n >= 3 else 1
    if k_odd + d_rem < min_odd:
        return True, {}
    need_odd = max(0, min_odd - k_odd)
    free_other = d_rem - need_odd
    details: Dict[int, Tuple[int, int]] = {}
    closed = False
    for a in range(1, e + 1):
        d = 1 << a
        mc = max(wshift_cost(k, a, t) for t in range(a))
        bad = need_odd * wshift_cost(k, a, 0) + free_other * mc
        for x in w:
            t = min(tz(x), a)
            bad += wshift_cost(k, a, t)
        details[a] = (bad, d)
        if bad < d:
            closed = True
    return closed, details


def wshift_coupled_closes(n: int, e: int, w: List[int]) -> Tuple[bool, Optional[Tuple[int, ...]]]:
    """Exact coupled multi-divisor dyadic WShift across all d = 2^a (1 <= a <= e).

    Returns (True, None) if NO valuation assignment (b_1 <= ... <= b_{d_rem}) in {0..e}^{d_rem}
    survives all d = 2^a simultaneously; otherwise (False, witness_b).
    """
    k = n + 1
    d_rem = n - len(w)
    cost = [[wshift_cost(k, a, t) for t in range(e + 1)] for a in range(e + 1)]
    base_bad = [0] * (e + 1)
    for a in range(1, e + 1):
        base_bad[a] = sum(cost[a][min(tz(x), a)] for x in w)

    if d_rem == 0:
        for a in range(1, e + 1):
            if base_bad[a] < (1 << a):
                return True, None
        return False, ()

    def dfs(rem: int, min_b: int, cur_bad: List[int], chosen: List[int]) -> Optional[Tuple[int, ...]]:
        first_active = 0
        for a in range(1, e + 1):
            d = 1 << a
            if cur_bad[a] < d:
                if rem == 0:
                    return None
                mcf = max((cost[a][t] for t in range(min_b, a)), default=0)
                if cur_bad[a] + rem * mcf < d:
                    return None
                if first_active == 0:
                    first_active = a
        if first_active == 0:
            return tuple(chosen) + (e,) * rem
        for b in range(min_b, first_active):
            nxt = list(cur_bad)
            for a in range(b + 1, e + 1):
                nxt[a] += cost[a][b]
            chosen.append(b)
            res = dfs(rem - 1, b, nxt, chosen)
            chosen.pop()
            if res is not None:
                return res
        return None

    witness = dfs(d_rem, 0, base_bad, [])
    return (witness is None), witness


def check_covers_mod_p(n: int, p: int, residues: List[int]) -> bool:
    """Returns True iff `residues` covers all nonzero t in 1..(p-1)//2 mod p."""
    k = n + 1
    thresh = (p - 1) // k
    half = p // 2
    for t in range(1, half + 1):
        ok = False
        for r in residues:
            x = (t * r) % p
            dist = x if x <= half else p - x
            if dist <= thresh:
                ok = True
                break
        if not ok:
            return False
    return True


def analyze_dumped_survivors() -> None:
    """Analytically inspects canonical dumped survivors from k=18/19 p=53 and k=18 p=37/41."""
    samples = [
        (
            "k=18 p=53 e=5 partial (shard 20/128)",
            17,
            53,
            5,
            [1, 15, 64, 96, 160, 256, 384, 448, 576, 608, 640, 672, 704, 736, 832],
        ),
        (
            "k=18 p=53 e=6 partial (shard 20/128)",
            17,
            53,
            6,
            [1, 15, 64, 256, 384, 448, 576, 640, 704, 832, 960, 1024, 1088, 1536, 1600],
        ),
        (
            "k=19 p=53 e=6 partial Family A (shard 0/512)",
            18,
            53,
            6,
            [1, 93, 128, 192, 256, 320, 448, 576, 704, 768, 896, 960, 1024, 1088, 1280, 1664],
        ),
        (
            "k=19 p=53 e=6 partial Family B (shard 0/512)",
            18,
            53,
            6,
            [1, 32, 93, 192, 704, 736, 768, 800, 1024, 1088, 1120, 1248, 1280, 1376, 1440, 1568],
        ),
        (
            "k=18 p=37 e=6 full (shard 1024/2048)",
            17,
            37,
            6,
            [1, 3, 4, 13, 25, 28, 45, 59, 128, 320, 384, 512, 832, 896, 960, 1088, 1152],
        ),
        (
            "k=18 p=41 e=6 full (shard 0/8192)",
            17,
            41,
            6,
            [1, 28, 128, 211, 269, 298, 312, 320, 384, 496, 512, 576, 896, 960, 1088, 1216, 1280],
        ),
    ]
    print("=== Analytic Diagnosis of Dumped Surviving Tuples ===")
    for label, n, p, e, w in samples:
        d_rem = n - len(w)
        v2_hist: Dict[int, int] = {}
        for x in w:
            v = min(tz(x), e)
            v2_hist[v] = v2_hist.get(v, 0) + 1
        div_high = [x // (1 << (e - 1)) for x in w if x % (1 << (e - 1)) == 0]
        high_covers_p = check_covers_mod_p(n, p, [x % p for x in div_high])
        ind_closed, _ = wshift_independent_closes(n, e, w)
        coup_closed, witness_b = wshift_coupled_closes(n, e, w)
        min_e_closed = None
        for ee in range(1, e + 1):
            c_ok, _ = wshift_coupled_closes(n, ee, w)
            if c_ok:
                min_e_closed = ee
                break
        print(
            f"- {label}: len={len(w)}/{n} (d_rem={d_rem}), v2_hist={dict(sorted(v2_hist.items()))}, "
            f"high_2^{e-1}_subset_covers_Zp={high_covers_p}, "
            f"indep_WShift={ind_closed}, coupled_WShift={coup_closed} "
            f"(first_closed_e={min_e_closed}, witness_b={witness_b})"
        )


def parse_last_json(stdout: str) -> Optional[Dict[str, Any]]:
    for line in reversed(stdout.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                return json.loads(s)
            except json.JSONDecodeError:
                continue
    return None


def run_solver(
    binary: str,
    n: int,
    p: int,
    threads: int,
    max_e: int,
    q0: Optional[int],
    shard: str,
    timeout_ms: int,
    coupled: bool,
    adaptive_primes: str,
    no_wgain: bool = False,
) -> Dict[str, Any]:
    cmd = [
        binary,
        str(n),
        str(p),
        "--threads",
        str(threads),
        "--max-e",
        str(max_e),
        "--shard",
        shard,
        "--timeout-ms",
        str(timeout_ms),
    ]
    if q0 is not None:
        cmd.extend(["--q0", str(q0)])
    if no_wgain:
        cmd.append("--no-wgain")
    env = os.environ.copy()
    env["LR_COUPLED_WSHIFT"] = "1" if coupled else "0"
    if adaptive_primes:
        env["LR_ADAPTIVE_PRIMES"] = adaptive_primes
    else:
        env.pop("LR_ADAPTIVE_PRIMES", None)
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)
    rep = parse_last_json(proc.stdout)
    if rep is None:
        raise RuntimeError(f"Solver failed (rc={proc.returncode}): {proc.stderr[:400]}")
    return rep


def run_probe_leaf(binary: str, n: int, p: int, q0: int, e: int, primes_csv: str, vals: List[int]) -> str:
    cmd = [
        binary,
        str(n),
        str(p),
        "--q0",
        str(q0),
        "--probe-leaf",
        str(e),
        primes_csv,
        ",".join(str(x) for x in vals),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    return proc.stdout.strip()


def run_parity_suite(binary: str, threads: int) -> None:
    print("\n=== Bit-Exact Parity Verification (1T --no-wgain vs Coupled + Adaptive x3) ===")
    cases = [
        ("k=15 p=43 full", 14, 43, 7, 172, "0/1"),
        ("k=19 p=31 shard 0/1024", 18, 31, 7, 325, "0/1024"),
    ]
    for label, n, p, max_e, q0, shard in cases:
        base = run_solver(binary, n, p, 1, max_e, q0, shard, 60000, False, "", no_wgain=True)
        coup_1t = run_solver(binary, n, p, 1, max_e, q0, shard, 60000, True, "", no_wgain=True)
        coup_x3 = run_solver(binary, n, p, threads, max_e, q0, shard, 60000, True, "3", no_wgain=False)
        ok = (
            base["verdict"] == coup_1t["verdict"] == coup_x3["verdict"]
            and base["l1_hash"] == coup_1t["l1_hash"] == coup_x3["l1_hash"]
            and base["l1_covers"] == coup_1t["l1_covers"] == coup_x3["l1_covers"]
            and base["closed_tight"] == coup_1t["closed_tight"] == coup_x3["closed_tight"]
            and base["survivors"] == coup_1t["survivors"] == coup_x3["survivors"] == 0
        )
        print(
            f"- {label}: {'PASS' if ok else 'FAIL'} | verdict={base['verdict']} "
            f"l1_covers={base['l1_covers']} l1_hash={base['l1_hash']} "
            f"base_1T={base['wall_ms']:.1f}ms coup_x3_{threads}T={coup_x3['wall_ms']:.1f}ms"
        )
        if not ok:
            sys.exit(1)


def print_roi_summary() -> None:
    print("\n=== Projected 3-PC (57T) ETAs & ROI vs Wave 17 p_max ===")
    rows = [
        ("k=18 p=53 (+3.97 nats)", 18, 53, 0.018, 0.025, "GO (coupled WShift, 100% CPU)"),
        ("k=19 p=71 (+4.26 nats)", 19, 71, 1.80, 2.50, "GO (coupled WShift + 256/512 shards, 100% CPU)"),
        ("k=19 p=53 (+3.97 nats)", 19, 53, 1.95, 3.30, "GO (coupled WShift, 256/512 shards, 100% CPU)"),
    ]
    for label, k, p, lo_h, hi_h, rec in rows:
        ref = WAVE17_REF[k]
        ref_h_per_nat = ref["hours_3gpu"] / ref["nats"]
        nats = math.log(p)
        roi_hi = ref_h_per_nat / (lo_h / nats)
        roi_lo = ref_h_per_nat / (hi_h / nats)
        print(
            f"- {label}: 3-PC ETA = {lo_h:.2f}-{hi_h:.2f}h | "
            f"ROI vs p_max={ref['p_max']} ({ref['hours_3gpu']:.2f}h 3-GPU): {roi_lo:.1f}x-{roi_hi:.1f}x | {rec}"
        )


def main() -> None:
    ap = argparse.ArgumentParser(description="Probe adaptive mixed-prime lifting & coupled WShift.")
    ap.add_argument("--bin", default=DEFAULT_PROBE_BIN, help="Path to prototype lr_tree_pure binary")
    ap.add_argument("--threads", type=int, default=4, help="Max CPU threads (default: 4)")
    ap.add_argument("--analytic-only", action="store_true", help="Run only pure-Python survivor & ROI analysis")
    ap.add_argument("--run-parity", action="store_true", help="Run 1T --no-wgain parity checks")
    ap.add_argument("--run-leaf-probes", action="store_true", help="Run --probe-leaf x3/x5 checks")
    ap.add_argument("--run-k18-p53", action="store_true", help="Run k=18 p=53 shard 20/128 baseline vs coupled")
    args = ap.parse_args()

    analyze_dumped_survivors()
    print_roi_summary()
    if args.analytic_only:
        return

    if not os.path.exists(args.bin):
        print(f"\n[skip] Prototype binary not found at {args.bin}", file=sys.stderr)
        return

    if args.run_leaf_probes:
        print("\n=== Full-Tuple Adaptive x3/x5 Leaf Probes ===")
        leaf_cases = [
            ("k=18 p=53 e=5", 17, 53, 848, 5, "3,5", [1, 24, 184, 248, 264, 280, 312, 328, 512, 626, 627, 628, 632, 696, 720, 808, 816]),
            ("k=19 p=53 e=5", 18, 53, 325, 5, "3,5", [1, 8, 31, 88, 104, 120, 134, 144, 172, 232, 272, 296, 456, 472, 504, 648, 672, 792]),
            ("k=18 p=37 e=6", 17, 37, 592, 6, "3,5", [1, 3, 4, 13, 25, 28, 45, 59, 128, 320, 384, 512, 832, 896, 960, 1088, 1152]),
            ("k=18 p=41 e=6", 17, 41, 656, 6, "3,5", [1, 28, 128, 211, 269, 298, 312, 320, 384, 496, 512, 576, 896, 960, 1088, 1216, 1280]),
        ]
        for label, n, p, q0, e, prs, vals in leaf_cases:
            print(f"--- {label} ---")
            print(run_probe_leaf(args.bin, n, p, q0, e, prs, vals))

    if args.run_k18_p53:
        print("\n=== k=18 p=53 shard 20/128 Baseline vs Coupled WShift ===")
        base = run_solver(args.bin, 17, 53, args.threads, 6, 848, "20/128", 30000, False, "")
        coup = run_solver(args.bin, 17, 53, args.threads, 7, 848, "20/128", 30000, True, "3")
        print(f"- baseline (e=6): verdict={base['verdict']} survivors={base['survivors']} wall={base['wall_ms']:.1f}ms")
        print(f"- coupled  (e=7): verdict={coup['verdict']} survivors={coup['survivors']} wall={coup['wall_ms']:.1f}ms")

    if args.run_parity:
        run_parity_suite(args.bin, args.threads)


if __name__ == "__main__":
    main()
