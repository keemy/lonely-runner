#!/usr/bin/env python3
"""Stratified Band-2 cherry re-probe across k = 17, 18, 19, 20, 21 using:
  1. Newly landed `fb3e42c` coupled multi-divisor dyadic `WShift` `lr_tree_pure`, AND
  2. Out-of-tree `x3` adaptive mixed-prime leaf fallback (`LR_COUPLED_WSHIFT=1 LR_ADAPTIVE_PRIMES=3`)
     on any candidate shard that still returns surviving leaves at `max_e = 7`.

All local runs default to `--threads 2` so the Mac stays responsive alongside Wave D4 builds.
Python 3.9 compatible (no X | Y unions, no backslashes inside f-strings).
"""

import argparse
import json
import math
import os
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_FB3E42C_BIN = os.path.join(REPO_ROOT, "tools/solver/target/release/lr_tree_pure")
DEFAULT_ADAPTIVE_BINS = [
    "/tmp/reprobe_adaptive/target/release/lr_tree_pure",
    "/tmp/adaptive_lift_probe/target/release/lr_tree_pure",
]

# Conservative 3-PC (57T) CPU multiplier over Apple M5 Max at --threads 2:
# Standard M5 4T -> 3-PC (57T) is 8.5x (RESULTS_adaptive_lift_probe.md / RESULTS_k20_k21_cherry_probe.md).
# Empirical M5 2T vs 4T ratio on k=18 p=53 20/128 under concurrent load is 9.10s / 4.78s = 1.903x.
# Using 16.0x (= 8.5 * 1.882) is anchored and conservative.
CLUSTER_3PC_MULT_OVER_M5_2T = 16.0
CLUSTER_3PC_MULT_OVER_M5_4T = 8.5

# Exact candidate matrix and certified pure-dyadic Q0 = L * p thresholds:
# - k=17 (n=16, prime k): q0 = 256 (ConcreteQCertsK17.hypTightH_16_ge256)
# - k=18 (n=17, composite): ConcreteQCertsK18.lean pure-dyadic Q0
# - k=19 (n=18, prime k): q0 = 325 = 18^2 + 1 (default_q0(18) in lr_tree_pure.rs;
#   core Band-2: 41..89 excluding closed {31,37,73} & verified GO {53,71};
#   upper <127 gap: 97..113)
# - k=20 (n=19, composite): ConcreteQCertsK20.lean pure-dyadic Q0 (matches k20_concrete_q0 in lr_tree_pure.rs)
# - k=21 (n=20, composite): q0 = 2311 (CompositeTightQ0.hypTightH_20_of_d7_ge2311)
CANDIDATES: Dict[int, Dict[str, Any]] = {
    17: {
        "n": 16,
        "q0_source": "ConcreteQCertsK17 (q0=256)",
        "primes": {p: 256 for p in [37, 41, 43, 47, 53, 59, 61, 67, 71]},
    },
    18: {
        "n": 17,
        "q0_source": "ConcreteQCertsK18",
        "primes": {
            43: 16 * 43,  # 688
            47: 16 * 47,  # 752
            59: 8 * 59,   # 472
            61: 4 * 61,   # 244
            67: 4 * 67,   # 268
            73: 8 * 73,   # 584
        },
    },
    19: {
        "n": 18,
        "q0_source": "PrimeTightQ0 (q0=325)",
        "primes": {
            # Core Band-2 set (9 primes; {31,37,73} closed, {53,71} verified GO)
            41: 325,
            43: 325,
            47: 325,
            59: 325,
            61: 325,
            67: 325,
            79: 325,
            83: 325,
            89: 325,
            # Upper <127 gap check (6 primes; 107..113 hit >60s L1-enum Band-3 boundary)
            97: 325,
            101: 325,
            103: 325,
            107: 325,
            109: 325,
            113: 325,
        },
    },
    20: {
        "n": 19,
        "q0_source": "ConcreteQCertsK20",
        "primes": {
            41: 16 * 41,  # 656
            43: 16 * 43,  # 688
            47: 8 * 47,   # 376
            53: 8 * 53,   # 424
            59: 8 * 59,   # 472
            61: 8 * 61,   # 488
            67: 8 * 67,   # 536
            71: 8 * 71,   # 568
            73: 4 * 73,   # 292
        },
    },
    21: {
        "n": 20,
        "q0_source": "CompositeTightQ0 (q0=2311)",
        "primes": {p: 2311 for p in [43, 47, 53, 59, 61, 67, 71, 73, 79]},
    },
}

# Wave 17 p_max 3-GPU @ 95% reference costs (post-Campaign-B 4095d41):
# - k=17 p_max=541: measured k17_g_v2 1-node sum 2,748.20s / (3.132 * 1.35) = 0.181h (10.8m)
# - k=18 p_max=593: canonical probe_adaptive_lift.py anchor = 2.76h (0.432 h/nat)
# - k=19 p_max=643: canonical probe_adaptive_lift.py anchor = 26.0h (4.021 h/nat);
#   post-4095d41 BENCH_ANCHORS[19] nw12 (/1.53): p643=17.27h .. p653=32.87h (geomean 23.82h)
# - k=20 p_max=739: BENCH_ANCHORS[20] regression 515.93h / 1.53 (nw12 4095d41) = 337.21h (14.05d)
# - k=21 p_max=839: BENCH_ANCHORS[21] regression 4417.10h / 1.75 (nw14 4095d41) = 2524.06h (105.17d)
WAVE17_REF: Dict[int, Dict[str, Any]] = {
    17: {
        "p_max": 541,
        "hours_3gpu": 0.181,
        "nats": math.log(541),
        "note": "measured k17_g_v2 p=541 (2748.2s) / (3.132 * 1.35)",
    },
    18: {
        "p_max": 593,
        "hours_3gpu": 2.76,
        "nats": math.log(593),
        "note": "probe_adaptive_lift.py BENCHMARK.md interp (p571=2.00h, p647=5.80h)",
    },
    19: {
        "p_max": 643,
        "hours_3gpu": 26.0,
        "nats": math.log(643),
        "note": "probe_adaptive_lift.py canonical (26.0h; post-4095d41 BENCH_ANCHORS[19] p643=17.27h..p653=32.87h)",
    },
    20: {
        "p_max": 739,
        "hours_3gpu": 337.21,
        "nats": math.log(739),
        "note": "BENCH_ANCHORS[20] nw12 post-4095d41 (14.05d 3-GPU@95%)",
    },
    21: {
        "p_max": 839,
        "hours_3gpu": 2524.06,
        "nats": math.log(839),
        "note": "BENCH_ANCHORS[21] nw14 post-4095d41 (105.17d 3-GPU@95%)",
    },
}


def find_adaptive_bin(explicit: Optional[str] = None) -> Optional[str]:
    if explicit and os.path.exists(explicit):
        return explicit
    for cand in DEFAULT_ADAPTIVE_BINS:
        if os.path.exists(cand):
            return cand
    return None


def parse_last_json(text: str) -> Optional[Dict[str, Any]]:
    for line in reversed(text.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                return json.loads(s)
            except json.JSONDecodeError:
                continue
    return None


def dyadic_lift_L(p: int, q0: int) -> int:
    L = 1
    while L * p < q0:
        L *= 2
    return L


def run_solver(
    binary: str,
    n: int,
    p: int,
    q0: int,
    threads: int,
    max_e: int,
    shard: str,
    timeout_ms: int,
    split_level: str = "auto",
    env_extra: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    cmd = [
        binary,
        str(n),
        str(p),
        "--q0",
        str(q0),
        "--max-e",
        str(max_e),
        "--threads",
        str(threads),
        "--shard",
        shard,
        "--split-level",
        split_level,
        "--timeout-ms",
        str(timeout_ms),
    ]
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    hard_s = max(timeout_ms / 1000.0 + 45.0, 60.0)
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            env=env,
            capture_output=True,
            text=True,
            timeout=hard_s,
            check=False,
        )
        elapsed = time.monotonic() - t0
        rep = parse_last_json(proc.stdout or "")
        if rep is None:
            rep = parse_last_json((proc.stdout or "") + "\n" + (proc.stderr or ""))
        if rep is None:
            return {
                "verdict": "PARSE_ERROR",
                "rc": proc.returncode,
                "wall_ms": round(elapsed * 1000.0, 2),
                "stderr_tail": (proc.stderr or "")[-300:],
                "stdout_tail": (proc.stdout or "")[-300:],
                "shard": shard,
            }
        rep["shard"] = shard
        rep["proc_wall_s"] = round(elapsed, 4)
        rep["split_level"] = split_level
        return rep
    except subprocess.TimeoutExpired:
        elapsed = time.monotonic() - t0
        return {
            "verdict": "HARD_TIMEOUT",
            "wall_ms": round(elapsed * 1000.0, 2),
            "proc_wall_s": round(elapsed, 4),
            "shard": shard,
            "split_level": split_level,
        }


def measure_startup(
    binary: str,
    n: int,
    p: int,
    q0: int,
    threads: int,
    max_e: int,
    split_level: str = "auto",
    timeout_ms: int = 15000,
) -> Dict[str, Any]:
    """Run an empty shard (99999999/100000000) to get exact total_work_items and startup time."""
    return run_solver(
        binary=binary,
        n=n,
        p=p,
        q0=q0,
        threads=threads,
        max_e=max_e,
        shard="99999999/100000000",
        timeout_ms=timeout_ms,
        split_level=split_level,
    )


def choose_shard_plan(total_items: int, is_level2: bool) -> Tuple[int, List[int]]:
    """Choose stratified shard denominator and 4 indices covering front/mid/back."""
    if total_items <= 0:
        return 1, [0]
    if is_level2:
        # Hash-partitioned 2q work items: roughly uniform across shards, aim ~500-2000 items/shard
        for den in (64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384):
            if total_items // den <= 2000:
                return den, [0, den // 4, den // 2, (3 * den) // 4]
        return 16384, [0, 4096, 8192, 12288]
    # Level-q covers are sorted ascending by cover size s (hardest at 0, easiest at end).
    if total_items <= 128:
        den = total_items
        idxs = sorted(list({0, den // 4, den // 2, (3 * den) // 4}))
        return den, idxs
    # Round-robin modulo den: shard 0 gets idx=0 (hardest s_min), while 64/256..192/256 sample mid/back.
    # For single-item granularity on large level-q, cap den <= total_items.
    den = min(total_items, 256)
    if total_items >= 2000:
        # Use single-item shards at 4 quantiles to see cover-size profile cleanly without 60+ covers stalling
        den = total_items
    idxs = sorted(list({0, den // 4, den // 2, (3 * den) // 4}))
    return den, idxs


def compute_eta_and_roi(
    k: int,
    p: int,
    shards: List[Dict[str, Any]],
    den: int,
    startup_s: float,
    threads: int,
) -> Dict[str, Any]:
    """Compute projected M5 local ETA, 3-PC (57T) ETA, and ROI vs Wave 17 p_max."""
    ref = WAVE17_REF[k]
    ref_h_per_nat = ref["hours_3gpu"] / ref["nats"]
    nats = math.log(p)
    mult_3pc = CLUSTER_3PC_MULT_OVER_M5_2T if threads <= 2 else CLUSTER_3PC_MULT_OVER_M5_4T

    n_done = sum(1 for r in shards if r.get("verdict") in ("EMPTY", "TIGHT"))
    n_surv = sum(1 for r in shards if r.get("verdict") == "SURVIVOR" or r.get("survivors", 0) > 0)
    n_to = sum(1 for r in shards if r.get("verdict") in ("TIMEOUT", "HARD_TIMEOUT"))
    total_surv = sum(int(r.get("survivors", 0)) for r in shards)

    lift_times = [max(0.0, (r.get("wall_ms", 0.0) / 1000.0) - startup_s) for r in shards]
    mean_lift_s = sum(lift_times) / max(1, len(lift_times))
    est_local_s = startup_s + mean_lift_s * den
    est_3pc_s = est_local_s / mult_3pc
    est_3pc_h = est_3pc_s / 3600.0
    is_lower_bound = n_to > 0

    h_per_nat = est_3pc_h / nats if nats > 0 else float("inf")
    roi = (ref_h_per_nat / h_per_nat) if h_per_nat > 0 else float("inf")

    return {
        "n_shards_tested": len(shards),
        "shard_den": den,
        "n_done": n_done,
        "n_survivor_shards": n_surv,
        "n_timeout_shards": n_to,
        "total_survivors": total_surv,
        "startup_s": round(startup_s, 3),
        "mean_lift_s": round(mean_lift_s, 3),
        "est_local_s": round(est_local_s, 2),
        "est_3pc_h": round(est_3pc_h, 5),
        "is_lower_bound": is_lower_bound,
        "nats": round(nats, 4),
        "roi_vs_w17": round(roi, 3),
        "w17_p_max": ref["p_max"],
        "w17_hours_3gpu": ref["hours_3gpu"],
    }


def probe_one(
    binary: str,
    adaptive_bin: Optional[str],
    k: int,
    p: int,
    q0: int,
    threads: int,
    max_e: int,
    timeout_ms: int,
    split_level: str = "auto",
    explicit_den: Optional[int] = None,
    explicit_idxs: Optional[List[int]] = None,
    test_full_first: bool = False,
) -> Dict[str, Any]:
    n = CANDIDATES[k]["n"]
    L = dyadic_lift_L(p, q0)

    if test_full_first:
        full_rep = run_solver(
            binary, n, p, q0, threads, max_e, "0/1", timeout_ms, split_level=split_level
        )
        if full_rep.get("verdict") in ("EMPTY", "TIGHT") and full_rep.get("survivors", 0) == 0:
            summary = compute_eta_and_roi(k, p, [full_rep], 1, 0.0, threads)
            return {
                "k": k,
                "n": n,
                "p": p,
                "q0": q0,
                "L": L,
                "mode": "full_0_1",
                "total_work_items": full_rep.get("total_work_items", 0),
                "startup": {"wall_ms": 0.0, "total_work_items": full_rep.get("total_work_items", 0)},
                "shards": [full_rep],
                "adaptive_followups": [],
                "summary": summary,
            }

    eff_split = split_level
    startup_cap_ms = 60000 if (k == 19 and p >= 97) else 18000
    startup = measure_startup(
        binary, n, p, q0, threads, max_e, split_level=eff_split, timeout_ms=startup_cap_ms
    )
    total_items = int(startup.get("total_work_items", 0))
    if total_items == 0 and eff_split == "auto" and p < 97:
        # q -> 2q auto-expansion exceeded startup cap; fall back to level-q (--split-level 1)
        eff_split = "1"
        startup = measure_startup(
            binary, n, p, q0, threads, max_e, split_level=eff_split, timeout_ms=30000
        )
        total_items = int(startup.get("total_work_items", 0))
    startup_s = float(startup.get("wall_ms", 0.0)) / 1000.0
    if total_items == 0:
        summary = compute_eta_and_roi(k, p, [startup], 1, 0.0, threads)
        return {
            "k": k,
            "n": n,
            "p": p,
            "q0": q0,
            "L": L,
            "mode": "l1_enum_timeout",
            "total_work_items": 0,
            "startup": startup,
            "shards": [],
            "adaptive_followups": [],
            "summary": summary,
        }
    # Detect whether auto split expanded q -> 2q (level-2q has > 50k items on small Band-2 primes)
    is_level2 = (eff_split == "2") or (eff_split == "auto" and total_items >= 50000 and p <= 61)
    if explicit_den is not None and explicit_idxs is not None:
        den, idxs = explicit_den, explicit_idxs
    else:
        den, idxs = choose_shard_plan(total_items, is_level2)

    shard_timeout_ms = max(timeout_ms, int(startup_s * 1000.0) + timeout_ms)
    shards: List[Dict[str, Any]] = []
    adaptive_followups: List[Dict[str, Any]] = []

    for idx in idxs:
        sh = f"{idx}/{den}"
        rep = run_solver(
            binary, n, p, q0, threads, max_e, sh, shard_timeout_ms, split_level=eff_split
        )
        shards.append(rep)
        if adaptive_bin and (rep.get("verdict") == "SURVIVOR" or rep.get("survivors", 0) > 0):
            ad = run_solver(
                adaptive_bin,
                n,
                p,
                q0,
                threads,
                max_e,
                sh,
                max(shard_timeout_ms, 30000),
                split_level=eff_split,
                env_extra={"LR_COUPLED_WSHIFT": "1", "LR_ADAPTIVE_PRIMES": "3"},
            )
            ad["adaptive_mode"] = "LR_COUPLED_WSHIFT=1 LR_ADAPTIVE_PRIMES=3"
            adaptive_followups.append(ad)

    summary = compute_eta_and_roi(k, p, shards, den, startup_s, threads)
    return {
        "k": k,
        "n": n,
        "p": p,
        "q0": q0,
        "L": L,
        "mode": "level2q" if is_level2 else f"levelq(split={eff_split})",
        "total_work_items": total_items,
        "startup": startup,
        "shards": shards,
        "adaptive_followups": adaptive_followups,
        "summary": summary,
    }


def format_duration_h(hours: float) -> str:
    if hours < 1.0 / 60.0:
        return f"{hours * 3600.0:.1f}s"
    if hours < 1.0:
        return f"{hours * 60.0:.2f}m"
    if hours < 48.0:
        return f"{hours:.2f}h"
    return f"{hours / 24.0:.2f}d"


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Re-probe Band-2 cherries across k=17,18,19,20,21 with fb3e42c + adaptive x3."
    )
    ap.add_argument("--bin", default=DEFAULT_FB3E42C_BIN, help="Path to fb3e42c lr_tree_pure")
    ap.add_argument("--adaptive-bin", default=None, help="Path to adaptive x3 lr_tree_pure")
    ap.add_argument("--ks", default="17,18,19,20,21", help="Comma-separated k values (default: 17,18,19,20,21)")
    ap.add_argument("--primes", default=None, help="Optional comma-separated primes filter")
    ap.add_argument("--threads", type=int, default=2, help="CPU threads (default: 2)")
    ap.add_argument("--max-e", type=int, default=7, help="Max dyadic lift exponent (default: 7)")
    ap.add_argument("--timeout-ms", type=int, default=10000, help="Per-shard lift timeout ms (default: 10000)")
    ap.add_argument("--q0-override", type=int, default=None, help="Optional --q0 override (e.g. ConcreteQCertsK21 test)")
    ap.add_argument("--split-level", default="auto", choices=["auto", "1", "2"], help="Split level")
    ap.add_argument("--shard-den", type=int, default=None, help="Optional explicit shard denominator")
    ap.add_argument("--shard-idxs", default=None, help="Optional comma-separated shard indices")
    ap.add_argument("--test-full-first", action="store_true", help="Try 0/1 full tree before sharding")
    ap.add_argument("--out-json", default=None, help="Optional JSON output path")
    args = ap.parse_args()

    if not os.path.exists(args.bin):
        print(f"ERROR: solver binary not found: {args.bin}", file=sys.stderr)
        sys.exit(1)

    adaptive_bin = find_adaptive_bin(args.adaptive_bin)
    ks = [int(x.strip()) for x in args.ks.split(",") if x.strip()]
    p_filter = None
    if args.primes:
        p_filter = {int(x.strip()) for x in args.primes.split(",") if x.strip()}
    explicit_idxs = None
    if args.shard_idxs:
        explicit_idxs = [int(x.strip()) for x in args.shard_idxs.split(",") if x.strip()]

    results: List[Dict[str, Any]] = []
    for k in ks:
        if k not in CANDIDATES:
            print(f"Skipping unknown k={k}", file=sys.stderr)
            continue
        cfg = CANDIDATES[k]
        for p, default_q0 in cfg["primes"].items():
            if p_filter is not None and p not in p_filter:
                continue
            q0 = args.q0_override if args.q0_override is not None else default_q0
            res = probe_one(
                binary=args.bin,
                adaptive_bin=adaptive_bin,
                k=k,
                p=p,
                q0=q0,
                threads=args.threads,
                max_e=args.max_e,
                timeout_ms=args.timeout_ms,
                split_level=args.split_level,
                explicit_den=args.shard_den,
                explicit_idxs=explicit_idxs,
                test_full_first=args.test_full_first,
            )
            results.append(res)
            s = res["summary"]
            pfx = ">=" if s["is_lower_bound"] else ""
            roi_pfx = "<=" if s["is_lower_bound"] else ""
            ad_str = ""
            if res["adaptive_followups"]:
                ad_v = [a.get("verdict") for a in res["adaptive_followups"]]
                ad_s = [a.get("survivors", -1) for a in res["adaptive_followups"]]
                ad_str = f" | x3_adaptive={ad_v} surv={ad_s}"
            print(
                f"k={k} p={p:2d} q0={q0:4d} (L={res['L']:2d}) items={res['total_work_items']:>9d} "
                f"done={s['n_done']}/{s['n_shards_tested']} surv={s['total_survivors']} "
                f"3PC={pfx}{format_duration_h(s['est_3pc_h'])} "
                f"ROI(p{s['w17_p_max']})={roi_pfx}{s['roi_vs_w17']:.2f}x{ad_str}",
                flush=True,
            )

    if args.out_json:
        os.makedirs(os.path.dirname(os.path.abspath(args.out_json)), exist_ok=True)
        with open(args.out_json, "w", encoding="utf-8") as f:
            json.dump(results, f, indent=2)


if __name__ == "__main__":
    main()
