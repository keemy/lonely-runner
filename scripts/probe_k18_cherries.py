#!/usr/bin/env python3
"""Stratified Band-2 small-prime cherry probe for k=18 (n=17) using upgraded lr_tree_pure.

Probes unobstructed Band-2 primes p in [37, 41, 43, 47, 53, 59, 61, 67, 71, 73] on k=18
(n=17) using certified pure-kernel ConcreteQCertsK18.lean Q0 values (`lr_tree_pure --threads 4`),
measuring:
  - exact work items (auto level-2q deduped orbits for <=256 L1 covers, level-q for >256),
  - startup/q->2q expansion overhead vs pure per-shard lifting time,
  - non-tight survivor / obstruction status,
  - exact (or lower-bound) M5 4T & 3-PC cluster (57T, 8.5x M5 4T) ETAs,
  - ROI vs k=18 Track G p_max (~571 hybrid+cherries, ~647 hybrid_p131, ~701 safe_p211),
  - ranked `tools/fleet/server.py enqueue` commands for any ROI > 1x unobstructed primes.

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
LR_TREE_PURE = os.path.join(REPO_ROOT, "tools/solver/target/release/lr_tree_pure")

K_VAL = 18
N_VAL = 17

# Band-2 candidate primes (29 @ 157s and 31 @ 10.0s are already closed on k=18).
CANDIDATE_PRIMES: List[int] = [37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

# Certified pure-kernel ConcreteQCertsK18.lean pure-dyadic Q0 = L * p thresholds.
CONCRETE_Q0_K18: Dict[int, Tuple[int, int]] = {
    37: (16, 16 * 37),  # 592
    41: (16, 16 * 41),  # 656
    43: (16, 16 * 43),  # 688
    47: (16, 16 * 47),  # 752
    53: (16, 16 * 53),  # 848
    59: (8, 8 * 59),    # 472
    61: (4, 4 * 61),    # 244
    67: (4, 4 * 67),    # 268
    71: (4, 4 * 71),    # 284
    73: (8, 8 * 73),    # 584
}

# Conservative CPU throughput ratio: 3-PC cluster (cafe-1 19T + cafe-2 19T + office-1 19T = 57T)
# relative to Apple M5 Max at 4T for pure integer/bitset lr_tree_pure (matches cherry_k20_k21_probe.py).
CLUSTER_3PC_CPU_MULT_OVER_M5_4T = 8.5

# Calibrated k=18 Track G top-prime 3-GPU @ 95% costs (post-Campaign-B 4f59793, BENCHMARK.md Sec. 2/4/5):
# - p_max ~ 571 (+6.3474 nats): ~2.00h on 3-GPU @ 95% -> 0.315 h/nat
# - p_max ~ 647 (+6.4723 nats, hybrid_p131): ~5.80h on 3-GPU @ 95% -> 0.896 h/nat
# - p_max ~ 701 (+6.5525 nats, safe_p211): ~13.80h on 3-GPU @ 95% -> 2.106 h/nat
TRACK_G_REF_COSTS_H_PER_NAT: Dict[str, Tuple[int, float, float]] = {
    "p571": (571, 2.00, 2.00 / math.log(571)),
    "p647": (647, 5.80, 5.80 / math.log(647)),
    "p701": (701, 13.80, 13.80 / math.log(701)),
}


def parse_last_json(text: str) -> Optional[Dict[str, Any]]:
    for line in reversed(text.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                return json.loads(s)
            except json.JSONDecodeError:
                continue
    return None


def run_tree_pure(
    p: int,
    q0: int,
    threads: int,
    max_e: int,
    shard: str,
    timeout_ms: int,
    split_level: str = "auto",
) -> Dict[str, Any]:
    cmd = [
        LR_TREE_PURE,
        str(N_VAL),
        str(p),
        "--threads",
        str(threads),
        "--max-e",
        str(max_e),
        "--q0",
        str(q0),
        "--shard",
        shard,
        "--split-level",
        split_level,
        "--timeout-ms",
        str(timeout_ms),
    ]
    hard_s = timeout_ms / 1000.0 + 30.0
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=hard_s,
        )
        elapsed = time.monotonic() - t0
        data = parse_last_json(proc.stdout or "")
        if data is None:
            data = parse_last_json((proc.stdout or "") + "\n" + (proc.stderr or ""))
        if data is None:
            return {
                "p": p,
                "shard": shard,
                "verdict": "PARSE_ERROR",
                "wall_s": round(elapsed, 4),
                "nodes": 0,
                "work_items": 0,
                "total_work_items": 0,
                "survivors": 0,
                "closed_tight": 0,
                "l1_hash": "",
                "rc": proc.returncode,
            }
        return {
            "p": p,
            "shard": shard,
            "verdict": str(data.get("verdict", "UNKNOWN")),
            "wall_s": round(float(data.get("wall_ms", elapsed * 1000.0)) / 1000.0, 4),
            "nodes": int(data.get("nodes", 0)),
            "work_items": int(data.get("work_items", 0)),
            "total_work_items": int(data.get("total_work_items", 0)),
            "survivors": int(data.get("survivors", 0)),
            "closed_tight": int(data.get("closed_tight", 0)),
            "closed_wshift": int(data.get("closed_wshift", 0)),
            "l1_hash": str(data.get("l1_hash", "")),
            "rc": proc.returncode,
        }
    except subprocess.TimeoutExpired:
        elapsed = time.monotonic() - t0
        return {
            "p": p,
            "shard": shard,
            "verdict": "HARD_TIMEOUT",
            "wall_s": round(elapsed, 4),
            "nodes": 0,
            "work_items": 0,
            "total_work_items": 0,
            "survivors": 0,
            "closed_tight": 0,
            "l1_hash": "",
            "rc": -1,
        }


def choose_probe_den(total_items: int, is_2q_split: bool) -> int:
    """Pick a stratified shard denominator so each shard finishes inside 15s when feasible."""
    if total_items <= 0:
        return 64
    if is_2q_split:
        if total_items >= 2_000_000:
            return 8192
        if total_items >= 500_000:
            return 2048
        if total_items >= 50_000:
            return 512
        return 128
    # Level-q sharding (total_items > 256)
    if total_items >= 10_000:
        return 1024
    if total_items >= 2_000:
        return 512
    return 256


def probe_prime(
    p: int,
    threads: int,
    timeout_ms: int,
    max_e: int,
    num_shards: int,
) -> Dict[str, Any]:
    l_mult, q0 = CONCRETE_Q0_K18[p]
    nats = math.log(p)

    # Step 1: measure L1 root count (fast split-level 1, 0/100000000 empty shard)
    l1_probe = run_tree_pure(
        p=p,
        q0=q0,
        threads=threads,
        max_e=max_e,
        shard="99999999/100000000",
        timeout_ms=min(timeout_ms, 10000),
        split_level="1",
    )
    l1_q_covers = l1_probe["total_work_items"]
    uses_2q_split = l1_q_covers <= 256

    # Step 2: measure auto startup overhead (q->2q expansion time + exact total_work_items)
    startup_timeout = max(timeout_ms, 45000) if uses_2q_split else min(timeout_ms, 10000)
    startup_probe = run_tree_pure(
        p=p,
        q0=q0,
        threads=threads,
        max_e=max_e,
        shard="99999999/100000000",
        timeout_ms=startup_timeout,
        split_level="auto",
    )
    startup_s = startup_probe["wall_s"]
    total_work_items = startup_probe["total_work_items"]

    # If q->2q expansion itself exceeded startup_timeout, fall back to split-level 1 probe
    effective_split = "auto"
    if uses_2q_split and (startup_probe["verdict"] == "TIMEOUT" or total_work_items == 0):
        effective_split = "1"
        total_work_items = l1_q_covers
        startup_s = l1_probe["wall_s"]
        uses_2q_split = False

    # Step 3: stratified shard probes
    shard_den = choose_probe_den(total_work_items, uses_2q_split)
    if not uses_2q_split and shard_den > total_work_items:
        shard_den = max(1, total_work_items)
    step = max(1, shard_den // num_shards)
    shard_ids = [(i * step) % shard_den for i in range(num_shards)]
    # Add startup headroom to timeout_ms when 2q expansion takes >1s
    eff_timeout_ms = timeout_ms + int(startup_s * 1000.0) if uses_2q_split else timeout_ms

    shard_runs: List[Dict[str, Any]] = []
    for sid in shard_ids:
        r = run_tree_pure(
            p=p,
            q0=q0,
            threads=threads,
            max_e=max_e,
            shard="{}/{}".format(sid, shard_den),
            timeout_ms=eff_timeout_ms,
            split_level=effective_split,
        )
        r["lift_s"] = round(max(0.0, r["wall_s"] - (startup_s if uses_2q_split else 0.0)), 4)
        shard_runs.append(r)
        print(
            "  p={:2d} shard {:4d}/{:<5d} ({}): {:8s} wall={:6.2f}s lift={:6.2f}s items={:<6d} nodes={:<10d} surv={}".format(
                p,
                sid,
                shard_den,
                "2q" if uses_2q_split else "q",
                r["verdict"],
                r["wall_s"],
                r["lift_s"],
                r["work_items"],
                r["nodes"],
                r["survivors"],
            ),
            flush=True,
        )
        if r["verdict"] == "SURVIVOR" or r["survivors"] > 0:
            break

    saw_surv = any(r["verdict"] == "SURVIVOR" or r["survivors"] > 0 for r in shard_runs)
    n_done = sum(1 for r in shard_runs if r["verdict"] in ("EMPTY", "TIGHT"))
    n_to = sum(1 for r in shard_runs if "TIMEOUT" in r["verdict"])
    sum_items_probed = sum(r["work_items"] for r in shard_runs)
    sum_lift_s = sum(r["lift_s"] for r in shard_runs)

    if saw_surv:
        status = "SURVIVOR_OBSTRUCTED"
    elif n_to == 0 and n_done == len(shard_runs):
        status = "UNOBSTRUCTED_EXACT"
    elif n_done > 0:
        status = "UNOBSTRUCTED_LOWER_BOUND"
    else:
        status = "ALL_TIMEOUT"

    if sum_items_probed > 0 and total_work_items > 0:
        est_4t_lift_s = (sum_lift_s / float(sum_items_probed)) * float(total_work_items)
        est_4t_full_s = est_4t_lift_s + (startup_s if uses_2q_split else 0.0)
    else:
        est_4t_full_s = (sum_lift_s / max(1, len(shard_runs))) * float(shard_den)

    est_3pc_s = est_4t_full_s / CLUSTER_3PC_CPU_MULT_OVER_M5_4T
    est_3pc_h = est_3pc_s / 3600.0
    h_per_nat = est_3pc_h / nats if nats > 0 else float("inf")

    rois: Dict[str, Optional[float]] = {}
    for key, (_pref, _h_ref, ref_hpn) in TRACK_G_REF_COSTS_H_PER_NAT.items():
        if saw_surv or h_per_nat <= 0.0:
            rois[key] = None
        else:
            rois[key] = round(ref_hpn / h_per_nat, 3)

    # Recommended shards targeting ~10-20 min per shard on 1 PC (19T ~ 3.0x M5 4T)
    est_1pc_s = est_4t_full_s / 3.0
    rec_shards = 1
    while rec_shards < 4096 and (est_1pc_s / float(rec_shards)) > 900.0:
        rec_shards *= 2
    rec_shards = max(16, min(rec_shards, max(1, total_work_items)))

    return {
        "p": p,
        "nats": round(nats, 4),
        "concrete_L": l_mult,
        "q0": q0,
        "max_e": max_e,
        "l1_q_covers": l1_q_covers,
        "split_mode": "2q" if uses_2q_split else "q",
        "startup_s": round(startup_s, 3),
        "total_work_items": total_work_items,
        "shard_den": shard_den,
        "status": status,
        "is_lower_bound": n_to > 0,
        "shards_done": n_done,
        "shards_probed": len(shard_runs),
        "est_4t_s": round(est_4t_full_s, 1),
        "est_3pc_s": round(est_3pc_s, 1),
        "est_3pc_h": round(est_3pc_h, 3),
        "h_per_nat_3pc": round(h_per_nat, 4),
        "roi_vs_p571": rois["p571"],
        "roi_vs_p647": rois["p647"],
        "roi_vs_p701": rois["p701"],
        "rec_shards": rec_shards,
        "shards": shard_runs,
    }


def format_duration(sec: float) -> str:
    if sec < 120.0:
        return "{:.1f}s".format(sec)
    if sec < 7200.0:
        return "{:.1f}m".format(sec / 60.0)
    if sec < 172800.0:
        return "{:.2f}h".format(sec / 3600.0)
    return "{:.2f}d".format(sec / 86400.0)


def main() -> None:
    ap = argparse.ArgumentParser(description="Probe k=18 (n=17) Band-2 small primes with lr_tree_pure.")
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--timeout-ms", type=int, default=15000)
    ap.add_argument("--max-e", type=int, default=7)
    ap.add_argument("--num-shards", type=int, default=4)
    ap.add_argument(
        "--primes",
        type=str,
        default=",".join(str(x) for x in CANDIDATE_PRIMES),
        help="Comma-separated Band-2 primes to probe",
    )
    ap.add_argument(
        "--out-json",
        type=str,
        default=os.path.join(REPO_ROOT, "ideas/lists/k18_band2_cherry_probe.json"),
    )
    args = ap.parse_args()

    if not os.path.exists(LR_TREE_PURE):
        print("ERROR: missing release binary: {}".format(LR_TREE_PURE), file=sys.stderr)
        sys.exit(2)

    primes = [int(x.strip()) for x in args.primes.split(",") if x.strip()]
    print(
        "=== k=18 (n=17) Band-2 Cherry Probe (threads={}, timeout={}ms, max_e={}, shards={}) ===".format(
            args.threads, args.timeout_ms, args.max_e, args.num_shards
        ),
        flush=True,
    )

    records: List[Dict[str, Any]] = []
    for p in primes:
        print(
            "\n[k=18 p={}] (+{:.2f} nats, ConcreteQ L={}, Q0={}):".format(
                p, math.log(p), CONCRETE_Q0_K18[p][0], CONCRETE_Q0_K18[p][1]
            ),
            flush=True,
        )
        rec = probe_prime(
            p=p,
            threads=args.threads,
            timeout_ms=args.timeout_ms,
            max_e=args.max_e,
            num_shards=args.num_shards,
        )
        records.append(rec)

    payload: Dict[str, Any] = {
        "meta": {
            "k": K_VAL,
            "n": N_VAL,
            "threads": args.threads,
            "timeout_ms": args.timeout_ms,
            "max_e": args.max_e,
            "num_shards": args.num_shards,
            "cluster_3pc_mult_over_m5_4t": CLUSTER_3PC_CPU_MULT_OVER_M5_4T,
            "track_g_ref_costs": TRACK_G_REF_COSTS_H_PER_NAT,
            "timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
        },
        "primes": records,
    }
    if args.out_json:
        os.makedirs(os.path.dirname(os.path.abspath(args.out_json)), exist_ok=True)
        with open(args.out_json, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)

    print("\n=== k=18 Band-2 Summary Table ===", flush=True)
    print(
        "| p | +nats | Q0 (L) | L1 q | Mode | Work Items | Status | Done | M5 4T ETA | 3-PC ETA | ROI(p571) | ROI(p647) | ROI(p701) |",
        flush=True,
    )
    print("|---:|---:|---|---:|:---:|---:|---|---:|---:|---:|---:|---:|---:|", flush=True)
    for r in records:
        pfx = "> " if r["is_lower_bound"] else ""
        if r["status"] == "SURVIVOR_OBSTRUCTED":
            t4 = "OBSTR"
            t3 = "OBSTR"
            r571 = "N/A"
            r647 = "N/A"
            r701 = "N/A"
        else:
            t4 = pfx + format_duration(r["est_4t_s"])
            t3 = pfx + format_duration(r["est_3pc_s"])
            r571 = ("< " if r["is_lower_bound"] else "") + "{:.2f}x".format(r["roi_vs_p571"] or 0.0)
            r647 = ("< " if r["is_lower_bound"] else "") + "{:.2f}x".format(r["roi_vs_p647"] or 0.0)
            r701 = ("< " if r["is_lower_bound"] else "") + "{:.2f}x".format(r["roi_vs_p701"] or 0.0)
        print(
            "| {} | +{:.2f} | {} ({}) | {:,} | {} | {:,} | {} | {}/{} | {} | {} | {} | {} | {} |".format(
                r["p"],
                r["nats"],
                r["q0"],
                r["concrete_L"],
                r["l1_q_covers"],
                r["split_mode"],
                r["total_work_items"],
                r["status"],
                r["shards_done"],
                r["shards_probed"],
                t4,
                t3,
                r571,
                r647,
                r701,
            ),
            flush=True,
        )


if __name__ == "__main__":
    main()
