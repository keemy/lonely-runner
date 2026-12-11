#!/usr/bin/env python3
"""Band-1/2 small-prime cherry probe for k=20 (n=19) and k=21 (n=20).

Stages:
  --stage coarse : Stratified 4-shard 15s probes (`lr_tree_pure --threads 4 --max-e 7`)
                   on all candidate primes for k=20 and k=21 plus <30s local full-closure
                   checks, saving `ideas/lists/k20_k21_cherry_probe.json`.
  --stage fine   : Fine-shard calibration (8-shard / 1-item probes) on high-potential
                   Band-1/2 candidates to separate genuinely tractable unobstructed
                   cherries from deep-tree timeouts and hidden `--max-e 7` survivors,
                   then recomputes Track G ROI, `lr-wbounds pick-primes` impact, and
                   ranked `tools/fleet/server.py enqueue` commands.
  --stage all    : Runs coarse followed by fine.

Python 3.9 compatible (no X | Y unions, no backslashes inside f-strings).
"""

import argparse
import json
import math
import os
import re
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LR_TREE_PURE = os.path.join(REPO_ROOT, "tools/solver/target/release/lr_tree_pure")
LR_WBOUNDS = os.path.join(REPO_ROOT, "tools/wbounds/target/release/lr-wbounds")

OUT_JSON = os.path.join(REPO_ROOT, "ideas/lists/k20_k21_cherry_probe.json")
OUT_MD = os.path.join(REPO_ROOT, "ideas/RESULTS_k20_k21_cherry_probe.md")

D0_BASE_LCM = 232792560  # baseLcm(19) == baseLcm(20) == lcm(2..20) == lcm(2..21)

# Candidate small primes from assignment
CANDIDATES: Dict[int, List[int]] = {
    20: [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    21: [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
}

# Prior closures and empirical survivors from ideas/CHERRY_AND_PP_MATRIX_k12_k21.md
# and ideas/lists/small_prime_cherries_k16_k21.json
ALREADY_CLOSED: Dict[int, Dict[int, Dict[str, Any]]] = {
    20: {
        37: {
            "note": "Already closed TIGHT in small_prime_cherries_k16_k21.json (34.69s @ 6T, l1=29,436, q0=296)",
            "prev_wall_s": 34.6894,
            "prev_l1_covers": 29436,
            "prev_l1_hash": "5bd921cc353398720e783bf92407f29d",
        }
    },
    21: {
        41: {
            "note": "Already closed TIGHT in small_prime_cherries_k16_k21.json (3.49s @ 6T; 11.85s @ 4T full check, l1=2,272, q0=2311)",
            "prev_wall_s": 3.4899,
            "prev_l1_covers": 2272,
            "prev_l1_hash": "0c1f647fd64f93ee5d4880f5cdc38923",
        }
    },
}

PRIOR_SURVIVORS: Dict[int, Dict[int, str]] = {
    20: {
        47: "Prior unsharded 45s probe in small_prime_cherries_k16_k21.json hit surv=32 at max_e=7 (q0=376, 28 work items)",
    },
    21: {},
}

# Fine-shard calibration targets: (k, p, shard_den, num_shards, timeout_ms)
FINE_TARGETS: List[Tuple[int, int, int, int, int]] = [
    (20, 29, 32768, 8, 15000),
    (20, 73, 21005, 4, 15000),
    (20, 79, 57149, 8, 15000),
    (20, 83, 172990, 4, 15000),
    (20, 89, 497263, 4, 15000),
    (21, 37, 16384, 8, 15000),
    (21, 31, 32768, 8, 15000),
    (21, 29, 262144, 4, 15000),
    (21, 79, 60326, 4, 15000),
]

# Track G bounds and Wave 11 unobstructed PP suites (LonelyRunner/Sieve/BOUNDS.md & BENCHMARK.md)
TRACK_G_CONFIG: Dict[int, Dict[str, Any]] = {
    20: {
        "n": 19,
        "bound": 665.1135,
        "bound_label": "StagedCellsWSqrt20 (Track G)",
        "d0": D0_BASE_LCM,
        "pp_suite_zero_lift": [343, 361, 512, 529, 625],
        "pp_suite_full": [243, 343, 361, 512, 529, 625],
        "ref_p_max": [797, 859],
        "base_extras": [37],
        "hybrid_p_min": 127,
        "safe_p_min": 211,
    },
    21: {
        "n": 20,
        "bound": 758.3217,
        "bound_label": "StagedCellsWSqrt21Deg2 (Track G_deg2)",
        "d0": D0_BASE_LCM,
        "pp_suite_zero_lift": [343, 512, 529, 625, 729],
        "pp_suite_full": [343, 512, 529, 625, 729, 841],
        "ref_p_max": [881, 941],
        "base_extras": [41],
        "hybrid_p_min": 127,
        "safe_p_min": 211,
    },
}

# Calibrated BENCHMARK.md Section 2 anchors & hardware model (matches scripts/probe_high_pp_gates.py)
BENCH_ANCHORS: Dict[int, List[Tuple[int, float, float]]] = {
    20: [
        (757, 1.24e14, 0.22 / 1.24),
        (887, 7.23e14, 1.23 / 7.23),
        (937, 8.39e14, 2.65 / 8.39),
    ],
    21: [
        (859, 1.15e15, 0.23 / 1.15),
        (967, 6.22e15, 1.43 / 6.22),
        (1009, 7.63e15, 1.45 / 7.63),
        (1049, 5.39e15, 1.01 / 5.39),
    ],
}

LOGCDFS_MULT: Dict[int, float] = {
    4: 1.05,
    5: 1.08,
    7: 1.12,
    8: 1.16,
    10: 1.25,
    12: 1.25,
    14: 1.345,
    16: 1.44,
    20: 1.63,
}

V2_RATE_MPS: Dict[int, Dict[int, float]] = {
    20: {4: 28.0, 5: 24.0, 7: 20.0, 8: 17.0, 10: 14.5, 12: 12.7, 14: 9.38, 16: 9.5, 20: 7.8},
    21: {4: 28.0, 5: 24.0, 7: 20.0, 8: 17.0, 10: 14.5, 12: 13.0, 14: 12.3, 16: 11.2, 20: 7.82},
}

# Conservative CPU throughput ratio: 3-PC cluster (cafe-1 265K 19T + cafe-2 265K 19T + office-1 12700K 19T = 57T)
# relative to Apple M5 Max at 4T for pure integer/bitset lr_tree_pure.
CLUSTER_3PC_CPU_MULT_OVER_M5_4T = 8.5

# 3-GPU cluster @ 95% multiplier over 1-node RTX 5060 Ti @ 85% (BENCHMARK.md: 2.90 * 1.08 = 3.132)
CLUSTER_3GPU_95PCT_MULT = 2.90 * 1.08


def lcm_int(a: int, b: int) -> int:
    return (a // math.gcd(a, b)) * b


def pp_mult_for_suite(d0: int, pp_gates: Sequence[int]) -> int:
    acc = d0
    for m in pp_gates:
        acc = lcm_int(acc, m)
    return acc // d0


def nw_for_prime(p: int) -> int:
    w = (p + 63) // 64
    for tier in (4, 5, 7, 8, 10, 12, 14, 16, 20):
        if w <= tier:
            return tier
    return 20


def fit_benchmark_regression(k: int) -> Tuple[float, float, float, float]:
    pts = BENCH_ANCHORS[k]
    beta = 2.1 * (k - 1)
    b0 = 0.39 * (k - 1)
    sb0 = 0.05 * (k - 1)
    xs = [math.log(p) for p, _, _ in pts]
    ys = [math.log(N) + beta * ((p - 1) % k) / (p - 1) for p, N, _ in pts]
    ws = [1.0 / (s * s) for _, _, s in pts]
    w_tot = sum(ws)
    x_bar = sum(w * x for w, x in zip(ws, xs)) / w_tot
    y_bar = sum(w * y for w, y in zip(ws, ys)) / w_tot
    sxx = sum(w * (x - x_bar) ** 2 for w, x in zip(ws, xs))
    sxy = sum(w * (x - x_bar) * (y - y_bar) for w, x, y in zip(ws, xs, ys))
    b_hat = (sxy + b0 / (sb0 * sb0)) / (sxx + 1.0 / (sb0 * sb0))
    return y_bar, b_hat, x_bar, beta


def prime_1node_sec_85pct(k: int, p: int) -> float:
    a_hat, b_hat, x_bar, beta = fit_benchmark_regression(k)
    nodes = math.exp(a_hat + b_hat * (math.log(p) - x_bar) - beta * ((p - 1) % k) / (p - 1))
    nw = nw_for_prime(p)
    r_v2 = V2_RATE_MPS[k][nw] * 1e6
    mult = LOGCDFS_MULT[nw]
    return nodes / (r_v2 * mult)


def prime_3gpu_95pct_sec(k: int, p: int) -> float:
    return prime_1node_sec_85pct(k, p) / CLUSTER_3GPU_95PCT_MULT


def list_3gpu_95pct_days(k: int, primes: Sequence[int]) -> float:
    return sum(prime_3gpu_95pct_sec(k, p) for p in primes) / 86400.0


def parse_last_json(text: str) -> Optional[Dict[str, Any]]:
    for line in reversed(text.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                return json.loads(s)
            except json.JSONDecodeError:
                continue
    return None


def run_solver(
    cmd: List[str],
    hard_timeout_s: Optional[float] = None,
) -> Tuple[int, Optional[Dict[str, Any]], float, str]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=hard_timeout_s,
        )
        elapsed = time.monotonic() - t0
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        data = parse_last_json(proc.stdout or "")
        if data is None:
            data = parse_last_json(combined)
        return proc.returncode, data, elapsed, combined[-800:]
    except subprocess.TimeoutExpired as exc:
        elapsed = time.monotonic() - t0
        out = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        data = parse_last_json(out + "\n" + err)
        return -1, data, elapsed, "HARD_TIMEOUT"


def run_tree_pure(
    n_val: int,
    p: int,
    threads: int = 4,
    max_e: int = 7,
    shard: Optional[str] = None,
    timeout_ms: int = 15000,
    hard_pad_s: float = 12.0,
) -> Dict[str, Any]:
    cmd = [
        LR_TREE_PURE,
        str(n_val),
        str(p),
        "--threads",
        str(threads),
        "--max-e",
        str(max_e),
        "--timeout-ms",
        str(timeout_ms),
    ]
    if shard is not None:
        cmd += ["--shard", shard]
    hard_s = timeout_ms / 1000.0 + hard_pad_s
    rc, data, elapsed, tail = run_solver(cmd, hard_timeout_s=hard_s)
    if data is None:
        return {
            "engine": "lr_tree_pure",
            "n": n_val,
            "k": n_val + 1,
            "p": p,
            "shard": shard or "0/1",
            "threads": threads,
            "max_e": max_e,
            "rc": rc,
            "verdict": "HARD_TIMEOUT" if rc == -1 else "PARSE_ERROR",
            "wall_s": round(elapsed, 4),
            "nodes": 0,
            "l1_covers": 0,
            "l1_hash": "",
            "survivors": 0,
            "work_items": 0,
            "total_work_items": 0,
            "horn_words": 0,
            "q0": 0,
            "closed_tight": 0,
            "closed_wshift": 0,
            "closed_div": 0,
            "tail": tail,
        }
    return {
        "engine": "lr_tree_pure",
        "n": n_val,
        "k": n_val + 1,
        "p": p,
        "shard": shard or "0/1",
        "threads": threads,
        "max_e": int(data.get("max_e", max_e)),
        "rc": rc,
        "verdict": str(data.get("verdict", "UNKNOWN")),
        "wall_s": round(float(data.get("wall_ms", elapsed * 1000.0)) / 1000.0, 4),
        "nodes": int(data.get("nodes", 0)),
        "l1_covers": int(data.get("l1_covers", 0)),
        "l1_hash": str(data.get("l1_hash", "")),
        "survivors": int(data.get("survivors", 0)),
        "work_items": int(data.get("work_items", 0)),
        "total_work_items": int(data.get("total_work_items", 0)),
        "horn_words": int(data.get("horn_words", 0)),
        "q0": int(data.get("q0", 0)),
        "closed_tight": int(data.get("closed_tight", 0)),
        "closed_wshift": int(data.get("closed_wshift", 0)),
        "closed_div": int(data.get("closed_div", 0)),
    }


def q2_obstruction_info(k: int, p: int) -> Dict[str, Any]:
    """Check universal q^2 obstruction (q+2 <= k <= 2q-1) and Wave 11 PP dominance."""
    q2_obstr = (p + 2 <= k <= 2 * p - 1)
    cfg = TRACK_G_CONFIG[k]
    pp_dominates = [m for m in cfg["pp_suite_full"] if m % p == 0]
    pp_dominates_zero_lift = [m for m in cfg["pp_suite_zero_lift"] if m % p == 0]
    return {
        "q2_obstructed": q2_obstr,
        "pp_dominates_full": pp_dominates,
        "pp_dominates_zero_lift": pp_dominates_zero_lift,
    }


def compute_roi_by_ref(k: int, p: int, est_3pc_s: float, is_lower_bound: bool) -> Dict[str, Any]:
    nats = math.log(p)
    roi_by_ref: Dict[str, Any] = {}
    for ref_p in TRACK_G_CONFIG[k]["ref_p_max"]:
        ref_sec = prime_3gpu_95pct_sec(k, ref_p)
        ref_nats = math.log(ref_p)
        ref_sec_per_nat = ref_sec / ref_nats
        cand_sec_per_nat = est_3pc_s / nats if nats > 0 else float("inf")
        roi_val = ref_sec_per_nat / cand_sec_per_nat if cand_sec_per_nat > 0 else float("inf")
        roi_by_ref[str(ref_p)] = {
            "ref_p": ref_p,
            "ref_3gpu_95pct_days": round(ref_sec / 86400.0, 2),
            "ref_sec_per_nat": round(ref_sec_per_nat, 1),
            "cand_sec_per_nat": round(cand_sec_per_nat, 2),
            "roi_vs_ref": round(roi_val, 2),
            "is_upper_bound": is_lower_bound,
        }
    return roi_by_ref


def probe_candidate(
    k: int,
    p: int,
    threads: int,
    max_e: int,
    timeout_ms: int,
    full_cap_ms: int,
) -> Dict[str, Any]:
    n_val = k - 1
    band = "Band-1" if p < 2 * k else "Band-2"
    obstr = q2_obstruction_info(k, p)
    prior = ALREADY_CLOSED.get(k, {}).get(p)
    prior_surv = PRIOR_SURVIVORS.get(k, {}).get(p)

    print(
        f"\n[k={k} n={n_val}] p={p} ({band}, +{math.log(p):.3f} nats"
        + (", ALREADY_CLOSED" if prior else "")
        + (f", PP-dom={obstr['pp_dominates_full']}" if obstr["pp_dominates_full"] else "")
        + "):",
        flush=True,
    )

    shard_runs: List[Dict[str, Any]] = []

    r0 = run_tree_pure(
        n_val, p, threads=threads, max_e=max_e, shard="0/128", timeout_ms=timeout_ms, hard_pad_s=12.0
    )
    shard_runs.append(r0)
    print(
        f"  shard {r0['shard']:>7s}: {r0['verdict']:12s} wall={r0['wall_s']:7.3f}s "
        f"items={r0['work_items']}/{r0['total_work_items']} q0={r0['q0']} "
        f"nodes={r0['nodes']} l1={r0['l1_covers']} surv={r0['survivors']}",
        flush=True,
    )

    total_items = int(r0.get("total_work_items", 0))
    q0_val = int(r0.get("q0", 0))
    shard_den = 128

    if r0["verdict"] == "HARD_TIMEOUT":
        pass
    elif r0["verdict"] == "SURVIVOR" and r0["survivors"] > 0:
        print(f"  -> early stop p={p}: SURVIVOR ({r0['survivors']})", flush=True)
    else:
        if 1 <= total_items < 128:
            shard_den = total_items
            cand_indices = [total_items // 4, total_items // 2, (3 * total_items) // 4]
            extra_indices: List[int] = []
            for idx in cand_indices:
                if idx > 0 and idx < total_items and idx not in extra_indices:
                    extra_indices.append(idx)
            if total_items <= 4:
                extra_indices = list(range(1, total_items))
        else:
            shard_den = 128
            extra_indices = [32, 64, 96]

        for s_idx in extra_indices:
            sh_spec = f"{s_idx}/{shard_den}"
            rs = run_tree_pure(
                n_val, p, threads=threads, max_e=max_e, shard=sh_spec, timeout_ms=timeout_ms, hard_pad_s=12.0
            )
            shard_runs.append(rs)
            print(
                f"  shard {rs['shard']:>7s}: {rs['verdict']:12s} wall={rs['wall_s']:7.3f}s "
                f"items={rs['work_items']}/{rs['total_work_items']} "
                f"nodes={rs['nodes']} l1={rs['l1_covers']} surv={rs['survivors']}",
                flush=True,
            )
            if rs["verdict"] == "SURVIVOR" and rs["survivors"] > 0:
                print(f"  -> early stop p={p}: SURVIVOR ({rs['survivors']})", flush=True)
                break
            if rs["verdict"] == "HARD_TIMEOUT":
                print(f"  -> early stop p={p}: HARD_TIMEOUT", flush=True)
                break

    saw_surv = any(r["verdict"] == "SURVIVOR" or r["survivors"] > 0 for r in shard_runs)
    n_done = sum(1 for r in shard_runs if r["verdict"] in ("EMPTY", "TIGHT") and r["survivors"] == 0)
    n_to = sum(1 for r in shard_runs if "TIMEOUT" in r["verdict"])
    probed_items = sum(int(r.get("work_items", 0)) for r in shard_runs)
    probed_wall_s = sum(float(r.get("wall_s", 0.0)) for r in shard_runs)
    probed_nodes = sum(int(r.get("nodes", 0)) for r in shard_runs)
    mean_shard_s = probed_wall_s / max(1, len(shard_runs))
    steady_nodes_per_s = probed_nodes / probed_wall_s if probed_wall_s > 0 else 0.0

    if total_items > 0 and probed_items > 0:
        scale_factor = float(total_items) / float(probed_items)
    else:
        scale_factor = float(shard_den) / float(max(1, len(shard_runs)))

    est_mac_4t_s = probed_wall_s * scale_factor
    is_lower_bound = (n_to > 0) or (total_items == 0)

    full_run: Optional[Dict[str, Any]] = None
    should_try_full = (
        not saw_surv
        and r0["verdict"] != "HARD_TIMEOUT"
        and (
            (n_to == 0 and est_mac_4t_s <= 40.0)
            or (0 < total_items <= 20 and n_done > 0)
        )
    )
    if should_try_full:
        print(f"  [full-check] attempting 0/1 closure (cap {full_cap_ms/1000.0:.0f}s, {threads}T)...", flush=True)
        full_run = run_tree_pure(
            n_val, p, threads=threads, max_e=max_e, shard=None, timeout_ms=full_cap_ms, hard_pad_s=15.0
        )
        print(
            f"  [full-check] verdict={full_run['verdict']} wall={full_run['wall_s']:.3f}s "
            f"nodes={full_run['nodes']} l1={full_run['l1_covers']} "
            f"hash={full_run['l1_hash']} surv={full_run['survivors']}",
            flush=True,
        )
        if full_run["verdict"] == "SURVIVOR" or full_run["survivors"] > 0:
            saw_surv = True

    if saw_surv:
        verdict = "SURVIVOR"
        status = "NON_TIGHT_SURVIVOR"
    elif prior_surv is not None:
        verdict = "SURVIVOR"
        status = "PRIOR_SURVIVOR_AT_MAX_E7"
    elif full_run is not None and full_run["verdict"] in ("TIGHT", "EMPTY") and full_run["survivors"] == 0:
        verdict = full_run["verdict"]
        status = "CLOSED_LOCAL"
        est_mac_4t_s = float(full_run["wall_s"])
        is_lower_bound = False
    elif n_to == 0 and n_done == len(shard_runs) and len(shard_runs) > 0:
        verdict = "UNOBSTRUCTED"
        status = "UNOBSTRUCTED_EXACT_ETA"
    elif n_done > 0:
        verdict = "UNOBSTRUCTED"
        status = "UNOBSTRUCTED_LOWER_BOUND"
    elif r0["verdict"] == "HARD_TIMEOUT":
        verdict = "TIMEOUT"
        status = "HARD_TIMEOUT_ENUM"
    else:
        verdict = "TIMEOUT"
        status = "ALL_TIMEOUT"

    est_3pc_s = est_mac_4t_s / CLUSTER_3PC_CPU_MULT_OVER_M5_4T
    roi_by_ref = compute_roi_by_ref(k, p, est_3pc_s, is_lower_bound)

    return {
        "k": k,
        "n": n_val,
        "p": p,
        "band": band,
        "nats": round(math.log(p), 4),
        "q0": q0_val,
        "total_work_items": total_items,
        "shard_den": shard_den,
        "already_closed_prior": prior is not None,
        "prior_info": prior,
        "prior_survivor_note": prior_surv,
        "q2_obstructed": obstr["q2_obstructed"],
        "pp_dominates_full": obstr["pp_dominates_full"],
        "pp_dominates_zero_lift": obstr["pp_dominates_zero_lift"],
        "verdict": verdict,
        "status": status,
        "shards_completed": n_done,
        "shards_timeout": n_to,
        "shards_probed": len(shard_runs),
        "probed_work_items": probed_items,
        "probed_nodes": probed_nodes,
        "steady_nodes_per_s_m5_4t": round(steady_nodes_per_s, 1),
        "mean_shard_s": round(mean_shard_s, 4),
        "est_mac_4t_s": round(est_mac_4t_s, 3),
        "est_3pc_s": round(est_3pc_s, 3),
        "est_3pc_min": round(est_3pc_s / 60.0, 3),
        "est_3pc_hours": round(est_3pc_s / 3600.0, 4),
        "is_lower_bound": is_lower_bound,
        "roi_by_ref": roi_by_ref,
        "full_closure": full_run,
        "shards": shard_runs,
    }


def run_fine_probe_for_target(
    k: int,
    p: int,
    total_items: int,
    steady_rate_nps: float,
    shard_den: int,
    num_shards: int,
    threads: int,
    max_e: int,
    timeout_ms: int,
) -> Dict[str, Any]:
    n_val = k - 1
    shard_indices = [(i * shard_den) // num_shards for i in range(num_shards)]
    runs: List[Dict[str, Any]] = []
    for s_idx in shard_indices:
        r = run_tree_pure(
            n_val, p, threads=threads, max_e=max_e, shard=f"{s_idx}/{shard_den}", timeout_ms=timeout_ms
        )
        runs.append(r)
        if r["verdict"] == "SURVIVOR" and r["survivors"] > 0:
            break
    done = sum(1 for r in runs if r["verdict"] in ("EMPTY", "TIGHT") and r["survivors"] == 0)
    surv = sum(int(r.get("survivors", 0)) for r in runs)
    items = sum(int(r.get("work_items", 0)) for r in runs)
    nodes = sum(int(r.get("nodes", 0)) for r in runs)
    wall_s = sum(float(r.get("wall_s", 0.0)) for r in runs)
    est_nodes = (float(nodes) * float(total_items) / float(items)) if items > 0 else 0.0
    # Use steady-state node rate from 15s coarse shards so fixed horn/cover startup isn't inflated
    est_mac_4t_s = (est_nodes / steady_rate_nps) if steady_rate_nps > 0 else wall_s * (total_items / max(1, items))
    est_3pc_s = est_mac_4t_s / CLUSTER_3PC_CPU_MULT_OVER_M5_4T
    is_lb = (done < len(runs))
    return {
        "k": k,
        "p": p,
        "shard_den": shard_den,
        "num_shards": num_shards,
        "timeout_ms": timeout_ms,
        "shards_completed": done,
        "shards_probed": len(runs),
        "survivors_found": surv,
        "probed_items": items,
        "probed_nodes": nodes,
        "probed_wall_s": round(wall_s, 3),
        "est_total_nodes": round(est_nodes, 1),
        "steady_rate_nps_m5_4t": round(steady_rate_nps, 1),
        "est_mac_4t_s": round(est_mac_4t_s, 1),
        "est_3pc_s": round(est_3pc_s, 1),
        "est_3pc_hours": round(est_3pc_s / 3600.0, 3),
        "is_lower_bound": is_lb,
        "shards": runs,
    }


def run_wbounds_pick_primes(
    k: int,
    bound: float,
    d0: int,
    p_min: int,
    pp_mult: int,
    extras: Sequence[int],
    exclude: Sequence[int] = (),
) -> Dict[str, Any]:
    cmd = [
        LR_WBOUNDS,
        "pick-primes",
        "--k",
        str(k),
        "--bound",
        f"{bound:.6f}",
        "--d",
        str(d0),
        "--p-min",
        str(p_min),
        "--pp-mult",
        str(pp_mult),
    ]
    if extras:
        cmd += ["--extras", ",".join(str(x) for x in sorted(set(extras)))]
    if exclude:
        cmd += ["--exclude", ",".join(str(x) for x in sorted(set(exclude)))]
    proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, check=True)
    out = proc.stdout
    knap_m = re.search(
        r"Knapsack DP:\s+count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)\s+cost=([0-9.eE+-]+)",
        out,
    )
    primes_m = re.search(r"Primes:\s+\[([0-9,\s]+)\]", out)
    cert_pass = "verify_log_bound_cert_sub: PASS" in out
    if not (knap_m and primes_m and cert_pass):
        raise RuntimeError("Failed parsing lr-wbounds output:\n" + out)
    primes = [int(x.strip()) for x in primes_m.group(1).split(",") if x.strip()]
    floor_primes = [x for x in primes if x >= p_min]
    eta_days = list_3gpu_95pct_days(k, floor_primes)
    rel_cmd = ["tools/wbounds/target/release/lr-wbounds"] + cmd[1:]
    return {
        "cmd": " ".join(rel_cmd),
        "count": int(knap_m.group(1)),
        "p_max": int(knap_m.group(2)),
        "ln_D_total": round(float(knap_m.group(3)), 4),
        "margin": round(float(knap_m.group(4)), 4),
        "verify_pass": cert_pass,
        "extras": sorted(set(extras)),
        "primes": primes,
        "floor_primes_count": len(floor_primes),
        "floor_3gpu_95pct_days": round(eta_days, 2),
        "floor_3gpu_95pct_years": round(eta_days / 365.25, 3),
        "raw": out.strip(),
    }


def recommended_shards(k: int, p: int, total_work_items: int, est_3pc_s: float) -> int:
    """Choose shard count for tools/fleet/server.py enqueue --engine tree-pure."""
    if total_work_items <= 0:
        return 128
    # For Band-2 skewed covers (e.g. k=20 p=79), use finer modulo sharding so heavy front covers spread evenly
    if p >= 2 * k and total_work_items >= 10000:
        return min(512, total_work_items)
    est_1pc_s = est_3pc_s * 3.0
    if est_1pc_s <= 300.0:
        raw = 32
    elif est_1pc_s <= 3600.0:
        raw = 128
    elif est_1pc_s <= 28800.0:
        raw = 256
    else:
        raw = 512
    return max(1, min(raw, total_work_items))


def build_enqueue_cmd(k: int, p: int, total_work_items: int, est_3pc_s: float) -> str:
    n_val = k - 1
    cfg = TRACK_G_CONFIG[k]
    n_sh = recommended_shards(k, p, total_work_items, est_3pc_s)
    return (
        f"python3 tools/fleet/server.py enqueue "
        f"--run-id k{k}_cherry_p{p} "
        f"--k {k} --n {n_val} --bound {cfg['bound']:.4f} --d {cfg['d0']} "
        f"--engine tree-pure --expect TIGHT --max-e 7 --no-gpu "
        f"--primes {p} --shards {n_sh}"
    )


def fmt_duration(sec: float, is_lb: bool = False) -> str:
    prefix = "> " if is_lb else ""
    if sec < 60.0:
        return f"{prefix}{sec:.1f}s"
    if sec < 3600.0:
        return f"{prefix}{sec / 60.0:.2f}m"
    if sec < 86400.0:
        return f"{prefix}{sec / 3600.0:.2f}h"
    if sec < 86400.0 * 365.25:
        return f"{prefix}{sec / 86400.0:.2f}d"
    return f"{prefix}{sec / (86400.0 * 365.25):.2f}y"


def compute_wbounds_scenarios() -> Dict[str, Any]:
    """Compute exact lr-wbounds pick-primes impact for tractable k=20 & k=21 cherries."""
    scenarios: Dict[str, Any] = {}
    specs: Dict[int, List[Tuple[str, int, List[int], List[List[int]]]]] = {
        20: [
            ("hybrid_p127_0lift", 127, [343, 361, 512, 529, 625], [[], [37], [37, 79]]),
            ("safe_p211_0lift", 211, [343, 361, 512, 529, 625], [[], [37], [37, 79]]),
            ("safe_p211_fullpp", 211, [243, 343, 361, 512, 529, 625], [[], [37], [37, 79]]),
        ],
        21: [
            ("hybrid_p127_no841", 127, [343, 512, 529, 625, 729], [[], [41], [37, 41], [31, 37, 41], [29, 31, 37, 41]]),
            ("hybrid_p127_fullpp", 127, [343, 512, 529, 625, 729, 841], [[], [41], [37, 41], [31, 37, 41]]),
            ("safe_p211_no841", 211, [343, 512, 529, 625, 729], [[], [41], [37, 41], [31, 37, 41], [29, 31, 37, 41]]),
            ("safe_p211_fullpp", 211, [343, 512, 529, 625, 729, 841], [[], [41], [37, 41], [31, 37, 41]]),
        ],
    }
    for k, suite_list in specs.items():
        cfg = TRACK_G_CONFIG[k]
        k_out: Dict[str, Any] = {}
        for label, p_min, pp_suite, extra_sets in suite_list:
            pp_m = pp_mult_for_suite(cfg["d0"], pp_suite)
            runs: List[Dict[str, Any]] = []
            base_fp: Optional[set] = None
            base_days: Optional[float] = None
            for ex in extra_sets:
                r = run_wbounds_pick_primes(k, cfg["bound"], cfg["d0"], p_min, pp_m, ex)
                fp = set(x for x in r["primes"] if x >= p_min)
                if base_fp is None:
                    base_fp = fp
                    base_days = r["floor_3gpu_95pct_days"]
                    r["dropped_vs_none"] = []
                    r["added_vs_none"] = []
                    r["saved_days_vs_none"] = 0.0
                    r["saved_pct_vs_none"] = 0.0
                else:
                    saved = (base_days or 0.0) - r["floor_3gpu_95pct_days"]
                    r["dropped_vs_none"] = sorted(base_fp - fp)
                    r["added_vs_none"] = sorted(fp - base_fp)
                    r["saved_days_vs_none"] = round(saved, 2)
                    r["saved_pct_vs_none"] = round(100.0 * saved / base_days, 2) if base_days else 0.0
                runs.append(r)
            k_out[label] = {
                "p_min": p_min,
                "pp_suite": pp_suite,
                "pp_mult": pp_m,
                "runs": runs,
            }
        scenarios[str(k)] = k_out
    return scenarios


def main() -> None:
    ap = argparse.ArgumentParser(description="Probe Band-1/2 small-prime cherries for k=20 and k=21.")
    ap.add_argument("--stage", choices=["coarse", "fine", "all"], default="all")
    ap.add_argument("--threads", type=int, default=4, help="lr_tree_pure thread count (default 4)")
    ap.add_argument("--max-e", type=int, default=7, help="lr_tree_pure --max-e (default 7)")
    ap.add_argument("--timeout-ms", type=int, default=15000, help="Per-shard timeout in ms (default 15000)")
    ap.add_argument("--full-cap-ms", type=int, default=30000, help="Local full-closure check cap in ms (default 30000)")
    ap.add_argument("--k-list", default="20,21", help="Comma-separated k values (default 20,21)")
    ap.add_argument("--out-json", default=OUT_JSON, help="Output JSON path")
    args = ap.parse_args()

    if not os.path.exists(LR_TREE_PURE):
        print(f"ERROR: missing binary {LR_TREE_PURE}", file=sys.stderr)
        sys.exit(2)
    if not os.path.exists(LR_WBOUNDS):
        print(f"ERROR: missing binary {LR_WBOUNDS}", file=sys.stderr)
        sys.exit(2)

    k_list = [int(x.strip()) for x in args.k_list.split(",") if x.strip()]
    t_start = time.monotonic()

    payload: Dict[str, Any] = {}
    if args.stage == "fine" and os.path.exists(args.out_json):
        with open(args.out_json, "r", encoding="utf-8") as f:
            payload = json.load(f)

    ref_benchmarks: Dict[str, Any] = {}
    for k in k_list:
        cfg = TRACK_G_CONFIG[k]
        ref_benchmarks[str(k)] = {}
        for ref_p in cfg["ref_p_max"]:
            sec = prime_3gpu_95pct_sec(k, ref_p)
            ref_benchmarks[str(k)][str(ref_p)] = {
                "p": ref_p,
                "nats": round(math.log(ref_p), 4),
                "est_3gpu_95pct_s": round(sec, 1),
                "est_3gpu_95pct_days": round(sec / 86400.0, 2),
                "sec_per_nat": round(sec / math.log(ref_p), 1),
            }

    if args.stage in ("coarse", "all"):
        probe_by_k: Dict[str, List[Dict[str, Any]]] = {}
        for k in k_list:
            print(f"\n================ k={k} (n={k-1}) Small-Prime Cherry Probe ================", flush=True)
            recs: List[Dict[str, Any]] = []
            for p in CANDIDATES[k]:
                rec = probe_candidate(
                    k=k,
                    p=p,
                    threads=args.threads,
                    max_e=args.max_e,
                    timeout_ms=args.timeout_ms,
                    full_cap_ms=args.full_cap_ms,
                )
                rec["enqueue_cmd"] = build_enqueue_cmd(k, p, rec["total_work_items"], rec["est_3pc_s"])
                recs.append(rec)
            probe_by_k[str(k)] = recs
        payload["probes"] = probe_by_k

    if args.stage in ("fine", "all"):
        probe_by_k = payload.get("probes", {})
        # Apply known prior survivors (e.g. k=20 p=47 surv=32 in 45s unsharded run)
        for k in k_list:
            for rec in probe_by_k.get(str(k), []):
                ps_note = PRIOR_SURVIVORS.get(k, {}).get(rec["p"])
                if ps_note is not None and rec["verdict"] != "SURVIVOR":
                    rec["prior_survivor_note"] = ps_note
                    rec["verdict"] = "SURVIVOR"
                    rec["status"] = "PRIOR_SURVIVOR_AT_MAX_E7"
        fine_results: Dict[str, Any] = {}
        for k, p, den, nsh, tmo in FINE_TARGETS:
            if k not in k_list:
                continue
            recs = probe_by_k.get(str(k), [])
            match = [r for r in recs if r["p"] == p]
            if not match:
                continue
            rec = match[0]
            probed_wall = sum(float(s.get("wall_s", 0.0)) for s in rec.get("shards", []))
            probed_nodes = sum(int(s.get("nodes", 0)) for s in rec.get("shards", []))
            steady_nps = probed_nodes / probed_wall if probed_wall > 0 else 1.0e6
            print(f"\n[fine] k={k} p={p} den={den} ({nsh} shards, {tmo}ms):", flush=True)
            fres = run_fine_probe_for_target(
                k=k,
                p=p,
                total_items=rec["total_work_items"],
                steady_rate_nps=steady_nps,
                shard_den=den,
                num_shards=nsh,
                threads=args.threads,
                max_e=args.max_e,
                timeout_ms=tmo,
            )
            fine_results[f"k{k}_p{p}"] = fres
            rec["fine_probe"] = fres
            if fres["survivors_found"] > 0:
                rec["verdict"] = "SURVIVOR"
                rec["status"] = "SURVIVOR_AT_MAX_E7"
            elif fres["shards_completed"] == fres["shards_probed"] and fres["shards_probed"] > 0:
                rec["verdict"] = "UNOBSTRUCTED"
                rec["status"] = "UNOBSTRUCTED_EXACT_ETA"
                rec["est_mac_4t_s"] = fres["est_mac_4t_s"]
                rec["est_3pc_s"] = fres["est_3pc_s"]
                rec["est_3pc_min"] = round(fres["est_3pc_s"] / 60.0, 2)
                rec["est_3pc_hours"] = fres["est_3pc_hours"]
                rec["is_lower_bound"] = False
                rec["roi_by_ref"] = compute_roi_by_ref(k, p, fres["est_3pc_s"], False)
            elif fres["shards_completed"] > 0:
                rec["verdict"] = "UNOBSTRUCTED"
                rec["status"] = "UNOBSTRUCTED_LOWER_BOUND"
                rec["est_mac_4t_s"] = fres["est_mac_4t_s"]
                rec["est_3pc_s"] = fres["est_3pc_s"]
                rec["est_3pc_min"] = round(fres["est_3pc_s"] / 60.0, 2)
                rec["est_3pc_hours"] = fres["est_3pc_hours"]
                rec["is_lower_bound"] = True
                rec["roi_by_ref"] = compute_roi_by_ref(k, p, fres["est_3pc_s"], True)
            rec["enqueue_cmd"] = build_enqueue_cmd(k, p, rec["total_work_items"], rec["est_3pc_s"])
        payload["fine_probes"] = fine_results

    payload["ref_top_primes"] = ref_benchmarks
    payload["wbounds_impact"] = compute_wbounds_scenarios()

    # Build ranked idle-cluster queue for genuinely tractable unobstructed candidates (ROI > 1x)
    ranked_queue: List[Dict[str, Any]] = []
    for k in k_list:
        ref_lo = str(TRACK_G_CONFIG[k]["ref_p_max"][0])
        ref_hi = str(TRACK_G_CONFIG[k]["ref_p_max"][-1])
        for rec in payload.get("probes", {}).get(str(k), []):
            if rec["verdict"] not in ("TIGHT", "EMPTY", "UNOBSTRUCTED"):
                continue
            roi_lo = rec["roi_by_ref"][ref_lo]["roi_vs_ref"]
            roi_hi = rec["roi_by_ref"][ref_hi]["roi_vs_ref"]
            if roi_lo > 1.0 or roi_hi > 1.0:
                ranked_queue.append(
                    {
                        "k": k,
                        "n": rec["n"],
                        "p": rec["p"],
                        "band": rec["band"],
                        "nats": rec["nats"],
                        "verdict": rec["verdict"],
                        "status": rec["status"],
                        "already_closed_prior": rec["already_closed_prior"],
                        "pp_dominates_full": rec["pp_dominates_full"],
                        "total_work_items": rec["total_work_items"],
                        "est_3pc_s": rec["est_3pc_s"],
                        "est_3pc_str": fmt_duration(rec["est_3pc_s"], rec["is_lower_bound"]),
                        "is_lower_bound": rec["is_lower_bound"],
                        "roi_vs_lo_pmax": roi_lo,
                        "roi_vs_hi_pmax": roi_hi,
                        "enqueue_cmd": rec["enqueue_cmd"],
                    }
                )

    tier_order = {
        "CLOSED_LOCAL": 0,
        "UNOBSTRUCTED_EXACT_ETA": 1,
        "UNOBSTRUCTED_LOWER_BOUND": 2,
    }
    ranked_queue.sort(key=lambda r: (tier_order.get(r["status"], 9), r["est_3pc_s"]))
    payload["ranked_idle_queue"] = ranked_queue
    payload["meta"] = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "stage": args.stage,
        "threads": args.threads,
        "max_e": args.max_e,
        "timeout_ms": args.timeout_ms,
        "full_cap_ms": args.full_cap_ms,
        "cluster_3pc_cpu_mult_over_m5_4t": CLUSTER_3PC_CPU_MULT_OVER_M5_4T,
        "cluster_3gpu_95pct_mult": CLUSTER_3GPU_95PCT_MULT,
        "elapsed_s": round(time.monotonic() - t_start, 2),
    }

    os.makedirs(os.path.dirname(args.out_json), exist_ok=True)
    with open(args.out_json, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)

    print(f"\nSaved full JSON -> {args.out_json} (stage={args.stage}, elapsed={payload['meta']['elapsed_s']:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
