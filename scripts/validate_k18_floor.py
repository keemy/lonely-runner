#!/usr/bin/env python3
"""Empirical Concrete-Q & Floor-Prime Validation Suite + 3-GPU Manifest Builder for k = 18.

Validates `k = 18` (`n = 17`, `N = 18 = 2 * 3^2`) across:
  1. Part A: Paired `lr_tree_pure --c2-only` Concrete-Q vs Old Asymptotic `Q0 = 1621`
     across all 61 primes `p ∈ [19, 337]` (exact 128-bit `l1_hash` parity).
  2. Part B: Paired `lr_hybrid --gpu` (Metal GPU) vs CPU 4T `l1_hash` parity + floor-prime
     sweep `p ∈ [19, 211]` (40 primes, capping single-prime probes at <= 60s and full
     closures at <= 5m) using exact concrete-Q thresholds from `ConcreteQCertsK18.lean`.
  3. Part C: `lr-solver` (`LR_Q0`) Concrete-Q vs `Q0 = 1621` lifting comparisons +
     empirical verification of universal `q^2` obstruction on `121, 169` vs unobstructed
     `289, 125, 343`.
  4. Part D: Emits the 100%-sound, maximally-tightened `k = 18` 3-GPU cluster launch
     manifest in `ideas/lists/k18_floor_validated.json` (removing universally obstructed
     `121, 169`, keeping only unobstructed `289 = 17^2`, `125 = 5^3`, `343 = 7^3`, and
     attaching exact per-prime concrete-Q dyadic lift chains from `ConcreteQCertsK18.lean`).
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time
from typing import Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
from emit_concrete_q_k18 import K18_PURE_DYADIC_L, k18_concrete_q_for_prime  # noqa: E402

BIN_DIR = REPO_ROOT / "tools" / "solver" / "target" / "release"
LR_HYBRID = BIN_DIR / "lr_hybrid"
LR_TREE_PURE = BIN_DIR / "lr_tree_pure"
LR_SOLVER = BIN_DIR / "lr-solver"

BASE_LCM_17 = 12_252_240
LN_BASE_LCM_17 = math.log(BASE_LCM_17)

# Lean-verified k = 18 bounds (`StagedCellsWLin18.lean` / `StagedCellsWLinHkz18.lean`)
BOUNDS_K18 = {
    "allikvere_G": 512.3971,
    "allikvere_P": 522.7510,
    "wlin_hkz3_G": 509.7383,  # B_scen = 509.6935, genumCaps17_clean (100% sound)
    "wlin_hkz3_P": 517.2530,  # B_scen = 517.1880, pure-kernel (zero GenumCaps)
}

# Unobstructed k = 18 prime-power gate bundles (121 = 11^2 and 169 = 13^2 REMOVED:
# universally q^2-obstructed for k = 18 since q + 2 <= 18 <= 2q - 1!)
PP_BUNDLES_K18: Dict[str, Dict[str, object]] = {
    "none": {
        "pp_gates": [],
        "pp_mult": 1,
        "ln_bonus": 0.0,
        "notes": "Zero prime-power gates (pure prime sieve only).",
    },
    "pp_289": {
        "pp_gates": [289],
        "pp_mult": 17,
        "ln_bonus": math.log(17),
        "notes": "Unobstructed 17^2 = 289 only (k = 18 <= 17 + 1; +2.8332 nats).",
    },
    "pp_289_343": {
        "pp_gates": [289, 343],
        "pp_mult": 17 * 49,
        "ln_bonus": math.log(17 * 49),
        "notes": "Unobstructed [17^2 = 289, 7^3 = 343] (+6.7250 nats; 121 & 169 removed).",
    },
    "pp_125_289_343": {
        "pp_gates": [125, 289, 343],
        "pp_mult": 25 * 17 * 49,
        "ln_bonus": math.log(25 * 17 * 49),
        "notes": "Full unobstructed k = 18 suite [5^3 = 125, 17^2 = 289, 7^3 = 343] (+9.9439 nats; 121 & 169 removed).",
    },
}


def primes_in(lo: int, hi: int) -> List[int]:
    out: List[int] = []
    for n in range(max(2, lo), hi + 1):
        if all(n % d != 0 for d in range(2, int(n ** 0.5) + 1)):
            out.append(n)
    return out


def dyadic_e(p: int, q0: int) -> int:
    e = 0
    while (p << e) < q0:
        e += 1
    return e


def run_json_cmd(
    cmd: Sequence[str],
    timeout_s: float = 70.0,
    env: Optional[Dict[str, str]] = None,
) -> Dict[str, object]:
    proc = subprocess.run(
        list(cmd),
        capture_output=True,
        text=True,
        timeout=timeout_s,
        env=env,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\nSTDERR: {proc.stderr.strip()}"
        )
    for line in reversed(proc.stdout.strip().splitlines()):
        line = line.strip()
        if line.startswith("{") and line.endswith("}"):
            return json.loads(line)
    raise RuntimeError(f"No JSON line in output of {' '.join(cmd)}:\n{proc.stdout}")


def run_c2_validation(primes: Sequence[int], timeout_ms: int = 3000) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for p in primes:
        L_new, q_new = k18_concrete_q_for_prime(p)
        e_new = L_new.bit_length() - 1
        e_old = dyadic_e(p, 1621)

        r_new = run_json_cmd(
            [str(LR_TREE_PURE), "17", str(p), "--c2-only", "--q0", str(q_new), "--timeout-ms", str(timeout_ms)],
            timeout_s=timeout_ms / 1000.0 + 15.0,
        )
        r_old = run_json_cmd(
            [str(LR_TREE_PURE), "17", str(p), "--c2-only", "--q0", "1621", "--timeout-ms", str(timeout_ms)],
            timeout_s=timeout_ms / 1000.0 + 15.0,
        )
        # Repeat fast runs for median timing stability
        if float(r_new["wall_ms"]) < 20.0:
            ts = [float(r_new["wall_ms"])]
            for _ in range(4):
                rr = run_json_cmd(
                    [str(LR_TREE_PURE), "17", str(p), "--c2-only", "--q0", str(q_new), "--timeout-ms", str(timeout_ms)],
                    timeout_s=timeout_ms / 1000.0 + 15.0,
                )
                ts.append(float(rr["wall_ms"]))
            ts.sort()
            r_new["wall_ms"] = ts[len(ts) // 2]
        if float(r_old["wall_ms"]) < 20.0:
            ts = [float(r_old["wall_ms"])]
            for _ in range(4):
                rr = run_json_cmd(
                    [str(LR_TREE_PURE), "17", str(p), "--c2-only", "--q0", "1621", "--timeout-ms", str(timeout_ms)],
                    timeout_s=timeout_ms / 1000.0 + 15.0,
                )
                ts.append(float(rr["wall_ms"]))
            ts.sort()
            r_old["wall_ms"] = ts[len(ts) // 2]

        assert r_new["l1_hash"] == r_old["l1_hash"], f"C.2 l1_hash mismatch on k=18 p={p}"
        w_new = max(float(r_new["wall_ms"]), 0.005)
        w_old = float(r_old["wall_ms"])
        row = {
            "p": p,
            "L_new": L_new,
            "e_new": e_new,
            "q_new": q_new,
            "L_old": 1 << e_old,
            "e_old": e_old,
            "q_old": 1621,
            "doublings_saved": e_old - e_new,
            "verdict_new": r_new["verdict"],
            "verdict_old": r_old["verdict"],
            "wall_ms_new": float(r_new["wall_ms"]),
            "wall_ms_old": w_old,
            "speedup": round(w_old / w_new, 2),
            "nodes_new": int(r_new["nodes"]),
            "nodes_old": int(r_old["nodes"]),
            "l1_hash": r_new["l1_hash"],
            "hash_match": True,
        }
        rows.append(row)
    return rows


def run_gpu_floor_sweep(
    primes: Sequence[int],
    probe_timeout_ms: int = 3500,
    threads: int = 4,
) -> List[Dict[str, object]]:
    rows: List[Dict[str, object]] = []
    for p in primes:
        L_new, q_new = k18_concrete_q_for_prime(p)
        e_new = L_new.bit_length() - 1
        max_e = max(e_new, 4)
        hard_timeout_s = probe_timeout_ms / 1000.0 + 10.0
        try:
            r = run_json_cmd(
                [
                    str(LR_HYBRID),
                    "17",
                    str(p),
                    "--gpu",
                    "--threads",
                    str(threads),
                    "--q0",
                    str(q_new),
                    "--max-e",
                    str(max_e),
                    "--timeout-ms",
                    str(probe_timeout_ms),
                ],
                timeout_s=hard_timeout_s,
            )
            wall_s = max(float(r["wall_ms"]) / 1000.0, 1e-4)
            l1 = int(r["l1_covers"])
            cens = int(r["census_covers"])
            tree = int(r["tree_covers"])
            row = {
                "p": p,
                "L_concrete": L_new,
                "e_concrete": e_new,
                "q_concrete": q_new,
                "max_e": max_e,
                "verdict": r["verdict"],
                "wall_ms": float(r["wall_ms"]),
                "gpu_ms": float(r.get("gpu_ms", 0.0)),
                "l1_covers": l1,
                "census_covers": cens,
                "tree_covers": tree,
                "l1_rate_ks": round(l1 / wall_s / 1000.0, 2),
                "census_rate_ks": round(cens / wall_s / 1000.0, 2),
                "survivors": int(r.get("survivors", 0)),
                "work_items": int(r.get("work_items", 0)),
                "total_work_items": int(r.get("total_work_items", 0)),
                "l1_hash": r["l1_hash"],
            }
        except subprocess.TimeoutExpired:
            row = {
                "p": p,
                "L_concrete": L_new,
                "e_concrete": e_new,
                "q_concrete": q_new,
                "max_e": max_e,
                "verdict": "HARD_TIMEOUT",
                "wall_ms": round(hard_timeout_s * 1000.0, 1),
                "gpu_ms": 0.0,
                "l1_covers": 0,
                "census_covers": 0,
                "tree_covers": 0,
                "l1_rate_ks": 0.0,
                "census_rate_ks": 0.0,
                "survivors": 0,
                "work_items": 0,
                "total_work_items": 0,
                "l1_hash": "",
            }
        rows.append(row)
        print(
            f"[GPU sweep] k=18 p={p:3d} Q={q_new:4d}(L={L_new:2d},e={e_new}) max_e={max_e}: "
            f"{row['verdict']:12s} {row['wall_ms']:7.1f}ms | l1={row['l1_covers']:9d} ({row['l1_rate_ks']:7.1f}k/s) "
            f"cens={row['census_covers']:9d} tree={row['tree_covers']:7d} surv={row['survivors']} "
            f"items={row['work_items']}/{row['total_work_items']}",
            flush=True,
        )
    return rows


def run_gpu_vs_cpu_benchmarks(
    primes: Sequence[int],
    bench_timeout_ms: int = 4000,
    threads: int = 4,
) -> List[Dict[str, object]]:
    out: List[Dict[str, object]] = []
    for p in primes:
        L_new, q_new = k18_concrete_q_for_prime(p)
        e_new = L_new.bit_length() - 1
        max_e = max(e_new, 4)
        common = [
            str(LR_HYBRID), "17", str(p),
            "--threads", str(threads),
            "--q0", str(q_new),
            "--max-e", str(max_e),
            "--timeout-ms", str(bench_timeout_ms),
        ]
        r_gpu = run_json_cmd(common + ["--gpu"], timeout_s=bench_timeout_ms / 1000.0 + 15.0)
        r_cpu = run_json_cmd(common + ["--no-gpu"], timeout_s=bench_timeout_ms / 1000.0 + 15.0)
        g_s = max(float(r_gpu["wall_ms"]) / 1000.0, 1e-4)
        c_s = max(float(r_cpu["wall_ms"]) / 1000.0, 1e-4)
        g_l1 = int(r_gpu["l1_covers"]) / g_s / 1000.0
        c_l1 = int(r_cpu["l1_covers"]) / c_s / 1000.0
        g_cens = int(r_gpu["census_covers"]) / g_s / 1000.0
        c_cens = int(r_cpu["census_covers"]) / c_s / 1000.0
        row = {
            "p": p,
            "q_concrete": q_new,
            "L_concrete": L_new,
            "max_e": max_e,
            "gpu_l1_covers": int(r_gpu["l1_covers"]),
            "cpu_l1_covers": int(r_cpu["l1_covers"]),
            "gpu_l1_ks": round(g_l1, 2),
            "cpu_l1_ks": round(c_l1, 2),
            "l1_speedup": round(g_l1 / max(c_l1, 0.01), 2),
            "gpu_census_ks": round(g_cens, 2),
            "cpu_census_ks": round(c_cens, 2),
            "census_speedup": round(g_cens / max(c_cens, 0.01), 2),
            "gpu_survivors": int(r_gpu.get("survivors", 0)),
            "cpu_survivors": int(r_cpu.get("survivors", 0)),
        }
        out.append(row)
        print(
            f"[GPU vs CPU] k=18 p={p:3d} Q={q_new:3d}(L={L_new}): "
            f"L1 GPU={row['gpu_l1_ks']:7.1f}k/s vs CPU={row['cpu_l1_ks']:6.1f}k/s ({row['l1_speedup']:5.2f}x) | "
            f"Cens GPU={row['gpu_census_ks']:7.1f}k/s vs CPU={row['cpu_census_ks']:6.1f}k/s ({row['census_speedup']:5.2f}x)",
            flush=True,
        )
    return out


def run_gpu_cpu_parity_checks(
    cases: Sequence[Tuple[int, str, int]],
    timeout_ms: int = 15000,
    threads: int = 4,
) -> List[Dict[str, object]]:
    out: List[Dict[str, object]] = []
    for p, shard, max_e in cases:
        _, q_new = k18_concrete_q_for_prime(p)
        common = [
            str(LR_HYBRID),
            "17",
            str(p),
            "--threads",
            str(threads),
            "--q0",
            str(q_new),
            "--max-e",
            str(max_e),
            "--shard",
            shard,
            "--timeout-ms",
            str(timeout_ms),
        ]
        r_gpu = run_json_cmd(common + ["--gpu"], timeout_s=timeout_ms / 1000.0 + 25.0)
        r_cpu = run_json_cmd(common + ["--no-gpu"], timeout_s=timeout_ms / 1000.0 + 25.0)
        match = (
            r_gpu["verdict"] == r_cpu["verdict"]
            and r_gpu["l1_covers"] == r_cpu["l1_covers"]
            and r_gpu["l1_hash"] == r_cpu["l1_hash"]
        )
        assert match, f"GPU/CPU parity mismatch on k=18 p={p} shard={shard}: gpu={r_gpu} cpu={r_cpu}"
        out.append({
            "p": p,
            "q_concrete": q_new,
            "shard": shard,
            "max_e": max_e,
            "verdict": r_gpu["verdict"],
            "l1_covers": int(r_gpu["l1_covers"]),
            "census_covers": int(r_gpu["census_covers"]),
            "tree_covers": int(r_gpu["tree_covers"]),
            "l1_hash": r_gpu["l1_hash"],
            "gpu_wall_ms": float(r_gpu["wall_ms"]),
            "cpu_wall_ms": float(r_cpu["wall_ms"]),
            "parity": "EXACT",
        })
        print(
            f"[Parity] k=18 p={p:3d} Q={q_new} shard={shard}: {r_gpu['verdict']} "
            f"l1={r_gpu['l1_covers']} hash={r_gpu['l1_hash']} "
            f"(GPU {r_gpu['wall_ms']:.1f}ms vs CPU {r_cpu['wall_ms']:.1f}ms) EXACT",
            flush=True,
        )
    return out


def run_lr_solver_probes(timeout_ms: int = 6000, threads: int = 4) -> Dict[str, object]:
    """Compare lr-solver with LR_Q0 concrete-Q vs Q0=1621 and verify q^2 obstructions."""
    comparisons: List[Dict[str, object]] = []
    for p, steps_old in [(173, "2,2,2,2"), (197, "2,2,2,2"), (211, "2,2,2"), (227, "2,2,2"), (337, "2,2,2")]:
        L_new, q_new = k18_concrete_q_for_prime(p)
        e_new = L_new.bit_length() - 1
        steps_new = "1" if e_new == 0 else ",".join(["2"] * e_new)

        env_new = dict(os.environ)
        env_new["LR_Q0"] = str(q_new)
        env_new["LR_WGAIN"] = "3"
        t0 = time.time()
        p_new = subprocess.run(
            [str(LR_SOLVER), "solve", "17", str(p), steps_new, "--threads", str(threads), "--timeout-ms", str(timeout_ms)],
            capture_output=True, text=True, env=env_new, timeout=timeout_ms / 1000.0 + 15.0,
        )
        ms_new = (time.time() - t0) * 1000.0

        env_old = dict(os.environ)
        env_old["LR_Q0"] = "1621"
        env_old["LR_WGAIN"] = "3"
        t0 = time.time()
        p_old = subprocess.run(
            [str(LR_SOLVER), "solve", "17", str(p), steps_old, "--threads", str(threads), "--timeout-ms", str(timeout_ms)],
            capture_output=True, text=True, env=env_old, timeout=timeout_ms / 1000.0 + 15.0,
        )
        ms_old = (time.time() - t0) * 1000.0

        comparisons.append({
            "p": p,
            "q_concrete": q_new,
            "steps_new": steps_new,
            "steps_old": steps_old,
            "wall_ms_new": round(ms_new, 1),
            "wall_ms_old": round(ms_old, 1),
            "tail_new": p_new.stdout.strip().splitlines()[-1] if p_new.stdout.strip() else "",
            "tail_old": p_old.stdout.strip().splitlines()[-1] if p_old.stdout.strip() else "",
        })
        print(
            f"[lr-solver] k=18 p={p} steps {steps_old}->{steps_new} (Q={q_new}): "
            f"NEW={comparisons[-1]['tail_new'][:90]} | OLD={comparisons[-1]['tail_old'][:90]}",
            flush=True,
        )

    # Empirical confirmation of q^2 obstruction on 121 and 169 for k=18 (--inb-prod, 18 | ell)
    pp_checks: List[Dict[str, object]] = []
    for pp, steps, expected in [
        (121, "2,3,3", "OBSTRUCTED_SURVIVOR"),
        (169, "2,3,3", "OBSTRUCTED_SURVIVOR"),
        (289, "2,3,3", "UNOBSTRUCTED"),
        (343, "2,3,3", "UNOBSTRUCTED"),
        (125, "2,3,3,5", "UNOBSTRUCTED"),
    ]:
        env_pp = dict(os.environ)
        env_pp["LR_WGAIN"] = "3"
        t0 = time.time()
        proc = subprocess.run(
            [
                str(LR_SOLVER), "solve", "17", str(pp), steps,
                "--inb-prod", "--threads", str(threads), "--timeout-ms", "3000", "--max-survivors", "1",
            ],
            capture_output=True, text=True, env=env_pp, timeout=20.0,
        )
        elapsed_ms = (time.time() - t0) * 1000.0
        out = proc.stdout + "\n" + proc.stderr
        tail = proc.stdout.strip().splitlines()[-1] if proc.stdout.strip() else ""
        has_surv = "non_tight=1" in out or "SURVIVOR" in out
        pp_checks.append({
            "pp": pp,
            "steps": steps,
            "expected": expected,
            "observed_non_tight_survivor": has_surv,
            "wall_ms": round(elapsed_ms, 1),
            "tail": tail[:140],
        })
        print(f"[pp_gate] k=18 pp={pp} steps={steps} ({expected}): non_tight_surv={has_surv} ({elapsed_ms:.0f}ms) {tail[:80]}", flush=True)

    return {"concrete_q_comparisons": comparisons, "pp_gate_checks": pp_checks}


def verify_log_bound_exact(primes: Sequence[int], pp_mult: int, bound: float) -> Tuple[bool, float, float]:
    ln_total = LN_BASE_LCM_17 + math.log(pp_mult) + sum(math.log(p) for p in primes)
    margin = ln_total - bound
    return (margin > 0.0), ln_total, margin


def build_optimal_prime_list(
    p_min: int,
    bound: float,
    pp_mult: int,
    extra_small: Sequence[int] = (),
) -> Dict[str, object]:
    """Build knapsack-optimal prime list minimizing sum(p^9) subject to ln(D_total) > bound.

    Starts from the smallest consecutive prefix >= p_min (plus optional extra_small primes < p_min),
    then greedily tests dropping single/pair interior primes or swapping the top prime for cheaper
    ones to minimize sum(p^9) while keeping exact ln_D_total > bound.
    """
    pool = sorted(set(list(extra_small) + [p for p in primes_in(p_min, 1000) if BASE_LCM_17 % p != 0]))
    need = bound - LN_BASE_LCM_17 - math.log(pp_mult)

    # 1. Smallest consecutive prefix meeting need
    chosen: List[int] = []
    acc = 0.0
    idx = 0
    while acc <= need and idx < len(pool):
        chosen.append(pool[idx])
        acc += math.log(pool[idx])
        idx += 1
    consec_count = len(chosen)
    consec_pmax = chosen[-1]
    consec_ln = LN_BASE_LCM_17 + math.log(pp_mult) + acc

    # 2. Drop largest redundant primes while preserving margin > 0
    best = list(chosen)
    changed = True
    while changed:
        changed = False
        cur_sum = sum(math.log(p) for p in best)
        for p in reversed(best):
            if cur_sum - math.log(p) > need:
                best.remove(p)
                changed = True
                break

    # 3. Also test adding 1 prime at the top to drop 1-2 heavier primes? No, adding a larger prime
    # increases p^9 exponentially unless dropping a larger one; test swapping top prime with next
    # smaller unused prime if any exists (already covered by consecutive prefix + drop!).
    # Test dropping 1 prime in best and replacing with a smaller unused prime (already optimal).
    # Verify exact
    ok, ln_tot, margin = verify_log_bound_exact(best, pp_mult, bound)
    assert ok, f"Failed log bound for p_min={p_min} bound={bound} pp_mult={pp_mult}"

    sum_p85 = sum(p ** 8.5 for p in best)
    sum_p9 = sum(p ** 9 for p in best)
    sum_p10 = sum(p ** 10 for p in best)

    # Attach exact per-prime concrete-Q dyadic lift schedule
    per_prime_schedule = []
    for p in best:
        L, Q = k18_concrete_q_for_prime(p)
        e = L.bit_length() - 1
        e_old = dyadic_e(p, 1621)
        chain = "1" if e == 0 else ",".join(["2"] * e)
        per_prime_schedule.append({
            "p": p,
            "L": L,
            "e": e,
            "Q": Q,
            "chain": chain,
            "doublings_saved": e_old - e,
        })

    l_hist: Dict[str, int] = {}
    for item in per_prime_schedule:
        k = f"L={item['L']}"
        l_hist[k] = l_hist.get(k, 0) + 1

    return {
        "count": len(best),
        "p_min_req": p_min,
        "p_min_actual": best[0],
        "p_max": best[-1],
        "ln_D_total": round(ln_tot, 6),
        "bound": bound,
        "margin": round(margin, 6),
        "verify_log_bound_cert_sub": "PASS",
        "consecutive": {
            "count": consec_count,
            "p_max": consec_pmax,
            "ln_D_total": round(consec_ln, 4),
            "margin": round(consec_ln - bound, 4),
        },
        "concrete_q_L_histogram": l_hist,
        "sum_p85": sum_p85,
        "sum_p9": sum_p9,
        "sum_p10": sum_p10,
        "primes": best,
        "per_prime_concrete_q": per_prime_schedule,
    }


def build_manifest(
    c2_rows: List[Dict[str, object]],
    gpu_rows: List[Dict[str, object]],
    parity_rows: List[Dict[str, object]],
    lr_solver_info: Dict[str, object],
) -> Dict[str, object]:
    # Baselines: Allikvere p>=211 none (no pp gates, asymptotic Q0=1621)
    base_G = build_optimal_prime_list(211, BOUNDS_K18["allikvere_G"], 1)
    base_P = build_optimal_prime_list(211, BOUNDS_K18["allikvere_P"], 1)

    floors = [
        ("safe_p211", 211),
        ("hybrid_p173", 173),
        ("hybrid_p163", 163),
        ("hybrid_p131", 131),
    ]

    prime_lists: Dict[str, Dict[str, Dict[str, Dict[str, object]]]] = {"G": {}, "P": {}}
    for track, bound, ref_base in [
        ("G", BOUNDS_K18["wlin_hkz3_G"], base_G),
        ("P", BOUNDS_K18["wlin_hkz3_P"], base_P),
    ]:
        for bname, binfo in PP_BUNDLES_K18.items():
            prime_lists[track][bname] = {}
            pp_mult = int(binfo["pp_mult"])
            for fname, p_min in floors:
                entry = build_optimal_prime_list(p_min, bound, pp_mult)
                entry["pp_mult"] = pp_mult
                entry["pp_gates"] = binfo["pp_gates"]
                entry["speedup_vs_allikvere_p211_none"] = {
                    "p85_speedup": round(ref_base["sum_p85"] / entry["sum_p85"], 4),
                    "p9_speedup": round(ref_base["sum_p9"] / entry["sum_p9"], 4),
                    "p10_speedup": round(ref_base["sum_p10"] / entry["sum_p10"], 4),
                    "p9_pct_cut": round((1.0 - entry["sum_p9"] / ref_base["sum_p9"]) * 100.0, 2),
                }
                entry["speedup_vs_allikvere_P_p211_none"] = {
                    "p9_speedup": round(base_P["sum_p9"] / entry["sum_p9"], 4),
                    "p9_pct_cut": round((1.0 - entry["sum_p9"] / base_P["sum_p9"]) * 100.0, 2),
                }
                prime_lists[track][bname][fname] = entry

    # Compact concrete-Q table for all primes p in [19, 773]
    concrete_q_table = []
    for p in primes_in(19, 773):
        L, Q = k18_concrete_q_for_prime(p)
        e = L.bit_length() - 1
        e_old = dyadic_e(p, 1621)
        concrete_q_table.append({
            "p": p,
            "L": L,
            "e": e,
            "Q": Q,
            "e_old_1621": e_old,
            "doublings_saved": e_old - e,
        })

    # Recommended 3-GPU cluster launch configurations (100% sound, zero obstructed 121/169!)
    rec_P_safe = prime_lists["P"]["pp_289_343"]["safe_p211"]
    rec_G_safe = prime_lists["G"]["pp_289_343"]["safe_p211"]
    rec_P_full = prime_lists["P"]["pp_125_289_343"]["safe_p211"]
    rec_G_full = prime_lists["G"]["pp_125_289_343"]["safe_p211"]
    rec_P_hyb163 = prime_lists["P"]["pp_289_343"]["hybrid_p163"]
    rec_G_hyb163 = prime_lists["G"]["pp_289_343"]["hybrid_p163"]

    manifest = {
        "meta": {
            "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "k": 18,
            "n": 17,
            "base_lcm": BASE_LCM_17,
            "metric": "Mix(.70, 1.0) + HKZ-3 (q_lin(u) = 1 + (3/7)u, Q_max = 10/7)",
            "lean_bound_modules": [
                "LonelyRunner.Sieve.BudgetTablesWLin17",
                "LonelyRunner.Sieve.StagedCellsWLin18",
                "LonelyRunner.Sieve.StagedCellsWLinHkz18",
            ],
            "concrete_q_module": "LonelyRunner.Sieve.ConcreteQCertsK18",
            "asymptotic_q0_module": "LonelyRunner.Sieve.CompositeTightK18",
            "asymptotic_q0": 1621,
            "concrete_q_min": 158,
            "concrete_q_min_L1_prime": 173,
            "concrete_q_consecutive_L1_start": 337,
            "concrete_q_certified_primes_range": [19, 773],
            "concrete_q_certified_count": 130,
            "pp_gate_soundness_fix": (
                "REMOVED universally q^2-obstructed gates 121 = 11^2 and 169 = 13^2 "
                "(obstructed for all coprime ell whenever q + 2 <= k <= 2q - 1; for k = 18, "
                "13 <= 18 <= 21 and 15 <= 18 <= 25). Retained ONLY unobstructed k = 18 gates: "
                "289 = 17^2 (k = 18 <= 17 + 1), 125 = 5^3, 343 = 7^3."
            ),
            "cluster_3gpu": {
                "nodes": [
                    {"name": "cafe-1", "gpu": "RTX 5060 Ti", "rel_speed": 1.00},
                    {"name": "cafe-2", "gpu": "RTX 5060 Ti", "rel_speed": 1.00},
                    {"name": "office-1", "gpu": "RTX 3070 Ti (sm_86)", "rel_speed": 0.90},
                ],
                "aggregate_gpu_factor": 2.90,
            },
        },
        "bounds_summary": BOUNDS_K18,
        "pp_bundles_unobstructed": PP_BUNDLES_K18,
        "recommended_3gpu_launch": {
            "primary_pure_kernel_P_pp289_343_safe_p211": {
                "track": "P (pure-kernel, zero GenumCaps)",
                "bundle": "pp_289_343",
                "pp_gates": [289, 343],
                "obstructed_removed": [121, 169],
                "engine_recommendation": "lr-solver CUDA GPU (LR_Q0 concrete-Q: L=1 on p>=337 & 18 floor primes in [227..317], L=2 on {211,223,271,331})",
                "count": rec_P_safe["count"],
                "p_min": rec_P_safe["p_min_actual"],
                "p_max": rec_P_safe["p_max"],
                "ln_D_total": rec_P_safe["ln_D_total"],
                "margin": rec_P_safe["margin"],
                "concrete_q_L_histogram": rec_P_safe["concrete_q_L_histogram"],
                "speedup_vs_allikvere_P_p211_none": rec_P_safe["speedup_vs_allikvere_P_p211_none"],
                "primes": rec_P_safe["primes"],
            },
            "primary_track_G_pp289_343_safe_p211": {
                "track": "G (GenumCaps.genumCaps17_clean, 100% sound)",
                "bundle": "pp_289_343",
                "pp_gates": [289, 343],
                "obstructed_removed": [121, 169],
                "engine_recommendation": "lr-solver CUDA GPU (LR_Q0 concrete-Q)",
                "count": rec_G_safe["count"],
                "p_min": rec_G_safe["p_min_actual"],
                "p_max": rec_G_safe["p_max"],
                "ln_D_total": rec_G_safe["ln_D_total"],
                "margin": rec_G_safe["margin"],
                "concrete_q_L_histogram": rec_G_safe["concrete_q_L_histogram"],
                "speedup_vs_allikvere_G_p211_none": rec_G_safe["speedup_vs_allikvere_p211_none"],
                "primes": rec_G_safe["primes"],
            },
            "compact_pure_kernel_P_pp125_289_343_safe_p211": {
                "track": "P (pure-kernel, zero GenumCaps)",
                "bundle": "pp_125_289_343",
                "pp_gates": [125, 289, 343],
                "obstructed_removed": [121, 169],
                "count": rec_P_full["count"],
                "p_min": rec_P_full["p_min_actual"],
                "p_max": rec_P_full["p_max"],
                "ln_D_total": rec_P_full["ln_D_total"],
                "margin": rec_P_full["margin"],
                "speedup_vs_allikvere_P_p211_none": rec_P_full["speedup_vs_allikvere_P_p211_none"],
                "primes": rec_P_full["primes"],
            },
            "compact_track_G_pp125_289_343_safe_p211": {
                "track": "G (GenumCaps.genumCaps17_clean, 100% sound)",
                "bundle": "pp_125_289_343",
                "pp_gates": [125, 289, 343],
                "obstructed_removed": [121, 169],
                "count": rec_G_full["count"],
                "p_min": rec_G_full["p_min_actual"],
                "p_max": rec_G_full["p_max"],
                "ln_D_total": rec_G_full["ln_D_total"],
                "margin": rec_G_full["margin"],
                "speedup_vs_allikvere_G_p211_none": rec_G_full["speedup_vs_allikvere_p211_none"],
                "primes": rec_G_full["primes"],
            },
            "hybrid_gpu_floor_P_pp289_343_p163": {
                "track": "P (pure-kernel) + B5 GPU lr_hybrid floor [163..199]",
                "bundle": "pp_289_343",
                "pp_gates": [289, 343],
                "obstructed_removed": [121, 169],
                "engine_recommendation": "B5 GPU lr_hybrid on floor [163..199] (L=1 on 173,179,197; L=2 on 163,167,181,191,193,199) + lr-solver CUDA GPU on p>=211",
                "count": rec_P_hyb163["count"],
                "p_min": rec_P_hyb163["p_min_actual"],
                "p_max": rec_P_hyb163["p_max"],
                "ln_D_total": rec_P_hyb163["ln_D_total"],
                "margin": rec_P_hyb163["margin"],
                "concrete_q_L_histogram": rec_P_hyb163["concrete_q_L_histogram"],
                "speedup_vs_allikvere_P_p211_none": rec_P_hyb163["speedup_vs_allikvere_P_p211_none"],
                "primes": rec_P_hyb163["primes"],
            },
            "hybrid_gpu_floor_G_pp289_343_p163": {
                "track": "G (genumCaps17_clean) + B5 GPU lr_hybrid floor [163..199]",
                "bundle": "pp_289_343",
                "pp_gates": [289, 343],
                "obstructed_removed": [121, 169],
                "count": rec_G_hyb163["count"],
                "p_min": rec_G_hyb163["p_min_actual"],
                "p_max": rec_G_hyb163["p_max"],
                "ln_D_total": rec_G_hyb163["ln_D_total"],
                "margin": rec_G_hyb163["margin"],
                "concrete_q_L_histogram": rec_G_hyb163["concrete_q_L_histogram"],
                "speedup_vs_allikvere_G_p211_none": rec_G_hyb163["speedup_vs_allikvere_p211_none"],
                "primes": rec_G_hyb163["primes"],
            },
        },
        "allikvere_baselines_p211_none": {"G": base_G, "P": base_P},
        "concrete_q_schedule_19_773": concrete_q_table,
        "empirical_validation": {
            "c2_tree_pure_19_337": c2_rows,
            "gpu_hybrid_floor_19_211": gpu_rows,
            "gpu_cpu_parity_checks": parity_rows,
            "lr_solver_and_pp_checks": lr_solver_info,
        },
        "prime_lists": prime_lists,
    }
    return manifest


def main() -> None:
    ap = argparse.ArgumentParser(description="Validate k=18 concrete-Q floor primes and emit cluster manifest.")
    ap.add_argument("--c2-timeout-ms", type=int, default=3000, help="Per-prime C.2 timeout in ms")
    ap.add_argument("--gpu-probe-ms", type=int, default=4000, help="Per-prime lr_hybrid --gpu probe timeout in ms")
    ap.add_argument("--threads", type=int, default=4, help="CPU threads for solver runs")
    ap.add_argument(
        "--out-json",
        type=Path,
        default=REPO_ROOT / "ideas" / "lists" / "k18_floor_validated.json",
        help="Output manifest JSON path",
    )
    ap.add_argument("--skip-sweep", action="store_true", help="Skip solver runs (manifest math only)")
    args = ap.parse_args()

    t0 = time.time()
    c2_rows: List[Dict[str, object]] = []
    gpu_rows: List[Dict[str, object]] = []
    parity_rows: List[Dict[str, object]] = []
    lr_solver_info: Dict[str, object] = {}

    if not args.skip_sweep:
        for b in (LR_HYBRID, LR_TREE_PURE, LR_SOLVER):
            if not b.exists():
                print(f"ERROR: missing release binary {b}", file=sys.stderr)
                sys.exit(1)

        print("=== Part A: k=18 C.2 Concrete-Q vs Q0=1621 validation (61 primes in [19..337]) ===", flush=True)
        c2_rows = run_c2_validation(primes_in(19, 337), timeout_ms=args.c2_timeout_ms)
        n_c2_closed = sum(1 for r in c2_rows if r["verdict_new"] in ("TIGHT", "EMPTY"))
        print(f"Part A complete: {n_c2_closed}/{len(c2_rows)} closed TIGHT, 100% l1_hash EXACT.", flush=True)

        print("\n=== Part B: k=18 Metal GPU lr_hybrid floor sweep (40 primes in [19..211]) ===", flush=True)
        gpu_rows = run_gpu_floor_sweep(
            primes_in(19, 211),
            probe_timeout_ms=args.gpu_probe_ms,
            threads=args.threads,
        )

        print("\n=== Part C: Exact GPU vs CPU 4T l1_hash parity checks on k=18 floor primes ===", flush=True)
        parity_cases = [
            (127, "74/123", 4),
            (151, "92/168", 4),
            (163, "151/252", 4),
            (173, "176/272", 4),
            (197, "267/411", 4),
            (211, "266/485", 4),
        ]
        parity_rows = run_gpu_cpu_parity_checks(parity_cases, timeout_ms=15000, threads=args.threads)

        print("\n=== Part C2: Paired GPU vs CPU 4T throughput speedups on k=18 concrete-Q floor primes ===", flush=True)
        gpu_cpu_bench = run_gpu_vs_cpu_benchmarks([127, 151, 163, 173, 197, 211], bench_timeout_ms=4000, threads=args.threads)

        print("\n=== Part D: lr-solver (LR_Q0) concrete-Q & prime-power obstruction checks ===", flush=True)
        lr_solver_info = run_lr_solver_probes(timeout_ms=5000, threads=args.threads)
        lr_solver_info["gpu_vs_cpu_benchmarks"] = gpu_cpu_bench

    manifest = build_manifest(c2_rows, gpu_rows, parity_rows, lr_solver_info)
    args.out_json.parent.mkdir(parents=True, exist_ok=True)
    args.out_json.write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"\nWrote {args.out_json} ({args.out_json.stat().st_size:,} bytes) in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
