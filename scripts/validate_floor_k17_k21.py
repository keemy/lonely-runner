#!/usr/bin/env python3
"""Complete sharded full-tree floor-prime validator and prime-list builder for k = 17..21.

Validates candidate small floor primes p in [29..211] for k = 17, 18, 19, 20, 21 using
the upgraded `lr-solver` (`LR_ORDERLY=4`, `LR_ORDERLY_LEAF=1`, `LR_WSHIFT=1`,
`LR_WGAIN=4`, `LR_DOM3=1`, `--cascade auto` / `LR_SAT_JOINT=1` on multi-prime chains).

Soundness guarantees:
  1. NO `--timeout-ms` is passed to `lr-solver`. Per-prime wall caps are enforced via
     Python `subprocess.run(..., timeout=...)`, eliminating any possibility of `lr-solver`
     reporting `SURVIVOR (tight_only=true)` on a partially explored timed-out tree.
  2. Every `VALIDATED` prime completes 100% of shards `0..N-1` at `LR_SPLIT_DEPTH in {3, 4}`
     with `0` timeouts, `sum(work_items) == total_work_items`, and every shard either
     `EMPTY` or Lean-verified `TIGHT` (with `collected < max_survivors`).
  3. Exact `l1_covers` (sum) and `l1_hash` (wrapping sum mod 2^128 across shards) are
     recorded for every validated prime.
  4. Every non-validated prime is explicitly classified as `EXCLUDED_NON_TIGHT` or
     `EXCLUDED_SLOW` with per-chain diagnostics — never silently dropped.
  5. Built-in `--ref-cpu` spot-check replay verifies bit-for-bit `verdict`, `l1_covers`,
     and `l1_hash` parity on minimal scalar CPU (`LR_GPU=0`, `LR_WGAIN=0`, `LR_HW=0`,
     `LR_CLIQUE=0`, `LR_BRANCH=0`, `LR_DUALINH=0`, `LR_IRRED=0`, `LR_NOGOOD=0`).
  6. Combines validated floor primes + Wave 1 `(M=2048, Q=256)` bounds (`StagedCellsW17..21`)
     + `PrimePowerGate` (`none`, `q2_7c`, `5c_7c`) via `lr-wbounds pick-primes` to emit
     ready-to-run prime lists in `ideas/lists/floor_validated_k17_k21.json`.
"""
from __future__ import annotations

import argparse
import datetime
import json
import math
import os
import re
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SOLVER = Path("/Users/negative/workspace/lonely-runner/tools/solver/target/release/lr-solver")
DEFAULT_WBOUNDS = Path("/Users/negative/workspace/lonely-runner/tools/wbounds/target/release/lr-wbounds")
DEFAULT_OUT_JSON = ROOT / "ideas" / "lists" / "floor_validated_k17_k21.json"

CANDIDATE_PRIMES: list[int] = [
    29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
    167, 173, 179, 181, 191, 193, 197, 199, 211,
]

# Smallest-level-first chain schedules per k.
# Each entry: (chain_str, ell, use_cascade, sat_joint, description)
CHAIN_SCHEDULES: dict[int, list[tuple[str, int, bool, int, str]]] = {
    17: [
        ("1", 1, False, 0, "Band-1 direct tight-only"),
        ("2,2,2,2", 16, False, 0, "dyadic ell=16"),
        ("2,2,2,2,2", 32, False, 0, "dyadic ell=32"),
        ("2,2,2,2,3", 48, True, 1, "mixed ell=48"),
        ("2,3,5", 30, True, 1, "odd-rich ell=30"),
        ("2,2,3,5", 60, True, 1, "odd-rich ell=60"),
    ],
    18: [
        ("2,2,2,2", 16, False, 0, "dyadic ell=16"),
        ("2,2,2,2,2", 32, False, 0, "dyadic ell=32"),
        ("2,2,2,2,3", 48, True, 1, "mixed ell=48"),
        ("2,3,5", 30, True, 1, "odd-rich ell=30"),
        ("2,2,3,5", 60, True, 1, "odd-rich ell=60"),
    ],
    19: [
        ("1", 1, False, 0, "Band-1 direct tight-only"),
        ("2,2,2,2", 16, False, 0, "dyadic ell=16"),
        ("2,2,2,2,2", 32, False, 0, "dyadic ell=32"),
        ("2,2,2,2,3", 48, True, 1, "mixed ell=48"),
        ("2,2,3,5", 60, True, 1, "odd-rich ell=60"),
    ],
    20: [
        ("2,2,5", 20, True, 1, "20|ell kills tight+u*"),
        ("2,2,7", 28, True, 1, "minE=8 ell=28"),
        ("5,7", 35, True, 1, "odd-rich ell=35"),
        ("2,2,2,2,2", 32, False, 0, "dyadic ell=32"),
        ("2,2,5,7", 140, True, 1, "minE=9 20|ell=140"),
    ],
    21: [
        ("3,7", 21, True, 1, "21|ell kills tight"),
        ("3,3,7", 63, True, 1, "minE=9 21|ell=63"),
        ("2,2,2,2,2,2", 64, False, 0, "dyadic ell=64"),
        ("3,7,7", 147, True, 1, "minE=10 21|ell=147"),
    ],
}

# Exact Lean composite tight-lift Q0 thresholds (LonelyRunner/Sieve/CompositeTight*.lean)
# Prime k in {17, 19} use TightOrbit.lean (any Q = ell * p works when tight_only=true).
COMPOSITE_TIGHT_Q0: dict[int, int] = {
    18: 1621,
    20: 1901,
    21: 7141,
}
K20_U19_Q0 = 2081

# Wave 1 materialized (M=2048, Q=256) baseLcm bounds from LonelyRunner/Sieve/StagedCellsW17..21.lean
WAVE1_BOUNDS: dict[int, dict[str, Any]] = {
    17: {
        "n": 16,
        "base_lcm": 12252240,
        "tracks": {
            "G": {"bound": 441.1670, "lean_def": "B_target_16_G_baseLcm"},
            "P": {"bound": 446.8025, "lean_def": "B_target_16_P_baseLcm"},
        },
        "pp_bundles": {
            "none": {"mult": 1, "gates": []},
            "q2_7c": {"mult": 119119, "gates": [343, 121, 169, 289]},
            "5c_7c": {"mult": 2977975, "gates": [125, 343, 121, 169, 289]},
        },
        "safe_baseline_pmin": 211,
    },
    18: {
        "n": 17,
        "base_lcm": 12252240,
        "tracks": {
            "G": {"bound": 512.3971, "lean_def": "B_target_17_G_baseLcm"},
            "P": {"bound": 522.7510, "lean_def": "B_target_17_P_baseLcm"},
        },
        "pp_bundles": {
            "none": {"mult": 1, "gates": []},
            "q2_7c": {"mult": 119119, "gates": [343, 121, 169, 289]},
            "5c_7c": {"mult": 2977975, "gates": [125, 343, 121, 169, 289]},
        },
        "safe_baseline_pmin": 211,
    },
    19: {
        "n": 18,
        "base_lcm": 232792560,
        "tracks": {
            "G_SetII": {"bound": 592.8470, "lean_def": "B_target_18_G_SetII_baseLcm"},
            "G_SetI": {"bound": 599.4480, "lean_def": "B_target_18_G_SetI_baseLcm"},
            "P": {"bound": 607.7126, "lean_def": "B_target_18_P_baseLcm"},
        },
        "pp_bundles": {
            "none": {"mult": 1, "gates": []},
            "q2_7c": {"mult": 2263261, "gates": [343, 121, 169, 289, 361]},
            "5c_7c": {"mult": 56581525, "gates": [125, 343, 121, 169, 289, 361]},
        },
        "safe_baseline_pmin": 211,
    },
    20: {
        "n": 19,
        "base_lcm": 232792560,
        "tracks": {
            "G": {"bound": 680.9709, "lean_def": "B_target_19_G_baseLcm"},
            "P": {"bound": 706.0742, "lean_def": "B_target_19_P_baseLcm"},
        },
        "pp_bundles": {
            "none": {"mult": 1, "gates": []},
            "q2_7c": {"mult": 2263261, "gates": [343, 121, 169, 289, 361]},
        },
        "safe_baseline_pmin": 211,
    },
    21: {
        "n": 20,
        "base_lcm": 232792560,
        "tracks": {
            "G": {"bound": 780.7272, "lean_def": "B_target_20_G_baseLcm"},
            "P": {"bound": 815.2810, "lean_def": "B_target_20_P_baseLcm"},
        },
        "pp_bundles": {
            "none": {"mult": 1, "gates": []},
            "q2_7c": {"mult": 2263261, "gates": [343, 121, 169, 289, 361]},
        },
        "safe_baseline_pmin": 211,
    },
}


def parse_solver_output(stdout: str, stderr: str) -> dict[str, Any]:
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    l0 = lines[0] if lines else ""
    verdict = l0.split()[0] if l0 else "NONE"

    def grab_int(pat: str, text: str) -> int | None:
        m = re.search(pat, text)
        return int(m.group(1)) if m else None

    l1_covers = grab_int(r"l1_covers=(\d+)", stdout)
    m_lh = re.search(r"l1_hash=([0-9a-fA-F]{32})", stdout)
    l1_hash = m_lh.group(1).lower() if m_lh else None
    lifts = grab_int(r"lifts=(\d+)", stdout)
    cover_nodes = grab_int(r"cover_nodes=(\d+)", stdout)
    collected = grab_int(r"total survivors collected:\s*(\d+)", stdout)
    if collected is None and verdict == "EMPTY":
        collected = 0

    tight_only = True if "tight_only=true" in stdout else (False if "tight_only=false" in stdout else None)
    non_tight = grab_int(r"non_tight=(\d+)", stdout)
    tight_lift_only = True if "tight_lift_only=true" in stdout else (False if "tight_lift_only=false" in stdout else None)
    non_tight_lift = grab_int(r"non_tight_lift=(\d+)", stdout)
    u19_tight = grab_int(r"u19_tight=(\d+)", stdout)
    non_tight_or_u19_lift = grab_int(r"non_tight_or_u19_lift=(\d+)", stdout)

    work_items = None
    total_work_items = None
    m_sh = re.search(r"SHARD\s+\d+/\d+:\s+(\d+)\s+of\s+(\d+)\s+work items", stderr)
    if m_sh:
        work_items = int(m_sh.group(1))
        total_work_items = int(m_sh.group(2))

    return {
        "verdict": verdict,
        "l1_covers": l1_covers,
        "l1_hash": l1_hash,
        "lifts": lifts,
        "cover_nodes": cover_nodes,
        "collected": collected,
        "tight_only": tight_only,
        "non_tight": non_tight,
        "tight_lift_only": tight_lift_only,
        "non_tight_lift": non_tight_lift,
        "u19_tight": u19_tight,
        "non_tight_or_u19_lift": non_tight_or_u19_lift,
        "work_items": work_items,
        "total_work_items": total_work_items,
        "header": l0,
    }


def shard_is_soundly_closed(k: int, p: int, ell: int, parsed: dict[str, Any], max_survivors: int) -> tuple[bool, str]:
    """Return (is_closed, verdict_label) under strict Lean-verified soundness rules."""
    v = parsed["verdict"]
    if v == "EMPTY":
        return True, "EMPTY"
    if v != "SURVIVOR":
        return False, f"BAD_VERDICT:{v}"
    collected = parsed["collected"]
    if collected is None or collected >= max_survivors:
        return False, "SURVIVOR_CAP_HIT"

    q = ell * p
    if k in (17, 19):
        # Prime k: TightOrbit.lean closes any lift of the mod-p tight orbit.
        if parsed["tight_only"] is True and parsed["non_tight"] == 0:
            return True, "TIGHT"
        return False, f"NON_TIGHT(non_tight={parsed['non_tight']})"

    if k == 18:
        if parsed["tight_lift_only"] is True and parsed["non_tight_lift"] == 0 and q >= COMPOSITE_TIGHT_Q0[18]:
            return True, "TIGHT"
        if parsed["tight_lift_only"] is True and parsed["non_tight_lift"] == 0:
            return False, f"TIGHT_Q_TOO_SMALL(Q={q}<{COMPOSITE_TIGHT_Q0[18]})"
        return False, f"NON_TIGHT(non_tight_lift={parsed['non_tight_lift']})"

    if k == 20:
        if parsed["tight_lift_only"] is True and parsed["non_tight_lift"] == 0 and q >= COMPOSITE_TIGHT_Q0[20]:
            return True, "TIGHT"
        if parsed["non_tight_or_u19_lift"] == 0 and q >= K20_U19_Q0:
            return True, "TIGHT_U19"
        if parsed["non_tight_or_u19_lift"] == 0:
            return False, f"TIGHT_Q_TOO_SMALL(Q={q}<{K20_U19_Q0})"
        return False, f"NON_TIGHT(non_tight_or_u19={parsed['non_tight_or_u19_lift']})"

    if k == 21:
        if parsed["tight_lift_only"] is True and parsed["non_tight_lift"] == 0 and q >= COMPOSITE_TIGHT_Q0[21]:
            return True, "TIGHT"
        if parsed["tight_lift_only"] is True and parsed["non_tight_lift"] == 0:
            return False, f"TIGHT_Q_TOO_SMALL(Q={q}<{COMPOSITE_TIGHT_Q0[21]})"
        return False, f"NON_TIGHT(non_tight_lift={parsed['non_tight_lift']})"

    return False, "UNSUPPORTED_K"


def combine_l1_hashes(hashes: list[str]) -> str:
    """lr-solver accumulates l1_hash via u128::wrapping_add across all L1 covers."""
    total = 0
    mask = (1 << 128) - 1
    for h in hashes:
        total = (total + int(h, 16)) & mask
    return f"{total:032x}"


def run_knuth_estimate(solver_bin: Path, n: int, p: int, threads: int) -> tuple[float, float]:
    env = os.environ.copy()
    env["LR_ORDERLY"] = "4"
    env["LR_ORDERLY_LEAF"] = "1"
    proc = subprocess.run(
        [str(solver_bin), "knuth", str(n), str(p), "10000", str(threads), "42"],
        env=env,
        capture_output=True,
        text=True,
    )
    m = re.search(r"nodes=(\S+).*?l1=(\S+)", proc.stdout)
    if not m:
        return -1.0, -1.0
    return float(m.group(1)), float(m.group(2))


def make_solver_env(
    split_depth: int,
    shard_idx: int,
    shard_total: int,
    sat_joint: int,
    use_gpu: bool,
    ref_cpu: bool = False,
) -> dict[str, str]:
    env = os.environ.copy()
    # Clear any inherited solver tuning vars
    for key in list(env.keys()):
        if key.startswith("LR_"):
            del env[key]
    env["LR_ORDERLY"] = "4"
    env["LR_ORDERLY_LEAF"] = "1"
    env["LR_WSHIFT"] = "1"
    env["LR_DOM3"] = "1"
    env["LR_SPLIT_DEPTH"] = str(split_depth)
    env["LR_SHARD_INFO"] = "1"
    env["LR_SHARD"] = f"{shard_idx}/{shard_total}"
    if ref_cpu:
        env["LR_GPU"] = "0"
        env["LR_WGAIN"] = "0"
        env["LR_HW"] = "0"
        env["LR_CLIQUE"] = "0"
        env["LR_BRANCH"] = "0"
        env["LR_DUALINH"] = "0"
        env["LR_IRRED"] = "0"
        env["LR_NOGOOD"] = "0"
        env["LR_SAT_JOINT"] = "0"
    else:
        env["LR_GPU"] = "1" if use_gpu else "0"
        env["LR_WGAIN"] = "4"
        env["LR_SAT_JOINT"] = str(sat_joint)
    return env


def run_sharded_chain(
    solver_bin: Path,
    k: int,
    p: int,
    chain: str,
    ell: int,
    use_cascade: bool,
    sat_joint: int,
    split_depth: int,
    shard_total: int,
    threads: int,
    max_survivors: int,
    timeout_s: float,
    use_gpu: bool = False,
    ref_cpu: bool = False,
) -> dict[str, Any]:
    """Run all shards 0..shard_total-1 for (k, p, chain) with strict wall-time enforcement."""
    n = k - 1
    t_start = time.perf_counter()
    shards_out: list[dict[str, Any]] = []
    total_work_items_ref: int | None = None
    work_items_sum = 0
    total_l1_covers = 0
    total_cover_nodes = 0
    total_lifts = 0
    hashes: list[str] = []
    verdicts: set[str] = set()

    for s_idx in range(shard_total):
        elapsed = time.perf_counter() - t_start
        rem = timeout_s - elapsed
        if rem <= 0.5:
            return {
                "status": "TIMEOUT",
                "chain": chain,
                "ell": ell,
                "split_depth": split_depth,
                "shard_total": shard_total,
                "completed_shards": s_idx,
                "wall_s": round(elapsed, 3),
                "reason": f"Exceeded {timeout_s:.1f}s cap before shard {s_idx}/{shard_total}",
            }

        env = make_solver_env(
            split_depth=split_depth,
            shard_idx=s_idx,
            shard_total=shard_total,
            sat_joint=sat_joint,
            use_gpu=use_gpu,
            ref_cpu=ref_cpu,
        )
        cmd = [
            str(solver_bin),
            "solve",
            str(n),
            str(p),
            chain,
            "--threads",
            str(threads),
            "--max-survivors",
            str(max_survivors),
        ]
        if use_cascade and not ref_cpu:
            cmd.extend(["--cascade", "auto"])

        t0 = time.perf_counter()
        try:
            proc = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=rem)
        except subprocess.TimeoutExpired:
            return {
                "status": "TIMEOUT",
                "chain": chain,
                "ell": ell,
                "split_depth": split_depth,
                "shard_total": shard_total,
                "completed_shards": s_idx,
                "wall_s": round(time.perf_counter() - t_start, 3),
                "reason": f"Shard {s_idx}/{shard_total} exceeded remaining cap ({rem:.1f}s)",
            }
        dt = time.perf_counter() - t0
        if proc.returncode != 0:
            return {
                "status": "ERROR",
                "chain": chain,
                "ell": ell,
                "wall_s": round(time.perf_counter() - t_start, 3),
                "reason": f"rc={proc.returncode}: {proc.stderr.strip()[:200]}",
            }

        parsed = parse_solver_output(proc.stdout, proc.stderr)
        ok, label = shard_is_soundly_closed(k, p, ell, parsed, max_survivors)
        if not ok:
            return {
                "status": "NON_TIGHT" if ("NON_TIGHT" in label or "SURVIVOR_CAP_HIT" in label or "TIGHT_Q_TOO_SMALL" in label) else "ERROR",
                "chain": chain,
                "ell": ell,
                "split_depth": split_depth,
                "shard_total": shard_total,
                "failed_shard": s_idx,
                "wall_s": round(time.perf_counter() - t_start, 3),
                "reason": label,
                "collected": parsed["collected"],
                "non_tight": parsed["non_tight"],
                "non_tight_lift": parsed["non_tight_lift"],
            }

        if parsed["total_work_items"] is not None:
            if total_work_items_ref is None:
                total_work_items_ref = parsed["total_work_items"]
            elif total_work_items_ref != parsed["total_work_items"]:
                return {
                    "status": "ERROR",
                    "chain": chain,
                    "ell": ell,
                    "wall_s": round(time.perf_counter() - t_start, 3),
                    "reason": f"Inconsistent total_work_items: {total_work_items_ref} vs {parsed['total_work_items']}",
                }
        if parsed["work_items"] is not None:
            work_items_sum += parsed["work_items"]

        verdicts.add(label)
        total_l1_covers += parsed["l1_covers"] or 0
        total_cover_nodes += parsed["cover_nodes"] or 0
        total_lifts += parsed["lifts"] or 0
        if parsed["l1_hash"]:
            hashes.append(parsed["l1_hash"])
        shards_out.append({
            "shard": f"{s_idx}/{shard_total}",
            "verdict": label,
            "work_items": parsed["work_items"],
            "l1_covers": parsed["l1_covers"],
            "l1_hash": parsed["l1_hash"],
            "collected": parsed["collected"],
            "wall_s": round(dt, 3),
        })

    if total_work_items_ref is not None and work_items_sum != total_work_items_ref:
        return {
            "status": "ERROR",
            "chain": chain,
            "ell": ell,
            "wall_s": round(time.perf_counter() - t_start, 3),
            "reason": f"Partition mismatch: sum(work_items)={work_items_sum} != total={total_work_items_ref}",
        }

    overall_verdict = "EMPTY" if verdicts == {"EMPTY"} else ("TIGHT_U19" if "TIGHT_U19" in verdicts else "TIGHT")
    return {
        "status": "VALIDATED",
        "verdict": overall_verdict,
        "chain": chain,
        "ell": ell,
        "cascade": use_cascade and not ref_cpu,
        "sat_joint": 0 if ref_cpu else sat_joint,
        "use_gpu": False if ref_cpu else use_gpu,
        "split_depth": split_depth,
        "shard_total": shard_total,
        "total_work_items": total_work_items_ref,
        "l1_covers": total_l1_covers,
        "l1_hash": combine_l1_hashes(hashes),
        "cover_nodes": total_cover_nodes,
        "lifts": total_lifts,
        "wall_s": round(time.perf_counter() - t_start, 3),
        "shards": shards_out,
    }


def validate_one_prime(
    solver_bin: Path,
    k: int,
    p: int,
    threads: int,
    per_prime_cap_s: float,
    max_survivors: int,
) -> dict[str, Any]:
    """Validate candidate prime p for k using smallest-level-first chain cascade."""
    n = k - 1
    t_prime_start = time.perf_counter()
    knuth_nodes, knuth_l1 = run_knuth_estimate(solver_bin, n, p, threads)

    # Choose split depth and shard count based on tree size so sharding is genuine
    # without creating empty-shard overhead on 1-item Band-1 trees.
    if knuth_nodes < 1e4:
        split_depth, shard_total = 3, 1
    elif knuth_nodes < 5e6:
        split_depth, shard_total = 3, 4
    else:
        split_depth, shard_total = 4, 4

    # Only try chain="1" on Band-1 primes (p < 2*k) where half_p <= n.
    schedule = CHAIN_SCHEDULES[k]
    attempts: list[dict[str, Any]] = []
    saw_non_tight = False
    saw_timeout = False

    # Cap per-chain timeout so we can try multiple chains within per_prime_cap_s.
    # For intractably huge trees (Knuth > 5e8 nodes or > 1e9 l1, which need >> 180s),
    # probe the cheapest chain briefly (2.5s for >5e9/>1e10, 5s for >5e8/>1e9) to
    # distinguish immediate NON_TIGHT from EXCLUDED_SLOW cleanly.
    is_very_huge = (knuth_nodes > 5e9 or knuth_l1 > 1e10)
    is_huge_tree = is_very_huge or (knuth_nodes > 5e8 or knuth_l1 > 1e9)

    for idx, (chain, ell, use_cascade, sat_joint, desc) in enumerate(schedule):
        if chain == "1" and p >= 2 * k:
            continue
        elapsed = time.perf_counter() - t_prime_start
        rem_total = per_prime_cap_s - elapsed
        if rem_total <= 1.0:
            saw_timeout = True
            break

        # Allocate time for this chain attempt
        remaining_chains = sum(1 for c, *_ in schedule[idx:] if not (c == "1" and p >= 2 * k))
        if is_very_huge:
            chain_cap = min(rem_total, 2.5)
        elif is_huge_tree:
            chain_cap = min(rem_total, 5.0)
        else:
            chain_cap = min(rem_total, max(12.0, rem_total / max(1, remaining_chains)))

        use_gpu = (knuth_nodes > 2e7 and not use_cascade and chain != "1")
        res = run_sharded_chain(
            solver_bin=solver_bin,
            k=k,
            p=p,
            chain=chain,
            ell=ell,
            use_cascade=use_cascade,
            sat_joint=sat_joint,
            split_depth=split_depth,
            shard_total=shard_total,
            threads=threads,
            max_survivors=max_survivors,
            timeout_s=chain_cap,
            use_gpu=use_gpu,
        )
        attempts.append({
            "chain": chain,
            "ell": ell,
            "status": res["status"],
            "wall_s": res.get("wall_s"),
            "reason": res.get("reason", res.get("verdict", "")),
        })

        if res["status"] == "VALIDATED":
            res["k"] = k
            res["n"] = n
            res["p"] = p
            res["knuth_nodes"] = knuth_nodes
            res["knuth_l1"] = knuth_l1
            res["total_wall_s"] = round(time.perf_counter() - t_prime_start, 3)
            res["attempts"] = attempts
            return res
        if res["status"] == "NON_TIGHT":
            saw_non_tight = True
        elif res["status"] == "TIMEOUT":
            saw_timeout = True
            if is_huge_tree:
                # Huge tree already timed out on cheapest chain; deeper chains will only be slower.
                break

    # Classify non-validated prime cleanly
    if saw_non_tight and not saw_timeout:
        final_status = "EXCLUDED_NON_TIGHT"
    elif saw_timeout and not saw_non_tight:
        final_status = "EXCLUDED_SLOW"
    else:
        # Both seen: non-tight at shallow levels, timed out at deeper levels
        final_status = "EXCLUDED_SLOW"

    return {
        "status": final_status,
        "k": k,
        "n": n,
        "p": p,
        "knuth_nodes": knuth_nodes,
        "knuth_l1": knuth_l1,
        "total_wall_s": round(time.perf_counter() - t_prime_start, 3),
        "attempts": attempts,
    }


def run_ref_cpu_spot_checks(
    solver_bin: Path,
    results: dict[str, dict[str, Any]],
    threads: int,
    max_survivors: int,
    per_k_limit: int = 3,
) -> list[dict[str, Any]]:
    """Replay up to per_k_limit validated primes per k on minimal scalar CPU (--ref-cpu)."""
    checks: list[dict[str, Any]] = []
    for k_str in sorted(results.keys(), key=int):
        k = int(k_str)
        validated = [
            entry for entry in results[k_str].values()
            if entry.get("status") == "VALIDATED"
        ]
        # Prefer fastest validated primes so --ref-cpu replays finish cleanly & deterministically
        validated.sort(key=lambda e: e.get("wall_s", 1e9))
        for entry in validated[:per_k_limit]:
            p = entry["p"]
            chain = entry["chain"]
            ell = entry["ell"]
            split_depth = entry["split_depth"]
            shard_total = entry["shard_total"]
            rep = run_sharded_chain(
                solver_bin=solver_bin,
                k=k,
                p=p,
                chain=chain,
                ell=ell,
                use_cascade=False,
                sat_joint=0,
                split_depth=split_depth,
                shard_total=shard_total,
                threads=threads,
                max_survivors=max_survivors,
                timeout_s=max(60.0, entry["wall_s"] * 10.0),
                use_gpu=False,
                ref_cpu=True,
            )
            parity_ok = (
                rep["status"] == "VALIDATED"
                and rep["verdict"] == entry["verdict"]
                and rep["l1_covers"] == entry["l1_covers"]
                and rep["l1_hash"] == entry["l1_hash"]
            )
            checks.append({
                "k": k,
                "p": p,
                "chain": chain,
                "ell": ell,
                "split_depth": split_depth,
                "shard_total": shard_total,
                "prod_verdict": entry["verdict"],
                "ref_verdict": rep.get("verdict", rep["status"]),
                "prod_l1_covers": entry["l1_covers"],
                "ref_l1_covers": rep.get("l1_covers"),
                "prod_l1_hash": entry["l1_hash"],
                "ref_l1_hash": rep.get("l1_hash"),
                "prod_wall_s": entry["wall_s"],
                "ref_wall_s": rep.get("wall_s"),
                "parity_ok": parity_ok,
            })
            print(
                f"  [ref-cpu] k={k} p={p} chain={chain} "
                f"parity={'PASS' if parity_ok else 'FAIL'} "
                f"l1={rep.get('l1_covers')} hash={rep.get('l1_hash')} ({rep.get('wall_s')}s)",
                flush=True,
            )
    return checks


def run_pick_primes(
    wbounds_bin: Path,
    k: int,
    bound: float,
    d_val: int,
    p_min: int,
    extras: list[int],
    pp_mult: int,
) -> dict[str, Any]:
    cmd = [
        str(wbounds_bin),
        "pick-primes",
        "--k", str(k),
        "--bound", f"{bound:.6f}",
        "--d", str(d_val),
        "--p-min", str(p_min),
        "--pp-mult", str(pp_mult),
    ]
    if extras:
        cmd.extend(["--extras", ",".join(str(x) for x in extras)])
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    out = proc.stdout

    # Parse Primes, Consecutive, Knapsack DP, and verify_log_bound_cert_sub from lr-wbounds pick-primes
    m_list = re.search(r"Primes:\s*\[([0-9,\s]+)\]", out)
    if not m_list:
        matches = re.findall(r"\[([0-9]+(?:,\s*[0-9]+)+)\]", out)
        primes = [int(x.strip()) for x in matches[-1].split(",")] if matches else []
    else:
        primes = [int(x.strip()) for x in m_list.group(1).split(",") if x.strip()]

    m_consec = re.search(r"Consecutive:\s*count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)", out)
    consec_info = None
    if m_consec:
        consec_info = {
            "count": int(m_consec.group(1)),
            "p_max": int(m_consec.group(2)),
            "log_n": float(m_consec.group(3)),
            "margin": float(m_consec.group(4)),
        }
    cert_pass = "verify_log_bound_cert_sub: PASS" in out

    ln_d_eff = math.log(d_val * pp_mult) + sum(math.log(p) for p in primes)
    margin = ln_d_eff - bound
    return {
        "count": len(primes),
        "p_min_actual": min(primes) if primes else None,
        "p_max": max(primes) if primes else None,
        "ln_D_total": round(ln_d_eff, 6),
        "bound": bound,
        "margin": round(margin, 6),
        "verified_ge_bound": (ln_d_eff >= bound) and cert_pass,
        "verify_log_bound_cert_sub": "PASS" if cert_pass else "FAIL",
        "consecutive": consec_info,
        "primes": primes,
        "cost_p85": sum(p ** 8.5 for p in primes),
        "cost_p10": sum(p ** 10.0 for p in primes),
        "raw_stdout": out.strip(),
    }


def build_final_prime_lists(
    wbounds_bin: Path,
    results: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Use lr-wbounds pick-primes to combine validated floor primes + Wave 1 bounds + ppGates."""
    lists_out: dict[str, Any] = {}
    for k in (17, 18, 19, 20, 21):
        cfg = WAVE1_BOUNDS[k]
        k_res = results.get(str(k), {})
        validated_floor = sorted(
            int(p) for p, entry in k_res.items()
            if entry.get("status") == "VALIDATED" and int(p) < cfg["safe_baseline_pmin"]
        )
        # Note: if p=211 itself was validated, it is already included by --p-min 211.
        p_min_safe = cfg["safe_baseline_pmin"]
        k_out: dict[str, Any] = {
            "k": k,
            "n": cfg["n"],
            "base_lcm": cfg["base_lcm"],
            "safe_baseline_pmin": p_min_safe,
            "validated_floor_extras": validated_floor,
            "tracks": {},
        }
        for track_name, tcfg in cfg["tracks"].items():
            bound = tcfg["bound"]
            # Safe baseline: p >= 211, no ppGates
            base_safe = run_pick_primes(wbounds_bin, k, bound, cfg["base_lcm"], p_min_safe, [], 1)
            track_entry: dict[str, Any] = {
                "bound": bound,
                "lean_def": tcfg["lean_def"],
                "baseline_safe_p211_none": {k2: v2 for k2, v2 in base_safe.items() if k2 != "raw_stdout"},
                "bundles": {},
            }
            for bname, bcfg in cfg["pp_bundles"].items():
                # 1) Safe p >= 211 with pp bundle
                safe_b = run_pick_primes(wbounds_bin, k, bound, cfg["base_lcm"], p_min_safe, [], bcfg["mult"])
                # 2) Validated floor extras + p >= 211 with pp bundle
                floor_b = run_pick_primes(wbounds_bin, k, bound, cfg["base_lcm"], p_min_safe, validated_floor, bcfg["mult"])
                save_p85_vs_safe_none = 1.0 - (floor_b["cost_p85"] / base_safe["cost_p85"])
                save_p10_vs_safe_none = 1.0 - (floor_b["cost_p10"] / base_safe["cost_p10"])
                save_p85_vs_safe_same = 1.0 - (floor_b["cost_p85"] / safe_b["cost_p85"])
                save_p10_vs_safe_same = 1.0 - (floor_b["cost_p10"] / safe_b["cost_p10"])
                track_entry["bundles"][bname] = {
                    "pp_mult": bcfg["mult"],
                    "pp_gates": bcfg["gates"],
                    "safe_p211": {k2: v2 for k2, v2 in safe_b.items() if k2 != "raw_stdout"},
                    "with_validated_floor": {k2: v2 for k2, v2 in floor_b.items() if k2 != "raw_stdout"},
                    "savings_vs_safe_p211_none": {
                        "p85_pct": round(save_p85_vs_safe_none * 100.0, 2),
                        "p10_pct": round(save_p10_vs_safe_none * 100.0, 2),
                        "p85_speedup": round(base_safe["cost_p85"] / floor_b["cost_p85"], 3),
                        "p10_speedup": round(base_safe["cost_p10"] / floor_b["cost_p10"], 3),
                    },
                    "savings_floor_only_vs_safe_same_bundle": {
                        "p85_pct": round(save_p85_vs_safe_same * 100.0, 2),
                        "p10_pct": round(save_p10_vs_safe_same * 100.0, 2),
                    },
                }
            k_out["tracks"][track_name] = track_entry
        lists_out[str(k)] = k_out
    return lists_out


def save_json(path: Path, payload: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(payload, indent=2) + "\n")
    tmp.replace(path)


def main() -> None:
    ap = argparse.ArgumentParser(description="Resumable sharded floor-prime validator for k = 17..21")
    ap.add_argument("--solver", type=Path, default=DEFAULT_SOLVER)
    ap.add_argument("--wbounds", type=Path, default=DEFAULT_WBOUNDS)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT_JSON)
    ap.add_argument("--ks", type=str, default="17,18,19,20,21", help="Comma-separated k values")
    ap.add_argument("--primes", type=str, default="", help="Optional comma-separated subset of primes")
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--workers", type=int, default=4, help="Concurrent prime workers")
    ap.add_argument("--cap-s", type=float, default=60.0, help="Per-prime wall-time cap in seconds")
    ap.add_argument("--max-survivors", type=int, default=100)
    ap.add_argument("--resume", action="store_true", help="Skip (k, p) already present in --out")
    ap.add_argument("--ref-cpu-only", action="store_true", help="Only run --ref-cpu spot checks on existing results")
    ap.add_argument("--pick-only", action="store_true", help="Only rebuild prime lists from existing results")
    ap.add_argument("--ref-cpu-per-k", type=int, default=3)
    args = ap.parse_args()

    ks = [int(x.strip()) for x in args.ks.split(",") if x.strip()]
    primes = [int(x.strip()) for x in args.primes.split(",") if x.strip()] if args.primes else CANDIDATE_PRIMES

    if args.out.exists():
        data = json.loads(args.out.read_text())
    else:
        data = {
            "meta": {},
            "validation": {},
            "ref_cpu_spot_checks": [],
            "prime_lists": {},
        }

    data["meta"] = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "solver_bin": str(args.solver),
        "wbounds_bin": str(args.wbounds),
        "threads": args.threads,
        "per_prime_cap_s": args.cap_s,
        "max_survivors": args.max_survivors,
        "candidate_primes": CANDIDATE_PRIMES,
    }

    if not args.ref_cpu_only and not args.pick_only:
        from concurrent.futures import ThreadPoolExecutor, as_completed
        for k in ks:
            k_key = str(k)
            if k_key not in data["validation"]:
                data["validation"][k_key] = {}
            todo = [p for p in primes if not (args.resume and str(p) in data["validation"][k_key])]
            print(f"\n=== Validating k={k} (n={k-1}), {len(todo)}/{len(primes)} primes, workers={args.workers}, threads={args.threads}, cap={args.cap_s}s ===", flush=True)
            if not todo:
                continue
            with ThreadPoolExecutor(max_workers=max(1, args.workers)) as ex:
                futs = {
                    ex.submit(
                        validate_one_prime,
                        args.solver,
                        k,
                        p,
                        args.threads,
                        args.cap_s,
                        args.max_survivors,
                    ): p
                    for p in todo
                }
                for fut in as_completed(futs):
                    p = futs[fut]
                    res = fut.result()
                    data["validation"][k_key][str(p)] = res
                    # Keep keys numerically sorted in saved JSON
                    data["validation"][k_key] = {
                        str(pk): data["validation"][k_key][str(pk)]
                        for pk in sorted((int(x) for x in data["validation"][k_key].keys()))
                    }
                    save_json(args.out, data)
                    if res["status"] == "VALIDATED":
                        print(
                            f"  [VALIDATED] k={k} p={p:3d} chain={res['chain']} ell={res['ell']} "
                            f"verdict={res['verdict']} l1={res['l1_covers']} hash={res['l1_hash']} "
                            f"wall={res['wall_s']}s",
                            flush=True,
                        )
                    else:
                        last_r = res["attempts"][-1]["reason"] if res["attempts"] else "none"
                        print(
                            f"  [{res['status']}] k={k} p={p:3d} knuth_nodes={res['knuth_nodes']:.2e} "
                            f"wall={res['total_wall_s']}s last={last_r}",
                            flush=True,
                        )

    if not args.pick_only:
        print("\n=== Running --ref-cpu spot-check replays ===", flush=True)
        data["ref_cpu_spot_checks"] = run_ref_cpu_spot_checks(
            solver_bin=args.solver,
            results=data["validation"],
            threads=args.threads,
            max_survivors=args.max_survivors,
            per_k_limit=args.ref_cpu_per_k,
        )
        save_json(args.out, data)

    print("\n=== Building final prime lists via lr-wbounds pick-primes ===", flush=True)
    data["prime_lists"] = build_final_prime_lists(args.wbounds, data["validation"])
    save_json(args.out, data)
    print(f"Saved results to {args.out}", flush=True)


if __name__ == "__main__":
    main()
