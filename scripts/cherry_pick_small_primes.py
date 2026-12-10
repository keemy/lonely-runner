#!/usr/bin/env python3
"""Systematic small-prime cherry-picking sweep across k = 16..21 (n = 15..20).

Explores small primes p in [29..127] with patient 30-60s timeouts across three engines:
  1. Band-1 / tiny primes (p in [29..79]): `lr_tree_pure` (45-60s timeout) using
     exact Lean-verified Concrete-Q schedules (`ConcreteQCertsK12_16`, `ConcreteQCertsK17`,
     `ConcreteQCertsK18`, `CompositeTightQ0`, `ConcreteQCertsK20`).
  2. Low-L cherry primes (p in [53..127]): `lr_hybrid --gpu` (Metal GPU, Concrete-Q,
     30-45s timeout) plus stratified shard-based ETA estimation on timed-out candidates.
  3. Deep-lift fallback (`k = 16, 17, 18`): `lr-solver` (`LR_GPU=1`, `LR_ORDERLY=5`,
     `LR_Q0=<Q_concrete>`) on dyadic and mixed-radix chains.
  4. Scalar `--threads 1 --no-wgain` bit-exact `l1_hash` parity verification on all
     fast closures (< 15s).
  5. Exact cumulative extra nats & `lr-wbounds pick-primes` dropped top primes per k
     against Wave 10 `WSqrt + HKZ-3 + Deg2` Track G & Track P bounds.

Strictly owns:
  - scripts/cherry_pick_small_primes.py
  - ideas/lists/small_prime_cherries_k16_k21.json
  - ideas/RESULTS_w11_small_prime_cherry.md
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SOLVER_DIR = REPO_ROOT / "tools" / "solver" / "target" / "release"
DEFAULT_OUT_JSON = REPO_ROOT / "ideas" / "lists" / "small_prime_cherries_k16_k21.json"


# ---------------------------------------------------------------------------
# Exact Lean-verified Concrete-Q Schedules (k = 16..21)
# ---------------------------------------------------------------------------

# k = 16 (n = 15): LonelyRunner/Sieve/ConcreteQCertsK12_16.lean
K16_L: Dict[int, int] = {
    17: 8, 19: 8, 23: 8, 29: 8, 31: 8,
    37: 4, 41: 4, 43: 4, 47: 4, 53: 4, 67: 4,
    59: 2, 61: 2, 71: 2, 73: 2, 79: 2, 83: 2, 89: 2, 97: 2, 101: 2, 103: 2,
    107: 2, 109: 2, 113: 2, 127: 2, 131: 2, 137: 2, 139: 2, 149: 2, 163: 2,
    173: 2, 179: 2, 191: 2, 193: 2, 227: 2, 233: 2,
    151: 1, 157: 1, 167: 1, 181: 1, 197: 1, 199: 1, 211: 1, 223: 1, 229: 1,
}

# k = 18 (n = 17): LonelyRunner/Sieve/ConcreteQCertsK18.lean
K18_L: Dict[int, int] = {
    19: 32, 23: 32,
    29: 16, 31: 16, 37: 16, 41: 16, 43: 16, 47: 16, 53: 16,
    59: 8, 73: 8,
    61: 4, 67: 4, 71: 4, 83: 4, 89: 4, 101: 4, 107: 4, 109: 4, 113: 4, 127: 4,
    79: 2, 97: 2, 103: 2, 131: 2, 137: 2, 139: 2, 149: 2, 151: 2, 157: 2,
    163: 2, 167: 2, 181: 2, 191: 2, 193: 2, 199: 2, 211: 2, 223: 2, 271: 2, 331: 2,
    173: 1, 179: 1, 197: 1, 227: 1, 229: 1, 233: 1, 239: 1, 241: 1, 251: 1,
    257: 1, 263: 1, 269: 1, 277: 1, 281: 1, 283: 1, 293: 1, 307: 1, 311: 1,
    313: 1, 317: 1,
}

# k = 20 (n = 19): LonelyRunner/Sieve/ConcreteQCertsK20.lean (pure-dyadic schedule)
K20_L: Dict[int, int] = {
    23: 32,
    29: 16, 41: 16, 43: 16,
    31: 8, 37: 8, 47: 8, 53: 8, 59: 8, 61: 8, 67: 8, 71: 8,
    73: 4, 79: 4, 83: 4, 89: 4, 97: 4, 101: 4, 103: 4, 107: 4, 109: 4, 113: 4,
    131: 4, 151: 4,
    127: 2, 137: 2, 139: 2, 149: 2, 157: 2, 163: 2, 167: 2, 173: 2, 179: 2,
    181: 2, 191: 2, 193: 2, 197: 2, 199: 2, 211: 2, 223: 2, 227: 2, 229: 2,
    233: 2, 239: 2, 241: 2, 251: 2, 263: 2, 271: 2, 277: 2, 281: 2, 283: 2,
    293: 2, 311: 2, 313: 2, 331: 2,
    257: 1, 269: 1, 307: 1, 317: 1,
}


def concrete_q_for(k: int, p: int) -> Tuple[int, int, int, str]:
    """Return (q0, L, e_tight, lean_source) for prime p at dimension k."""
    if k == 16:
        if p >= 239:
            return p, 1, 0, "ConcreteQCertsK12_16"
        L = K16_L.get(p)
        if L is not None:
            return L * p, L, L.bit_length() - 1, "ConcreteQCertsK12_16"
        q0 = 881
        e = 0
        while (p << e) < q0:
            e += 1
        return q0, 1 << e, e, "CompositeTightLow"
    if k == 17:
        q0 = 256  # 16^2, ConcreteQCertsK17.hypTightH_16_ge256
        e = 0
        while (p << e) < q0:
            e += 1
        return q0, 1 << e, e, "ConcreteQCertsK17"
    if k == 18:
        if p >= 337:
            return p, 1, 0, "ConcreteQCertsK18"
        L = K18_L.get(p)
        if L is not None:
            return L * p, L, L.bit_length() - 1, "ConcreteQCertsK18"
        q0 = 1621
        e = 0
        while (p << e) < q0:
            e += 1
        return q0, 1 << e, e, "CompositeTightK18"
    if k == 19:
        q0 = 325  # 18^2 + 1, CompositeTightQ0
        e = 0
        while (p << e) < q0:
            e += 1
        return q0, 1 << e, e, "CompositeTightQ0"
    if k == 20:
        if p >= 337:
            return p, 1, 0, "ConcreteQCertsK20"
        L = K20_L.get(p)
        if L is not None:
            return L * p, L, L.bit_length() - 1, "ConcreteQCertsK20"
        q0 = 1901
        e = 0
        while (p << e) < q0:
            e += 1
        return q0, 1 << e, e, "CompositeTightK20"
    if k == 21:
        q0 = 2311  # CompositeTightQ0.hypTightH_20_of_d7_ge2311
        e = 0
        while (p << e) < q0:
            e += 1
        return q0, 1 << e, e, "CompositeTightQ0"
    raise ValueError(f"Unsupported k={k}")


# ---------------------------------------------------------------------------
# Sweep Candidate Grids (p in [29..127] across k = 16..21)
# ---------------------------------------------------------------------------

# Band-1 & tiny primes for lr_tree_pure (includes all Band-1 p in [23..2k-1] plus prompt [29..79] list)
TREE_PURE_GRID: Dict[int, List[int]] = {
    16: [23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    17: [23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    18: [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79],
    19: [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73],
    20: [29, 31, 37, 41, 43, 47, 53, 59],
    21: [29, 31, 37, 41, 43, 47, 53, 59],
}

# Low-L cherry candidates in [53..127] for lr_hybrid --gpu
HYBRID_GPU_GRID: Dict[int, List[int]] = {
    16: [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127],
    17: [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127],
    18: [79, 89, 97, 103, 109, 113, 127],
    19: [83, 97, 103, 113, 127],
    20: [79, 97, 103, 113, 127],
    21: [103, 113, 127],
}

# Deep-lift lr-solver (LR_GPU=1) probes on k = 16, 17, 18
SOLVER_GPU_GRID: Dict[int, List[Tuple[int, List[str]]]] = {
    16: [
        (79, ["2,2,2,2"]),
        (103, ["2,2,2,2"]),
        (113, ["2,2,2,2"]),
        (127, ["2,2,2,2"]),
    ],
    17: [
        (97, ["2,2,2,2"]),
        (113, ["2,2,2,2"]),
        (127, ["2,2,2,2"]),
    ],
    18: [
        (79, ["2,2,2,2", "2,3,3"]),
        (97, ["2,2,2,2", "2,3,3"]),
        (103, ["2,2,2,2", "2,3,3"]),
        (127, ["2,2,2,2", "2,3,3"]),
    ],
}

# Latest Wave 10 WSqrt + HKZ-3 + Deg2 Lean-certified B_target bounds (BOUNDS.md)
# plus Wave 11 unobstructed prime-power multipliers (from w11-high-pp-probe #327)
WAVE10_BOUNDS: Dict[int, Dict[str, Any]] = {
    16: {
        "n": 15,
        "base_lcm": 720_720,
        "safe_p_min": 191,
        "w11_pp_gates": [125, 243, 343, 512],
        "w11_pp_mult": 25 * 27 * 49 * 32,  # +13.8723 nats
        "tracks": {
            "G_deg2": {"bound": 370.8866, "module": "StagedCellsWSqrt16"},
            "P": {"bound": 376.9659, "module": "StagedCellsWSqrt16"},
        },
        "cost_exp": 8.0,
    },
    17: {
        "n": 16,
        "base_lcm": 12_252_240,
        "safe_p_min": 211,
        "w11_pp_gates": [125, 243, 289, 512],
        "w11_pp_mult": 25 * 27 * 17 * 32,  # +12.8137 nats
        "tracks": {
            "G": {"bound": 435.2187, "module": "StagedCellsWSqrt17"},
            "P": {"bound": 439.7442, "module": "StagedCellsWSqrt17"},
        },
        "cost_exp": 8.5,
    },
    18: {
        "n": 17,
        "base_lcm": 12_252_240,
        "safe_p_min": 211,
        "w11_pp_gates": [243, 289, 343, 512, 529, 625],
        "w11_pp_mult": 27 * 17 * 49 * 32 * 529 * 125,  # +24.5860 nats
        "tracks": {
            "G_deg2": {"bound": 503.5910, "module": "StagedCellsWSqrt18Deg2"},
            "P": {"bound": 516.1285, "module": "StagedCellsWSqrt18"},
        },
        "cost_exp": 9.0,
    },
    19: {
        "n": 18,
        "base_lcm": 232_792_560,
        "safe_p_min": 211,
        "w11_pp_gates": [125, 243, 361, 512],
        "w11_pp_mult": 25 * 27 * 19 * 32,  # +12.9249 nats
        "tracks": {
            "G_deg2": {"bound": 578.9772, "module": "StagedCellsWSqrt19Deg2"},
            "P": {"bound": 597.4558, "module": "StagedCellsWSqrt19"},
        },
        "cost_exp": 9.5,
    },
    20: {
        "n": 19,
        "base_lcm": 232_792_560,
        "safe_p_min": 211,
        "w11_pp_gates": [243, 343, 361, 512, 529, 625],
        "w11_pp_mult": 27 * 49 * 19 * 32 * 529 * 125,  # +24.6971 nats
        "tracks": {
            "G": {"bound": 665.1135, "module": "StagedCellsWSqrt20"},
            "P": {"bound": 683.9277, "module": "StagedCellsWSqrt20"},
        },
        "cost_exp": 10.0,
    },
    21: {
        "n": 20,
        "base_lcm": 232_792_560,
        "safe_p_min": 211,
        "w11_pp_gates": [343, 512, 529, 625, 729],
        "w11_pp_mult": 49 * 32 * 529 * 125 * 81,  # +22.8513 nats
        "tracks": {
            "G_deg2": {"bound": 758.3217, "module": "StagedCellsWSqrt21Deg2"},
            "P": {"bound": 778.7743, "module": "StagedCellsWSqrt21"},
        },
        "cost_exp": 10.5,
    },
}


# ---------------------------------------------------------------------------
# Subprocess Runners & Parsers
# ---------------------------------------------------------------------------

def parse_last_json(stdout: str) -> Optional[Dict[str, Any]]:
    for line in reversed(stdout.strip().splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                return json.loads(s)
            except json.JSONDecodeError:
                continue
    return None


def run_tree_pure_one(
    bin_path: Path,
    k: int,
    p: int,
    timeout_s: float,
    threads: int,
    max_e: Optional[int] = None,
    no_wgain: bool = False,
    shard: Optional[str] = None,
) -> Dict[str, Any]:
    n = k - 1
    q0, L, e_tight, q_src = concrete_q_for(k, p)
    timeout_ms = int(round(timeout_s * 1000.0))
    cmd = [
        str(bin_path),
        str(n),
        str(p),
        "--threads", str(threads),
        "--q0", str(q0),
        "--timeout-ms", str(timeout_ms),
    ]
    if max_e is not None:
        cmd += ["--max-e", str(max_e)]
    if no_wgain:
        cmd += ["--no-wgain"]
    if shard is not None:
        cmd += ["--shard", shard]

    t0 = time.monotonic()
    hard_timeout = timeout_s + 12.0
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=hard_timeout,
        )
        elapsed_s = time.monotonic() - t0
        data = parse_last_json(proc.stdout)
        if proc.returncode != 0 or data is None:
            return {
                "engine": "lr_tree_pure",
                "k": k, "n": n, "p": p,
                "band1": (k < p < 2 * k),
                "q0": q0, "L": L, "e_tight": e_tight, "q_source": q_src,
                "threads": threads, "no_wgain": no_wgain, "shard": shard or "0/1",
                "verdict": "ERROR",
                "wall_s": round(elapsed_s, 4),
                "returncode": proc.returncode,
                "stderr": proc.stderr.strip()[:400],
            }
        wall_s = float(data["wall_ms"]) / 1000.0
        nodes = int(data["nodes"])
        l1 = int(data["l1_covers"])
        verdict = str(data["verdict"])
        survivors = int(data.get("survivors", 0))
        closed_clean = verdict in ("EMPTY", "TIGHT") and survivors == 0
        return {
            "engine": "lr_tree_pure",
            "k": k, "n": n, "p": p,
            "band1": (k < p < 2 * k),
            "q0": int(data["q0"]), "L": L, "e_tight": e_tight, "q_source": q_src,
            "max_e": int(data["max_e"]),
            "threads": threads, "no_wgain": no_wgain, "shard": shard or "0/1",
            "verdict": verdict,
            "closed_clean": closed_clean,
            "wall_s": round(wall_s, 4),
            "nodes": nodes,
            "nodes_per_s": round(nodes / max(wall_s, 1e-6), 1),
            "l1_covers": l1,
            "l1_hash": str(data["l1_hash"]),
            "work_items": int(data["work_items"]),
            "total_work_items": int(data["total_work_items"]),
            "horn_words": int(data.get("horn_words", 0)),
            "survivors": survivors,
            "closed_tight": int(data.get("closed_tight", 0)),
            "closed_wshift": int(data.get("closed_wshift", 0)),
            "closed_div": int(data.get("closed_div", 0)),
        }
    except subprocess.TimeoutExpired:
        elapsed_s = time.monotonic() - t0
        return {
            "engine": "lr_tree_pure",
            "k": k, "n": n, "p": p,
            "band1": (k < p < 2 * k),
            "q0": q0, "L": L, "e_tight": e_tight, "q_source": q_src,
            "threads": threads, "no_wgain": no_wgain, "shard": shard or "0/1",
            "verdict": "HARD_TIMEOUT",
            "closed_clean": False,
            "wall_s": round(elapsed_s, 4),
            "nodes": 0, "nodes_per_s": 0.0,
            "l1_covers": 0, "l1_hash": "",
            "work_items": 0, "total_work_items": 0,
            "survivors": 0,
        }


def run_hybrid_one(
    bin_path: Path,
    k: int,
    p: int,
    timeout_s: float,
    threads: int,
    gpu: bool = True,
    max_e: Optional[int] = None,
    no_wgain: bool = False,
    shard: Optional[str] = None,
) -> Dict[str, Any]:
    n = k - 1
    q0, L, e_tight, q_src = concrete_q_for(k, p)
    eff_max_e = max_e if max_e is not None else max(e_tight, 4)
    timeout_ms = int(round(timeout_s * 1000.0))
    cmd = [
        str(bin_path),
        str(n),
        str(p),
        "--threads", str(threads),
        "--q0", str(q0),
        "--max-e", str(eff_max_e),
        "--timeout-ms", str(timeout_ms),
        "--gpu" if gpu else "--no-gpu",
    ]
    if no_wgain:
        cmd += ["--no-wgain"]
    if shard is not None:
        cmd += ["--shard", shard]

    t0 = time.monotonic()
    hard_timeout = timeout_s + 12.0
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=hard_timeout,
        )
        elapsed_s = time.monotonic() - t0
        data = parse_last_json(proc.stdout)
        if proc.returncode != 0 or data is None:
            return {
                "engine": "lr_hybrid_gpu" if gpu else "lr_hybrid_cpu",
                "k": k, "n": n, "p": p,
                "q0": q0, "L": L, "e_tight": e_tight, "q_source": q_src,
                "max_e": eff_max_e, "threads": threads, "gpu": gpu,
                "no_wgain": no_wgain, "shard": shard or "0/1",
                "verdict": "ERROR",
                "closed_clean": False,
                "wall_s": round(elapsed_s, 4),
                "returncode": proc.returncode,
                "stderr": proc.stderr.strip()[:400],
            }
        wall_s = float(data["wall_ms"]) / 1000.0
        l1 = int(data["l1_covers"])
        cens = int(data.get("census_covers", 0))
        tree = int(data.get("tree_covers", 0))
        cover_nodes = int(data.get("cover_nodes", 0))
        verdict = str(data["verdict"])
        survivors = int(data.get("survivors", 0))
        closed_clean = verdict in ("EMPTY", "TIGHT") and survivors == 0
        return {
            "engine": "lr_hybrid_gpu" if gpu else "lr_hybrid_cpu",
            "k": k, "n": n, "p": p,
            "q0": q0, "L": L, "e_tight": e_tight, "q_source": q_src,
            "max_e": eff_max_e, "threads": threads,
            "gpu": bool(data.get("gpu", 0)),
            "no_wgain": no_wgain, "shard": shard or "0/1",
            "verdict": verdict,
            "closed_clean": closed_clean,
            "wall_s": round(wall_s, 4),
            "gpu_s": round(float(data.get("gpu_ms", 0.0)) / 1000.0, 4),
            "phase1_s": round(float(data.get("phase1_ms", 0.0)) / 1000.0, 4),
            "phase2_s": round(float(data.get("phase2_ms", 0.0)) / 1000.0, 4),
            "cover_nodes": cover_nodes,
            "l1_covers": l1,
            "l1_per_s": round(l1 / max(wall_s, 1e-6), 1),
            "census_covers": cens,
            "census_per_s": round(cens / max(wall_s, 1e-6), 1),
            "tree_covers": tree,
            "l1_hash": str(data["l1_hash"]),
            "work_items": int(data.get("work_items", 0)),
            "total_work_items": int(data.get("total_work_items", 0)),
            "survivors": survivors,
        }
    except subprocess.TimeoutExpired:
        elapsed_s = time.monotonic() - t0
        return {
            "engine": "lr_hybrid_gpu" if gpu else "lr_hybrid_cpu",
            "k": k, "n": n, "p": p,
            "q0": q0, "L": L, "e_tight": e_tight, "q_source": q_src,
            "max_e": eff_max_e, "threads": threads, "gpu": gpu,
            "no_wgain": no_wgain, "shard": shard or "0/1",
            "verdict": "HARD_TIMEOUT",
            "closed_clean": False,
            "wall_s": round(elapsed_s, 4),
            "l1_covers": 0, "l1_per_s": 0.0,
            "census_covers": 0, "tree_covers": 0,
            "l1_hash": "", "work_items": 0, "total_work_items": 0,
            "survivors": 0,
        }


def parse_lr_solver_output(stdout: str, stderr: str) -> Dict[str, Any]:
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    l0 = lines[0] if lines else ""
    verdict = l0.split()[0] if l0 else "NONE"

    def grab_int(pat: str, text: str) -> Optional[int]:
        m = re.search(pat, text)
        return int(m.group(1)) if m else None

    l1_covers = grab_int(r"l1_covers=(\d+)", stdout) or 0
    m_lh = re.search(r"l1_hash=([0-9a-fA-F]{32})", stdout)
    l1_hash = m_lh.group(1).lower() if m_lh else ""
    lifts = grab_int(r"lifts=(\d+)", stdout) or 0
    cover_nodes = grab_int(r"cover_nodes=(\d+)", stdout) or 0
    non_tight = grab_int(r"non_tight=(\d+)", stdout)
    non_tight_lift = grab_int(r"non_tight_lift=(\d+)", stdout)
    tight_only = "tight_only=true" in stdout
    tight_lift_only = "tight_lift_only=true" in stdout
    timed_out = ("TIMEOUT" in verdict) or ("timeout" in stdout.lower())
    collected = grab_int(r"total survivors collected:\s*(\d+)", stdout)
    if collected is None:
        collected = 0 if verdict == "EMPTY" else None

    return {
        "verdict": verdict,
        "timed_out": timed_out,
        "l1_covers": l1_covers,
        "l1_hash": l1_hash,
        "lifts": lifts,
        "cover_nodes": cover_nodes,
        "collected": collected,
        "tight_only": tight_only,
        "tight_lift_only": tight_lift_only,
        "non_tight": non_tight,
        "non_tight_lift": non_tight_lift,
    }


def run_lr_solver_one(
    bin_path: Path,
    k: int,
    p: int,
    chain: str,
    timeout_s: float,
    threads: int,
    gpu: bool = True,
    ref_cpu: bool = False,
    shard: Optional[str] = None,
) -> Dict[str, Any]:
    n = k - 1
    q0, L, e_tight, q_src = concrete_q_for(k, p)
    ell = 1
    for part in chain.split(","):
        ell *= int(part)
    cmd = [
        str(bin_path),
        "solve",
        str(n),
        str(p),
        chain,
        "--threads", str(1 if ref_cpu else threads),
        "--max-survivors", "256",
    ]
    env = os.environ.copy()
    env["LR_Q0"] = str(q0)
    if ref_cpu:
        env.update({
            "LR_GPU": "0",
            "LR_WGAIN": "0",
            "LR_HW": "0",
            "LR_CLIQUE": "0",
            "LR_BRANCH": "0",
            "LR_DUALINH": "0",
            "LR_IRRED": "0",
            "LR_NOGOOD": "0",
            "LR_ORDERLY": "5",
            "LR_ORDERLY_LEAF": "1",
        })
    else:
        env.update({
            "LR_GPU": "1" if gpu else "0",
            "LR_ORDERLY": "5",
            "LR_ORDERLY_LEAF": "1",
            "LR_WGAIN": "4",
            "LR_DOM3": "1",
            "LR_SAT_JOINT": "1",
        })
    if shard is not None:
        env["LR_SHARD"] = shard
        env["LR_SPLIT_DEPTH"] = "4"

    # Soundness: enforce wall cap via subprocess.run timeout, NOT --timeout-ms,
    # so lr-solver can never emit SURVIVOR(tight_only=true) on a partial tree!
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            env=env,
        )
        wall_s = time.monotonic() - t0
        parsed = parse_lr_solver_output(proc.stdout, proc.stderr)
        verdict = parsed["verdict"]
        # Determine clean closure: EMPTY, or SURVIVOR with tight_only/tight_lift_only & Q >= q0
        closed_clean = False
        eff_verdict = verdict
        if verdict == "EMPTY":
            closed_clean = True
        elif verdict == "SURVIVOR":
            nt = parsed["non_tight"]
            ntl = parsed["non_tight_lift"]
            if (parsed["tight_only"] or (nt == 0)) and (ell * p >= q0 or k in (17, 19)):
                if parsed["collected"] is not None and parsed["collected"] < 256:
                    closed_clean = True
                    eff_verdict = "TIGHT"
            elif (parsed["tight_lift_only"] or (ntl == 0)) and (ell * p >= q0):
                if parsed["collected"] is not None and parsed["collected"] < 256:
                    closed_clean = True
                    eff_verdict = "TIGHT"
        return {
            "engine": "lr-solver-refcpu" if ref_cpu else ("lr-solver-gpu" if gpu else "lr-solver-cpu"),
            "k": k, "n": n, "p": p, "chain": chain, "ell": ell,
            "q0": q0, "L": L, "e_tight": e_tight, "q_source": q_src,
            "threads": 1 if ref_cpu else threads,
            "gpu": False if ref_cpu else gpu,
            "shard": shard or "0/1",
            "verdict": eff_verdict,
            "raw_verdict": verdict,
            "closed_clean": closed_clean,
            "wall_s": round(wall_s, 4),
            "l1_covers": parsed["l1_covers"],
            "l1_per_s": round(parsed["l1_covers"] / max(wall_s, 1e-6), 1),
            "lifts": parsed["lifts"],
            "cover_nodes": parsed["cover_nodes"],
            "l1_hash": parsed["l1_hash"],
            "collected_survivors": parsed["collected"],
            "non_tight": parsed["non_tight"],
            "non_tight_lift": parsed["non_tight_lift"],
        }
    except subprocess.TimeoutExpired:
        wall_s = time.monotonic() - t0
        return {
            "engine": "lr-solver-refcpu" if ref_cpu else ("lr-solver-gpu" if gpu else "lr-solver-cpu"),
            "k": k, "n": n, "p": p, "chain": chain, "ell": ell,
            "q0": q0, "L": L, "e_tight": e_tight, "q_source": q_src,
            "threads": 1 if ref_cpu else threads,
            "gpu": False if ref_cpu else gpu,
            "shard": shard or "0/1",
            "verdict": "TIMEOUT",
            "raw_verdict": "TIMEOUT",
            "closed_clean": False,
            "wall_s": round(wall_s, 4),
            "l1_covers": 0, "l1_per_s": 0.0,
            "lifts": 0, "cover_nodes": 0, "l1_hash": "",
        }


# ---------------------------------------------------------------------------
# Shard-Based ETA Estimation for Timed-Out Candidates
# ---------------------------------------------------------------------------

def estimate_hybrid_shard_eta(
    bin_path: Path,
    k: int,
    p: int,
    n_shards: int = 32,
    sample_indices: Sequence[int] = (0, 8, 16, 24),
    per_shard_timeout_s: float = 15.0,
    threads: int = 6,
    max_e: Optional[int] = None,
) -> Dict[str, Any]:
    """Sample stratified shards of `lr_hybrid --gpu` to estimate full-tree M5 Max GPU wall time."""
    samples: List[Dict[str, Any]] = []
    for idx in sample_indices:
        r = run_hybrid_one(
            bin_path, k, p,
            timeout_s=per_shard_timeout_s,
            threads=threads,
            gpu=True,
            max_e=max_e,
            shard=f"{idx}/{n_shards}",
        )
        samples.append(r)

    done = [s for s in samples if s["verdict"] in ("EMPTY", "TIGHT")]
    surv = [s for s in samples if s["verdict"] == "SURVIVOR"]
    if surv:
        return {
            "k": k, "p": p, "n_shards": n_shards,
            "sampled": len(samples), "completed": len(done),
            "status": "SURVIVOR_AT_MAX_E",
            "eta_m5_s": None, "eta_m5_min": None,
            "samples": samples,
        }
    if len(done) == len(samples) and len(done) > 0:
        times = [s["wall_s"] for s in done]
        mean_t = sum(times) / len(times)
        var_t = sum((t - mean_t) ** 2 for t in times) / max(len(times) - 1, 1)
        se_t = math.sqrt(var_t / len(times))
        eta_s = mean_t * n_shards
        eta_se_s = se_t * n_shards
        l1_est = (sum(s["l1_covers"] for s in done) / len(done)) * n_shards
        return {
            "k": k, "p": p, "n_shards": n_shards,
            "sampled": len(samples), "completed": len(done),
            "status": "MEASURED_ETA",
            "mean_shard_s": round(mean_t, 4),
            "eta_m5_s": round(eta_s, 2),
            "eta_m5_se_s": round(eta_se_s, 2),
            "eta_m5_min": round(eta_s / 60.0, 2),
            "est_l1_covers": int(round(l1_est)),
            "fleet_candidate_2_10m": (eta_s <= 600.0),
            "samples": samples,
        }
    # Lower bound if some shards timed out
    min_t = sum(s["wall_s"] for s in samples) / max(len(samples), 1)
    lb_s = min_t * n_shards
    return {
        "k": k, "p": p, "n_shards": n_shards,
        "sampled": len(samples), "completed": len(done),
        "status": "LOWER_BOUND_ONLY",
        "eta_m5_lb_s": round(lb_s, 1),
        "eta_m5_lb_min": round(lb_s / 60.0, 2),
        "fleet_candidate_2_10m": False,
        "samples": samples,
    }


def estimate_tree_pure_shard_eta(
    bin_path: Path,
    k: int,
    p: int,
    n_shards: int = 32,
    sample_indices: Sequence[int] = (0, 8, 16, 24),
    per_shard_timeout_s: float = 15.0,
    threads: int = 8,
) -> Dict[str, Any]:
    """Sample stratified shards of `lr_tree_pure` to estimate full-tree wall time."""
    samples: List[Dict[str, Any]] = []
    for idx in sample_indices:
        r = run_tree_pure_one(
            bin_path, k, p,
            timeout_s=per_shard_timeout_s,
            threads=threads,
            shard=f"{idx}/{n_shards}",
        )
        samples.append(r)

    done = [s for s in samples if s["verdict"] in ("EMPTY", "TIGHT")]
    surv = [s for s in samples if s["verdict"] == "SURVIVOR"]
    if surv:
        return {
            "k": k, "p": p, "n_shards": n_shards,
            "sampled": len(samples), "completed": len(done),
            "status": "SURVIVOR_AT_MAX_E",
            "eta_m5_s": None, "eta_m5_min": None,
            "samples": samples,
        }
    if len(done) == len(samples) and len(done) > 0:
        times = [s["wall_s"] for s in done]
        mean_t = sum(times) / len(times)
        var_t = sum((t - mean_t) ** 2 for t in times) / max(len(times) - 1, 1)
        se_t = math.sqrt(var_t / len(times))
        eta_s = mean_t * n_shards
        eta_se_s = se_t * n_shards
        return {
            "k": k, "p": p, "n_shards": n_shards,
            "sampled": len(samples), "completed": len(done),
            "status": "MEASURED_ETA",
            "mean_shard_s": round(mean_t, 4),
            "eta_m5_s": round(eta_s, 2),
            "eta_m5_se_s": round(eta_se_s, 2),
            "eta_m5_min": round(eta_s / 60.0, 2),
            "fleet_candidate_2_10m": (eta_s <= 600.0),
            "samples": samples,
        }
    min_t = sum(s["wall_s"] for s in samples) / max(len(samples), 1)
    lb_s = min_t * n_shards
    return {
        "k": k, "p": p, "n_shards": n_shards,
        "sampled": len(samples), "completed": len(done),
        "status": "LOWER_BOUND_ONLY",
        "eta_m5_lb_s": round(lb_s, 1),
        "eta_m5_lb_min": round(lb_s / 60.0, 2),
        "fleet_candidate_2_10m": False,
        "samples": samples,
    }


# ---------------------------------------------------------------------------
# Budget Impact via `lr-wbounds pick-primes`
# ---------------------------------------------------------------------------

def run_pick_primes(
    wbounds_bin: Path,
    k: int,
    bound: float,
    d_base: int,
    p_min: int,
    extras: Sequence[int],
    pp_mult: int = 1,
) -> Dict[str, Any]:
    cmd = [
        str(wbounds_bin),
        "pick-primes",
        "--k", str(k),
        "--bound", f"{bound:.6f}",
        "--d", str(d_base),
        "--p-min", str(p_min),
    ]
    if pp_mult > 1:
        cmd += ["--pp-mult", str(pp_mult)]
    if extras:
        cmd += ["--extras", ",".join(str(p) for p in sorted(set(extras)))]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=30.0)
    if proc.returncode != 0:
        return {"ok": False, "error": proc.stderr.strip() or proc.stdout.strip()}
    out = proc.stdout

    def grab_list(label: str) -> List[int]:
        m = re.search(rf"{label}[^\[]*\[([0-9,\s]+)\]", out)
        if not m:
            return []
        return [int(x.strip()) for x in m.group(1).split(",") if x.strip()]

    knap_primes = grab_list(r"Knapsack[^\n]*primes")
    if not knap_primes:
        ms = re.findall(r"Primes:\s*\[([0-9,\s]+)\]", out)
        if ms:
            knap_primes = [int(x.strip()) for x in ms[-1].split(",") if x.strip()]
    m_cost = re.search(r"Knapsack DP:[^\n]*cost=([0-9.]+)\s+model", out)
    model_cost = float(m_cost.group(1)) if m_cost else None
    cert_pass = "verify_log_bound_cert_sub: PASS" in out
    ln_d = math.log(d_base * pp_mult) + sum(math.log(p) for p in knap_primes)
    return {
        "ok": True,
        "cert_pass": cert_pass,
        "count": len(knap_primes),
        "primes": knap_primes,
        "p_max": max(knap_primes) if knap_primes else 0,
        "ln_d": round(ln_d, 4),
        "margin": round(ln_d - bound, 4),
        "model_cost": model_cost,
        "raw_tail": "\n".join(out.strip().splitlines()[-8:]),
    }


def compute_budget_impacts(
    wbounds_bin: Optional[Path],
    closed_by_k: Dict[int, List[int]],
    fleet_by_k: Dict[int, List[int]],
) -> Dict[str, Any]:
    impacts: Dict[str, Any] = {}
    for k in sorted(WAVE10_BOUNDS.keys()):
        cfg = WAVE10_BOUNDS[k]
        closed = sorted(set(closed_by_k.get(k, [])))
        fleet = sorted(set(fleet_by_k.get(k, [])))
        combined = sorted(set(closed) | set(fleet))
        closed_nats = round(sum(math.log(p) for p in closed), 4)
        fleet_nats = round(sum(math.log(p) for p in fleet), 4)
        combined_nats = round(sum(math.log(p) for p in combined), 4)
        pp_mult = int(cfg.get("w11_pp_mult", 1))

        k_rec: Dict[str, Any] = {
            "k": k,
            "n": cfg["n"],
            "base_lcm": cfg["base_lcm"],
            "safe_p_min": cfg["safe_p_min"],
            "w11_pp_gates": cfg.get("w11_pp_gates", []),
            "w11_pp_mult": pp_mult,
            "w11_pp_extra_nats": round(math.log(pp_mult), 4) if pp_mult > 1 else 0.0,
            "closed_cherries": closed,
            "closed_extra_nats": closed_nats,
            "fleet_candidates": fleet,
            "fleet_extra_nats": fleet_nats,
            "combined_cherries": combined,
            "combined_extra_nats": combined_nats,
            "tracks": {},
        }
        if wbounds_bin is not None and wbounds_bin.exists():
            exp = cfg["cost_exp"]
            for tname, tinfo in cfg["tracks"].items():
                b = tinfo["bound"]
                base = run_pick_primes(wbounds_bin, k, b, cfg["base_lcm"], cfg["safe_p_min"], [])
                with_closed = run_pick_primes(wbounds_bin, k, b, cfg["base_lcm"], cfg["safe_p_min"], closed)
                pp_base = run_pick_primes(wbounds_bin, k, b, cfg["base_lcm"], cfg["safe_p_min"], [], pp_mult=pp_mult)
                pp_closed = run_pick_primes(wbounds_bin, k, b, cfg["base_lcm"], cfg["safe_p_min"], closed, pp_mult=pp_mult)

                def diff_stats(ref: Dict[str, Any], cur: Dict[str, Any]) -> Dict[str, Any]:
                    if not (ref.get("ok") and cur.get("ok")):
                        return {"ok": False}
                    ref_s = set(ref["primes"])
                    cur_s = set(cur["primes"])
                    dropped = sorted(ref_s - cur_s)
                    added = sorted(cur_s - ref_s)
                    if ref.get("model_cost") and cur.get("model_cost"):
                        speedup = ref["model_cost"] / max(cur["model_cost"], 1.0)
                    else:
                        ref_cost = sum(p ** exp for p in ref["primes"] if p >= cfg["safe_p_min"])
                        cur_cost = sum(p ** exp for p in cur["primes"] if p >= cfg["safe_p_min"])
                        speedup = ref_cost / max(cur_cost, 1.0)
                    return {
                        "ok": True,
                        "cert_pass": cur["cert_pass"],
                        "count": cur["count"],
                        "p_max": cur["p_max"],
                        "ln_d": cur["ln_d"],
                        "margin": cur["margin"],
                        "model_cost": cur.get("model_cost"),
                        "dropped_top_primes": [p for p in dropped if p >= cfg["safe_p_min"]],
                        "added_primes": added,
                        "cost_speedup_model": round(speedup, 4),
                        "cost_reduction_pct": round((1.0 - 1.0 / speedup) * 100.0, 2),
                    }

                k_rec["tracks"][tname] = {
                    "bound": b,
                    "module": tinfo["module"],
                    "baseline": {
                        "count": base.get("count"),
                        "p_max": base.get("p_max"),
                        "ln_d": base.get("ln_d"),
                        "margin": base.get("margin"),
                        "model_cost": base.get("model_cost"),
                        "cert_pass": base.get("cert_pass"),
                    },
                    "with_closed_cherries": diff_stats(base, with_closed),
                    "w11_pp_baseline": {
                        "count": pp_base.get("count"),
                        "p_max": pp_base.get("p_max"),
                        "ln_d": pp_base.get("ln_d"),
                        "margin": pp_base.get("margin"),
                        "model_cost": pp_base.get("model_cost"),
                        "cert_pass": pp_base.get("cert_pass"),
                    },
                    "w11_pp_plus_closed_cherries": diff_stats(pp_base, pp_closed),
                }
        impacts[str(k)] = k_rec
    return impacts


# ---------------------------------------------------------------------------
# Main Orchestration
# ---------------------------------------------------------------------------

def save_state(path: Path, state: Dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2) + "\n")
    tmp.replace(path)


def main() -> int:
    ap = argparse.ArgumentParser(description="Wave 11 small-prime cherry-picking sweep (k=16..21)")
    ap.add_argument("--solver-dir", type=Path, default=DEFAULT_SOLVER_DIR)
    ap.add_argument("--wbounds-bin", type=Path, default=None)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT_JSON)
    ap.add_argument("--phase", default="all", help="Comma-separated: tree,hybrid,solver,eta,parity,budget or all")
    ap.add_argument("--k", default="16,17,18,19,20,21", help="Comma-separated k values")
    ap.add_argument("--tree-timeout", type=float, default=45.0)
    ap.add_argument("--tree-threads", type=int, default=6)
    ap.add_argument("--tree-workers", type=int, default=2, help="Parallel lr_tree_pure processes")
    ap.add_argument("--hybrid-timeout", type=float, default=35.0)
    ap.add_argument("--hybrid-threads", type=int, default=6)
    ap.add_argument("--solver-timeout", type=float, default=45.0)
    ap.add_argument("--solver-threads", type=int, default=8)
    ap.add_argument("--parity-max-s", type=float, default=15.0)
    ap.add_argument("--resume", action="store_true", help="Load existing JSON and skip completed entries")
    args = ap.parse_args()

    phases = set(args.phase.split(","))
    if "all" in phases:
        phases = {"tree", "hybrid", "solver", "eta", "parity", "budget"}
    ks = [int(x) for x in args.k.split(",") if x.strip()]

    lr_tree_pure = args.solver_dir / "lr_tree_pure"
    lr_hybrid = args.solver_dir / "lr_hybrid"
    lr_solver = args.solver_dir / "lr-solver"

    wbounds_bin = args.wbounds_bin
    if wbounds_bin is None:
        cand = REPO_ROOT / "tools" / "wbounds" / "target" / "release" / "lr-wbounds"
        if cand.exists():
            wbounds_bin = cand

    if args.resume and args.out.exists():
        state = json.loads(args.out.read_text())
    else:
        state = {
            "meta": {
                "generated_utc": datetime.now(timezone.utc).isoformat(),
                "tree_timeout_s": args.tree_timeout,
                "hybrid_timeout_s": args.hybrid_timeout,
                "solver_timeout_s": args.solver_timeout,
                "ks": ks,
            },
            "tree_pure": {},
            "hybrid_gpu": {},
            "lr_solver_gpu": {},
            "shard_etas": {},
            "parity_checks": [],
            "confirmed_closed": {},
            "fleet_candidates_2_10m": {},
            "budget_impact": {},
        }
    state["meta"]["updated_utc"] = datetime.now(timezone.utc).isoformat()

    # -----------------------------------------------------------------------
    # Phase 1: Band-1 & tiny primes via lr_tree_pure (45-60s timeout)
    # -----------------------------------------------------------------------
    if "tree" in phases:
        print(f"=== PHASE 1: lr_tree_pure (timeout={args.tree_timeout}s, threads={args.tree_threads}, workers={args.tree_workers}) ===", flush=True)
        for k in ks:
            k_key = str(k)
            state["tree_pure"].setdefault(k_key, {})
            todo = [p for p in TREE_PURE_GRID.get(k, []) if str(p) not in state["tree_pure"][k_key]]
            if not todo:
                continue
            with ThreadPoolExecutor(max_workers=args.tree_workers) as pool:
                futs = {
                    pool.submit(
                        run_tree_pure_one,
                        lr_tree_pure, k, p,
                        args.tree_timeout, args.tree_threads,
                    ): p
                    for p in todo
                }
                for fut in as_completed(futs):
                    p = futs[fut]
                    r = fut.result()
                    # If SURVIVOR at default max_e, retry once with max_e+1 (capped at 9)
                    if r.get("verdict") == "SURVIVOR" and r.get("max_e", 8) < 9:
                        r2 = run_tree_pure_one(
                            lr_tree_pure, k, p,
                            args.tree_timeout, args.tree_threads,
                            max_e=r["max_e"] + 1,
                        )
                        r["retry_higher_max_e"] = r2
                        if r2.get("closed_clean"):
                            r = r2
                    state["tree_pure"][k_key][str(p)] = r
                    print(
                        f"  [tree] k={k} p={p:3d} b1={int(r['band1'])} Q={r['q0']:4d}(L={r['L']:2d}) "
                        f"{r['verdict']:12s} {r['wall_s']:6.2f}s nodes={r.get('nodes',0):11d} "
                        f"({r.get('nodes_per_s',0):9.0f}/s) l1={r.get('l1_covers',0):7d} "
                        f"surv={r.get('survivors',0)} hash={r.get('l1_hash','')[:12]}",
                        flush=True,
                    )
                    save_state(args.out, state)

    # -----------------------------------------------------------------------
    # Phase 1b: Full-core (16T, 60s) Band-1 sweep / retry on missing or timed-out Band-1 primes
    # -----------------------------------------------------------------------
    if "tree_band1_retry" in phases:
        print(f"=== PHASE 1b: lr_tree_pure Band-1 16T retry (timeout={args.tree_timeout}s, threads={args.tree_threads}) ===", flush=True)
        for k in ks:
            k_key = str(k)
            state["tree_pure"].setdefault(k_key, {})
            for p in TREE_PURE_GRID.get(k, []):
                if not (k < p < 2 * k):
                    continue
                prev = state["tree_pure"][k_key].get(str(p))
                if prev and prev.get("closed_clean"):
                    continue
                # Skip huge >1M-orbit Band-1 primes on retry if already timed out
                if prev and prev.get("l1_covers", 0) > 1_000_000:
                    continue
                r = run_tree_pure_one(
                    lr_tree_pure, k, p,
                    args.tree_timeout, args.tree_threads,
                )
                state["tree_pure"][k_key][str(p)] = r
                print(
                    f"  [tree-16T] k={k} p={p:3d} b1=1 Q={r['q0']:4d}(L={r['L']:2d}) "
                    f"{r['verdict']:12s} {r['wall_s']:6.2f}s nodes={r.get('nodes',0):11d} "
                    f"({r.get('nodes_per_s',0):9.0f}/s) l1={r.get('l1_covers',0):7d} "
                    f"surv={r.get('survivors',0)} hash={r.get('l1_hash','')[:12]}",
                    flush=True,
                )
                save_state(args.out, state)

    # -----------------------------------------------------------------------
    # Phase 2: Low-L cherry primes via lr_hybrid --gpu (Metal GPU, 30-45s)
    # -----------------------------------------------------------------------
    if "hybrid" in phases:
        print(f"=== PHASE 2: lr_hybrid --gpu (timeout={args.hybrid_timeout}s, threads={args.hybrid_threads}) ===", flush=True)
        for k in ks:
            k_key = str(k)
            state["hybrid_gpu"].setdefault(k_key, {})
            for p in HYBRID_GPU_GRID.get(k, []):
                if str(p) in state["hybrid_gpu"][k_key]:
                    continue
                # Skip if already closed cleanly by lr_tree_pure
                tp = state["tree_pure"].get(k_key, {}).get(str(p))
                if tp and tp.get("closed_clean"):
                    print(f"  [hybrid] k={k} p={p:3d} skipped (already closed by lr_tree_pure in {tp['wall_s']}s)", flush=True)
                    continue
                q0, L, e_tight, _ = concrete_q_for(k, p)
                max_e = max(e_tight, 4)
                r = run_hybrid_one(
                    lr_hybrid, k, p,
                    args.hybrid_timeout, args.hybrid_threads,
                    gpu=True, max_e=max_e,
                )
                # If SURVIVOR at max_e=4, retry once at max_e=5
                if r.get("verdict") == "SURVIVOR" and max_e < 5:
                    r2 = run_hybrid_one(
                        lr_hybrid, k, p,
                        args.hybrid_timeout, args.hybrid_threads,
                        gpu=True, max_e=5,
                    )
                    r["retry_max_e5"] = r2
                    if r2.get("closed_clean"):
                        r = r2
                state["hybrid_gpu"][k_key][str(p)] = r
                print(
                    f"  [hybrid] k={k} p={p:3d} Q={q0:4d}(L={L:2d},e={e_tight}) max_e={r.get('max_e',max_e)} "
                    f"{r['verdict']:12s} {r['wall_s']:6.2f}s l1={r.get('l1_covers',0):10d} "
                    f"({r.get('l1_per_s',0)/1e3:7.1f}k/s) cens={r.get('census_covers',0):10d} "
                    f"tree={r.get('tree_covers',0):8d} surv={r.get('survivors',0)}",
                    flush=True,
                )
                save_state(args.out, state)

    # -----------------------------------------------------------------------
    # Phase 3: lr-solver (LR_GPU=1) deep-lift probes on k = 16, 17, 18
    # -----------------------------------------------------------------------
    if "solver" in phases:
        print(f"=== PHASE 3: lr-solver LR_GPU=1 (timeout={args.solver_timeout}s) ===", flush=True)
        for k in ks:
            if k not in SOLVER_GPU_GRID:
                continue
            k_key = str(k)
            state["lr_solver_gpu"].setdefault(k_key, {})
            for p, chains in SOLVER_GPU_GRID[k]:
                # Skip if already closed cleanly by lr_tree_pure or lr_hybrid
                tp = state["tree_pure"].get(k_key, {}).get(str(p))
                hy = state["hybrid_gpu"].get(k_key, {}).get(str(p))
                if (tp and tp.get("closed_clean")) or (hy and hy.get("closed_clean")):
                    continue
                if str(p) in state["lr_solver_gpu"][k_key]:
                    continue
                attempts: List[Dict[str, Any]] = []
                for ch in chains:
                    r = run_lr_solver_one(
                        lr_solver, k, p, ch,
                        args.solver_timeout, args.solver_threads,
                        gpu=True,
                    )
                    attempts.append(r)
                    print(
                        f"  [solver] k={k} p={p:3d} chain={ch:9s} "
                        f"{r['verdict']:10s} {r['wall_s']:6.2f}s l1={r.get('l1_covers',0):9d} "
                        f"lifts={r.get('lifts',0):9d} nt={r.get('non_tight')} ntl={r.get('non_tight_lift')}",
                        flush=True,
                    )
                    if r.get("closed_clean"):
                        break
                state["lr_solver_gpu"][k_key][str(p)] = attempts
                save_state(args.out, state)

    # -----------------------------------------------------------------------
    # Phase 4: Stratified Shard-Based ETA Probes on Promising Timeouts
    # -----------------------------------------------------------------------
    if "eta" in phases:
        print("=== PHASE 4: Stratified Shard-Based ETA Probes ===", flush=True)
        for k in ks:
            k_key = str(k)
            state["shard_etas"].setdefault(k_key, {})
            # Probe timed-out lr_hybrid candidates with high throughput & 0 survivors (key primes p in {103, 113, 127})
            for p_str, r in sorted(state["hybrid_gpu"].get(k_key, {}).items(), key=lambda kv: int(kv[0])):
                p = int(p_str)
                if r.get("closed_clean") or r.get("verdict") != "TIMEOUT":
                    continue
                if r.get("survivors", 0) > 0:
                    continue
                if p not in (103, 113, 127) or r.get("l1_covers", 0) < 500_000:
                    continue
                eta_key = f"hybrid_{p}"
                if eta_key in state["shard_etas"][k_key]:
                    continue
                n_sh = 128
                eta = estimate_hybrid_shard_eta(
                    lr_hybrid, k, p,
                    n_shards=n_sh, sample_indices=(0, 32, 64, 96),
                    per_shard_timeout_s=8.0, threads=args.hybrid_threads,
                    max_e=r.get("max_e"),
                )
                state["shard_etas"][k_key][eta_key] = eta
                print(
                    f"  [eta-hybrid] k={k} p={p:3d} (N={n_sh}) status={eta['status']} "
                    f"eta_m5_min={eta.get('eta_m5_min')} lb_min={eta.get('eta_m5_lb_min')} "
                    f"fleet_2_10m={eta.get('fleet_candidate_2_10m')}",
                    flush=True,
                )
                save_state(args.out, state)

            # Probe ALL timed-out Band-1 lr_tree_pure primes (adaptive shard count for crisp ETAs)
            for p_str, r in sorted(state["tree_pure"].get(k_key, {}).items(), key=lambda kv: int(kv[0])):
                p = int(p_str)
                if r.get("closed_clean") or not r.get("band1"):
                    continue
                if r.get("verdict") not in ("TIMEOUT", "HARD_TIMEOUT"):
                    continue
                eta_key = f"tree_{p}"
                if eta_key in state["shard_etas"][k_key]:
                    continue
                l1 = r.get("l1_covers", 0)
                n_sh = 1024 if l1 > 1_000_000 else 128
                s_idx = (0, n_sh // 4, n_sh // 2, (3 * n_sh) // 4)
                eta = estimate_tree_pure_shard_eta(
                    lr_tree_pure, k, p,
                    n_shards=n_sh, sample_indices=s_idx,
                    per_shard_timeout_s=10.0, threads=16,
                )
                state["shard_etas"][k_key][eta_key] = eta
                print(
                    f"  [eta-tree] k={k} p={p:3d} (N={n_sh}) status={eta['status']} "
                    f"eta_m5_min={eta.get('eta_m5_min')} lb_min={eta.get('eta_m5_lb_min')} "
                    f"fleet_2_10m={eta.get('fleet_candidate_2_10m')}",
                    flush=True,
                )
                save_state(args.out, state)

    # -----------------------------------------------------------------------
    # Collect confirmed closed & fleet candidates across all engines
    # -----------------------------------------------------------------------
    confirmed_closed: Dict[str, List[Dict[str, Any]]] = {}
    fleet_candidates: Dict[str, List[Dict[str, Any]]] = {}
    closed_by_k: Dict[int, List[int]] = {}
    fleet_by_k: Dict[int, List[int]] = {}

    for k in ks:
        k_key = str(k)
        closed_map: Dict[int, Dict[str, Any]] = {}
        for p_str, r in state["tree_pure"].get(k_key, {}).items():
            if r.get("closed_clean"):
                closed_map[int(p_str)] = r
        for p_str, r in state["hybrid_gpu"].get(k_key, {}).items():
            p = int(p_str)
            if r.get("closed_clean") and (p not in closed_map or r["wall_s"] < closed_map[p]["wall_s"]):
                closed_map[p] = r
        for p_str, attempts in state["lr_solver_gpu"].get(k_key, {}).items():
            p = int(p_str)
            for r in attempts:
                if r.get("closed_clean") and (p not in closed_map or r["wall_s"] < closed_map[p]["wall_s"]):
                    closed_map[p] = r

        confirmed_closed[k_key] = [closed_map[p] for p in sorted(closed_map)]
        closed_by_k[k] = sorted(closed_map)

        f_list: List[Dict[str, Any]] = []
        for eta_key, eta in state["shard_etas"].get(k_key, {}).items():
            p = int(eta["p"])
            if p not in closed_map and eta.get("fleet_candidate_2_10m"):
                f_list.append({
                    "p": p,
                    "engine": eta_key.split("_")[0],
                    "eta_m5_s": eta.get("eta_m5_s"),
                    "eta_m5_min": eta.get("eta_m5_min"),
                    "eta_m5_se_s": eta.get("eta_m5_se_s"),
                    "est_l1_covers": eta.get("est_l1_covers"),
                })
        f_list.sort(key=lambda x: x["p"])
        fleet_candidates[k_key] = f_list
        fleet_by_k[k] = [x["p"] for x in f_list]

    state["confirmed_closed"] = confirmed_closed
    state["fleet_candidates_2_10m"] = fleet_candidates

    # -----------------------------------------------------------------------
    # Phase 5: Scalar `--threads 1 --no-wgain` bit-exact parity (< 15s)
    # -----------------------------------------------------------------------
    if "parity" in phases:
        print(f"=== PHASE 5: Scalar --threads 1 --no-wgain bit-exact parity (< {args.parity_max_s}s) ===", flush=True)
        existing_keys = {(c["k"], c["p"], c["engine"]) for c in state["parity_checks"]}
        for k in ks:
            for r in confirmed_closed.get(str(k), []):
                p = int(r["p"])
                eng = r["engine"]
                if r["wall_s"] >= args.parity_max_s:
                    continue
                if (k, p, eng) in existing_keys:
                    continue
                if eng == "lr_tree_pure":
                    ref = run_tree_pure_one(
                        lr_tree_pure, k, p,
                        timeout_s=max(args.parity_max_s * 12.0, 180.0),
                        threads=1,
                        max_e=r.get("max_e"),
                        no_wgain=True,
                    )
                elif eng.startswith("lr_hybrid"):
                    ref = run_hybrid_one(
                        lr_hybrid, k, p,
                        timeout_s=max(args.parity_max_s * 12.0, 120.0),
                        threads=1,
                        gpu=False,
                        max_e=r.get("max_e"),
                        no_wgain=True,
                    )
                else:
                    ref = run_lr_solver_one(
                        lr_solver, k, p, r["chain"],
                        timeout_s=max(args.parity_max_s * 12.0, 120.0),
                        threads=1,
                        gpu=False,
                        ref_cpu=True,
                    )
                match = (
                    ref.get("verdict") == r.get("verdict")
                    and ref.get("l1_covers") == r.get("l1_covers")
                    and ref.get("l1_hash") == r.get("l1_hash")
                    and bool(r.get("l1_hash"))
                )
                chk = {
                    "k": k, "p": p, "engine": eng,
                    "fast_wall_s": r["wall_s"],
                    "ref_wall_s": ref["wall_s"],
                    "verdict": r["verdict"],
                    "ref_verdict": ref.get("verdict"),
                    "l1_covers": r.get("l1_covers"),
                    "ref_l1_covers": ref.get("l1_covers"),
                    "l1_hash": r.get("l1_hash"),
                    "ref_l1_hash": ref.get("l1_hash"),
                    "bit_exact_match": match,
                }
                state["parity_checks"].append(chk)
                print(
                    f"  [parity] k={k} p={p:3d} {eng:14s} fast={r['wall_s']:5.2f}s ref1T={ref['wall_s']:5.2f}s "
                    f"match={match} hash={r.get('l1_hash','')}",
                    flush=True,
                )
                save_state(args.out, state)

    # -----------------------------------------------------------------------
    # Phase 6: Cumulative extra nats & dropped top primes
    # -----------------------------------------------------------------------
    if "budget" in phases:
        print("=== PHASE 6: Cumulative Extra Nats & Dropped Top Primes ===", flush=True)
        state["budget_impact"] = compute_budget_impacts(wbounds_bin, closed_by_k, fleet_by_k)
        for k in ks:
            bi = state["budget_impact"][str(k)]
            print(
                f"  [budget] k={k}: closed={bi['closed_cherries']} (+{bi['closed_extra_nats']:.4f} nats) | "
                f"fleet_2_10m={bi['fleet_candidates']} (+{bi['fleet_extra_nats']:.4f} nats)",
                flush=True,
            )

    save_state(args.out, state)
    print(f"Saved results to {args.out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
