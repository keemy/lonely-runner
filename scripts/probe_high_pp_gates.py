#!/usr/bin/env python3
"""Systematic High Prime-Power Gate Feasibility, Cost Sweep & Budget Recomputer (Wave 11).

Covers:
  - Phase 1 (`--mode phase1`): Systematic odd prime-power gate sweep with `lr-solver --inb-prod`
    (`LR_ORDERLY=5 LR_ORDERLY_LEAF=1`, testing `q | ell` chains to kill absorbed `v_q = e - 1`
    survivors) across:
      * 3^4 = 81  (k = 12..21)
      * 3^5 = 243 (k = 12..21, full closures where fast + HT/sharded probes on k = 16..21)
      * 3^6 = 729 (k = 18..21)
      * 5^4 = 625 (k = 18..21)
      * 23^2 = 529 (k = 18..21, unobstructed for k <= 24)
      * 29^2 = 841 (k = 20..21, unobstructed for k <= 30)
    Measures full closures / stratified shards / Horvitz-Thompson `LR_SAMPLE` tree sizes,
    verifies zero absorbed survivors, computes Metal & projected 3-GPU cluster wall times,
    and compares `nats / GPU-hour` against `p_max` for each `k`.

  - Phase 2 (`--mode budgets`): Combines verified odd-pp gates with `2^6..2^9` even prime-power
    gates, runs `lr-wbounds pick-primes` (`verify_log_bound_cert_sub: PASS`) against Wave 9/10
    `WSqrt + HKZ-3 + Deg2` bounds across `k = 12..21`, and computes exact extra nats shaved,
    dropped top primes, and updated 3-GPU cluster ETAs (`cafe-1` + `cafe-2` + `office-1`
    @ 85%, 95%, and 100%).

  - Phase 3 (`--mode update-k18`): Updates `ideas/lists/k18_floor_validated.json` with newly
    verified unobstructed Wave 11 prime-power bundles (`3^5 = 243`, `2^8 = 256`, etc.),
    preserving all empirical validation records and verifying `lr-wbounds pick-primes` PASS.
"""
from __future__ import annotations

import argparse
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

REPO_ROOT = Path(__file__).resolve().parent.parent


def find_binary(rel_path: str, env_var: str) -> Path:
    """Locate a release binary in env override, worktree, or primary workspace."""
    if env_var in os.environ and os.environ[env_var]:
        p = Path(os.environ[env_var])
        if p.exists():
            return p
    local = REPO_ROOT / rel_path
    if local.exists():
        return local
    # Fallback to main repo when running inside a git worktree
    git_file = REPO_ROOT / ".git"
    if git_file.is_file():
        txt = git_file.read_text().strip()
        if txt.startswith("gitdir:"):
            gd = Path(txt.split(":", 1)[1].strip())
            # <main>/.git/worktrees/<name> -> <main>
            if gd.parent.name == "worktrees" and gd.parent.parent.name == ".git":
                main_root = gd.parent.parent.parent
                cand = main_root / rel_path
                if cand.exists():
                    return cand
    return local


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


def primes_in(lo: int, hi: int) -> List[int]:
    return [n for n in range(max(2, lo), hi + 1) if is_prime(n)]


def base_lcm(n: int) -> int:
    """Exact `baseLcm n = lcm {2, ..., n + 1}` matching `LonelyRunner/Sieve/BaseDiv.lean`."""
    acc = 1
    for j in range(2, n + 2):
        acc = math.lcm(acc, j)
    return acc


def vp_int(m: int, q: int) -> int:
    v = 0
    while m > 0 and m % q == 0:
        m //= q
        v += 1
    return v


def vp_factorial(m: int, q: int) -> int:
    v = 0
    d = q
    while d <= m:
        v += m // d
        d *= q
    return v


def pp_extra_mult(k: int, q: int, e: int) -> Tuple[int, float]:
    """Extra multiplier and nats added to `baseLcm(k - 1)` by proving `q^e | speedProd v`."""
    d0 = base_lcm(k - 1)
    qe = q ** e
    mult = math.lcm(d0, qe) // d0
    return mult, math.log(mult)


def theoretical_obstruction(k: int, q: int, e: int) -> Dict[str, Any]:
    """Check known exact theoretical obstructions for `(k, q^e)` under `--inb-prod`."""
    n = k - 1
    v_fact = vp_factorial(n, q)
    prime_k_tight = is_prime(k) and (v_fact < e)
    q2_coprime_obstr = (e == 2) and (q + 2 <= k <= 2 * q - 1)
    reasons: List[str] = []
    if prime_k_tight:
        reasons.append(f"prime_k_tight_orbit (k={k} prime, v_{q}({n}!)={v_fact} < {e}; requires {k}|ell or composite TIGHT)")
    if q2_coprime_obstr:
        reasons.append(f"universal_q2_coprime_ell (q+2={q+2} <= k={k} <= 2q-1={2*q-1})")
    return {
        "k": k,
        "n": n,
        "q": q,
        "e": e,
        "qe": q ** e,
        "v_q_n_fact": v_fact,
        "prime_k_tight_obstructed": prime_k_tight,
        "q2_coprime_obstructed": q2_coprime_obstr,
        "obstructed": prime_k_tight or q2_coprime_obstr,
        "reasons": reasons,
    }


def solver_base_env(
    orderly: int = 5,
    gpu: int = 1,
    inb_prod: bool = True,
    extra: Optional[Dict[str, str]] = None,
) -> Dict[str, str]:
    env = os.environ.copy()
    env.update(
        {
            "LR_ORDERLY": str(orderly),
            "LR_ORDERLY_LEAF": "1",
            "LR_INB_PROD": "1" if inb_prod else "0",
            "LR_GPU": str(gpu),
            "LR_WSHIFT": "1",
            "LR_BRANCH": "4",
            "LR_WGAIN": "4",
            "LR_HW": "2",
            "LR_CLIQUE": "2",
            "LR_DOM3": "1",
        }
    )
    if extra:
        env.update(extra)
    return env


def parse_solver_output(stdout: str, stderr: str) -> Dict[str, Any]:
    """Parse `lr-solver solve` output into structured metrics."""
    text = stdout + "\n" + stderr
    res: Dict[str, Any] = {
        "verdict": "UNKNOWN",
        "time_ms": None,
        "cover_nodes": 0,
        "gpu_nodes": 0,
        "total_nodes": 0,
        "l1_covers": 0,
        "l1_hash": None,
        "lifts": 0,
        "lift_prunes": 0,
        "lifts_per_cover": 0.0,
        "gpu_nodes_per_s": 0.0,
        "total_nodes_per_s": 0.0,
        "shard_items": None,
        "shard_total_items": None,
        "sample_weight": None,
        "sample_o3cut": None,
        "tight_only": False,
        "survivor_line": None,
    }
    for line in text.splitlines():
        s = line.strip()
        m_sh = re.match(r"SHARD\s+\d+/\d+:\s+(\d+)\s+of\s+(\d+)\s+work items", s)
        if m_sh:
            res["shard_items"] = int(m_sh.group(1))
            res["shard_total_items"] = int(m_sh.group(2))
        m_smp = re.match(r"SAMPLE\s+seed=\d+\s+weight=([0-9.eE+-]+)\s+depth=\d+\s+rem=\d+\s+o3cut=(\d+)", s)
        if m_smp:
            res["sample_weight"] = float(m_smp.group(1))
            res["sample_o3cut"] = int(m_smp.group(2))
        m_v = re.match(r"^(EMPTY|SURVIVOR|TIMEOUT|TIGHT)\s+(.*)", s)
        if m_v:
            res["verdict"] = m_v.group(1)
            kv = m_v.group(2)
            for key, field, typ in [
                ("time", "time_ms", float),
                ("cover_nodes", "cover_nodes", int),
                ("l1_covers", "l1_covers", int),
                ("lifts", "lifts", int),
                ("lift_prunes", "lift_prunes", int),
            ]:
                mm = re.search(rf"\b{key}=([0-9.]+)", kv)
                if mm:
                    res[field] = typ(mm.group(1))
            mh = re.search(r"\bl1_hash=([0-9a-f]+)", kv)
            if mh:
                res["l1_hash"] = mh.group(1)
            if "tight_only=true" in kv:
                res["tight_only"] = True
        if s.startswith("GPUSTATS "):
            mn = re.search(r"\bnodes=(\d+)", s)
            if mn:
                res["gpu_nodes"] = int(mn.group(1))
        if s.startswith("SURV") or "survivor" in s.lower():
            if res["survivor_line"] is None and not s.startswith("SURVIVOR n="):
                res["survivor_line"] = s[:200]

    res["total_nodes"] = int(res["cover_nodes"]) + int(res["gpu_nodes"])
    if res["l1_covers"] > 0:
        res["lifts_per_cover"] = round(res["lifts"] / res["l1_covers"], 6)
    if res["time_ms"] and res["time_ms"] > 0:
        sec = res["time_ms"] / 1000.0
        res["gpu_nodes_per_s"] = round(res["gpu_nodes"] / sec, 1)
        res["total_nodes_per_s"] = round(res["total_nodes"] / sec, 1)
    return res


def run_solve(
    solver_bin: Path,
    k: int,
    p: int,
    chain: str,
    threads: int = 8,
    timeout_ms: int = 10000,
    max_survivors: int = 1,
    gpu: int = 1,
    extra_env: Optional[Dict[str, str]] = None,
    hard_timeout_s: Optional[float] = None,
) -> Dict[str, Any]:
    n = k - 1
    cmd = [
        str(solver_bin),
        "solve",
        str(n),
        str(p),
        chain,
        "--inb-prod",
        "--threads",
        str(threads),
        "--timeout-ms",
        str(timeout_ms),
        "--max-survivors",
        str(max_survivors),
    ]
    env = solver_base_env(orderly=5, gpu=gpu, inb_prod=True, extra=extra_env)
    htmo = hard_timeout_s if hard_timeout_s is not None else (timeout_ms / 1000.0 + 15.0)
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=htmo)
        parsed = parse_solver_output(proc.stdout, proc.stderr)
        parsed["rc"] = proc.returncode
    except subprocess.TimeoutExpired as exc:
        out_s = exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err_s = exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        parsed = parse_solver_output(out_s, err_s)
        parsed["verdict"] = "HARD_TIMEOUT"
        parsed["time_ms"] = round(htmo * 1000.0, 1)
        parsed["rc"] = -9
    parsed["k"] = k
    parsed["n"] = n
    parsed["p"] = p
    parsed["chain"] = chain
    return parsed


def run_knuth(
    solver_bin: Path,
    k: int,
    p: int,
    probes: int = 60000,
    threads: int = 8,
    seed: int = 12345,
) -> Dict[str, Any]:
    """Run O5 `lr-solver knuth` (L1 cover-tree upper bound) with `LR_INB_PROD=1`."""
    n = k - 1
    cmd = [str(solver_bin), "knuth", str(n), str(p), str(probes), str(threads), str(seed)]
    env = solver_base_env(orderly=5, gpu=0, inb_prod=True)
    proc = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=120.0)
    text = proc.stdout + "\n" + proc.stderr
    res: Dict[str, Any] = {"k": k, "n": n, "p": p, "probes": probes, "nodes": None, "rel_se": None, "l1": None}
    m = re.search(r"nodes=([0-9.eE+-]+)\s+se=([0-9.eE+-]+)\s+rel_se=([0-9.eE+-]+)\s+l1=([0-9.eE+-]+)", text)
    if m:
        res["nodes"] = float(m.group(1))
        res["se"] = float(m.group(2))
        res["rel_se"] = float(m.group(3))
        res["l1"] = float(m.group(4))
    return res


def run_ht_sample(
    solver_bin: Path,
    k: int,
    p: int,
    chain: str,
    n_samples: int = 32,
    sample_depth: int = 6,
    split_depth: int = 3,
    threads: int = 4,
    per_sample_timeout_ms: int = 8000,
    gpu: int = 1,
    seed_base: int = 1001,
) -> Dict[str, Any]:
    """Run Horvitz-Thompson `LR_SAMPLE=seed:depth` probes using the full solver (with WGAIN/CLIQUE/O5/DOM3/INB_PROD).

    Returns unbiased estimates of total nodes, L1 covers, lifts, and wall time on M5 Max Metal,
    plus exact survivor detection across all sampled subtrees.
    """
    est_nodes: List[float] = []
    est_l1: List[float] = []
    est_lifts: List[float] = []
    est_sec: List[float] = []
    survivors = 0
    timeouts = 0
    o3cuts = 0
    nonempty = 0
    total_raw_nodes = 0
    total_raw_l1 = 0
    total_raw_lifts = 0
    total_raw_sec = 0.0

    for i in range(n_samples):
        seed = seed_base + i * 7919
        r = run_solve(
            solver_bin=solver_bin,
            k=k,
            p=p,
            chain=chain,
            threads=threads,
            timeout_ms=per_sample_timeout_ms,
            max_survivors=1,
            gpu=gpu,
            extra_env={
                "LR_SPLIT_DEPTH": str(split_depth),
                "LR_SAMPLE": f"{seed}:{sample_depth}",
            },
        )
        w = r["sample_weight"]
        if w is None:
            continue
        if r["sample_o3cut"] == 1:
            o3cuts += 1
            est_nodes.append(0.0)
            est_l1.append(0.0)
            est_lifts.append(0.0)
            est_sec.append(0.0)
            continue
        nonempty += 1
        if r["verdict"] == "SURVIVOR":
            survivors += 1
        elif r["verdict"] == "TIMEOUT":
            timeouts += 1
        sec = (r["time_ms"] or 0.0) / 1000.0
        est_nodes.append(w * r["total_nodes"])
        est_l1.append(w * r["l1_covers"])
        est_lifts.append(w * r["lifts"])
        est_sec.append(w * sec)
        total_raw_nodes += r["total_nodes"]
        total_raw_l1 += r["l1_covers"]
        total_raw_lifts += r["lifts"]
        total_raw_sec += sec

    def mean_se(xs: List[float]) -> Tuple[float, float]:
        m = len(xs)
        if m == 0:
            return 0.0, 0.0
        mu = sum(xs) / m
        if m < 2:
            return mu, 0.0
        var = sum((x - mu) ** 2 for x in xs) / (m * (m - 1))
        return mu, math.sqrt(var)

    n_mean, n_se = mean_se(est_nodes)
    l1_mean, l1_se = mean_se(est_l1)
    lf_mean, lf_se = mean_se(est_lifts)
    t_mean, t_se = mean_se(est_sec)
    eff_rate = (total_raw_nodes / total_raw_sec) if total_raw_sec > 0 else 0.0
    lpc = (total_raw_lifts / total_raw_l1) if total_raw_l1 > 0 else 0.0

    return {
        "k": k,
        "p": p,
        "chain": chain,
        "n_samples": len(est_nodes),
        "sample_depth": sample_depth,
        "o3cuts": o3cuts,
        "nonempty": nonempty,
        "survivors": survivors,
        "timeouts": timeouts,
        "est_nodes": n_mean,
        "est_nodes_se": n_se,
        "est_l1": l1_mean,
        "est_l1_se": l1_se,
        "est_lifts": lf_mean,
        "est_metal_sec": t_mean,
        "est_metal_sec_se": t_se,
        "raw_nodes": total_raw_nodes,
        "raw_l1": total_raw_l1,
        "raw_lifts": total_raw_lifts,
        "raw_sec": round(total_raw_sec, 3),
        "raw_nodes_per_s": round(eff_rate, 1),
        "lifts_per_cover": round(lpc, 6),
    }


def run_sharded_probe(
    solver_bin: Path,
    k: int,
    p: int,
    chain: str,
    shard_indices: Sequence[int],
    n_shards: int = 256,
    split_depth: int = 3,
    threads: int = 8,
    timeout_ms: int = 10000,
    gpu: int = 1,
) -> Dict[str, Any]:
    """Run stratified shard probes (`LR_SPLIT_DEPTH=3 LR_SHARD=i/N`) to confirm zero survivors & measure throughput."""
    rows: List[Dict[str, Any]] = []
    any_survivor = False
    all_closed = True
    tot_nodes = 0
    tot_l1 = 0
    tot_lifts = 0
    tot_sec = 0.0
    tot_items = 0
    total_tree_items = None
    for si in shard_indices:
        r = run_solve(
            solver_bin=solver_bin,
            k=k,
            p=p,
            chain=chain,
            threads=threads,
            timeout_ms=timeout_ms,
            max_survivors=1,
            gpu=gpu,
            extra_env={
                "LR_SPLIT_DEPTH": str(split_depth),
                "LR_SHARD": f"{si}/{n_shards}",
                "LR_SHARD_INFO": "1",
            },
        )
        rows.append(
            {
                "shard": f"{si}/{n_shards}",
                "verdict": r["verdict"],
                "time_ms": r["time_ms"],
                "cover_nodes": r["cover_nodes"],
                "gpu_nodes": r["gpu_nodes"],
                "total_nodes": r["total_nodes"],
                "l1_covers": r["l1_covers"],
                "lifts": r["lifts"],
                "lifts_per_cover": r["lifts_per_cover"],
                "total_nodes_per_s": r["total_nodes_per_s"],
                "shard_items": r["shard_items"],
                "shard_total_items": r["shard_total_items"],
                "tight_only": r["tight_only"],
            }
        )
        if r["verdict"] == "SURVIVOR":
            any_survivor = True
        if r["verdict"] != "EMPTY":
            all_closed = False
        tot_nodes += r["total_nodes"]
        tot_l1 += r["l1_covers"]
        tot_lifts += r["lifts"]
        tot_sec += (r["time_ms"] or 0.0) / 1000.0
        if r["shard_items"] is not None:
            tot_items += r["shard_items"]
        if r["shard_total_items"] is not None:
            total_tree_items = r["shard_total_items"]

    proj_sec = None
    proj_nodes = None
    if all_closed and tot_items > 0 and total_tree_items:
        scale = total_tree_items / tot_items
        proj_sec = round(tot_sec * scale, 2)
        proj_nodes = round(tot_nodes * scale, 1)

    return {
        "k": k,
        "p": p,
        "chain": chain,
        "n_shards": n_shards,
        "shards_tested": list(shard_indices),
        "any_survivor": any_survivor,
        "all_closed_empty": all_closed,
        "tot_nodes": tot_nodes,
        "tot_l1": tot_l1,
        "tot_lifts": tot_lifts,
        "tot_sec": round(tot_sec, 3),
        "lifts_per_cover": round(tot_lifts / tot_l1, 6) if tot_l1 > 0 else 0.0,
        "nodes_per_s": round(tot_nodes / tot_sec, 1) if tot_sec > 0 else 0.0,
        "proj_full_metal_sec_if_closed": proj_sec,
        "proj_full_nodes_if_closed": proj_nodes,
        "rows": rows,
    }


# ---------------------------------------------------------------------------
# Phase 2: Exact Decoupled Nodes x Piecewise-nw LogCDFS ETA Model (BENCHMARK.md)
# ---------------------------------------------------------------------------

# Wave 9/10 exact Lean-kernel `B_target` bounds (`StagedCellsWSqrt{12..21}*.lean`)
BOUNDS_W10: Dict[int, Dict[str, Any]] = {
    12: {"n": 11, "D0": 27_720, "G": 176.8471, "G_deg2": 176.8471, "P": 176.8471},
    13: {"n": 12, "D0": 360_360, "G": 216.5542, "G_deg2": 216.5542, "P": 221.8653},
    14: {"n": 13, "D0": 360_360, "G": 267.1123, "G_deg2": 263.9565, "P": 268.0424},
    15: {"n": 14, "D0": 360_360, "G": 318.1034, "G_deg2": 312.8515, "P": 324.6837},
    16: {"n": 15, "D0": 720_720, "G": 371.8068, "G_deg2": 370.8866, "P": 376.9659},
    17: {"n": 16, "D0": 12_252_240, "G": 435.2187, "G_deg2": 435.2187, "P": 439.7442},
    18: {"n": 17, "D0": 12_252_240, "G": 508.6450, "G_deg2": 503.5910, "P": 516.1285},
    19: {"n": 18, "D0": 232_792_560, "G": 579.7945, "G_deg2": 578.9772, "P": 597.4558},
    20: {"n": 19, "D0": 232_792_560, "G": 665.1135, "G_deg2": 665.1135, "P": 683.9277},
    21: {"n": 20, "D0": 232_792_560, "G": 759.5712, "G_deg2": 758.3217, "P": 778.7743},
}

# Hardware calibration anchors from `tools/fleet/BENCHMARK.md` Section 2
BENCH_ANCHORS: Dict[int, List[Tuple[int, float, float]]] = {
    17: [
        (331, 5.46e9, 0.15),
        (449, 3.67e10, 0.15),
        (571, 1.27e11, 0.12),
        (643, 2.25e11, 0.10),
        (661, 2.82e11, 0.10),
    ],
    18: [
        (449, 1.01e11, 0.15),
        (557, 4.25e11, 1.22 / 4.25),
        (661, 1.96e12, 0.41 / 1.96),
        (733, 4.02e12, 1.21 / 4.02),
    ],
    19: [
        (661, 6.62e12, 1.24 / 6.62),
        (733, 1.67e13, 0.25 / 1.67),
        (811, 3.47e13, 0.45 / 3.47),
    ],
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

# Piecewise LogCDFS CUDA speedup multipliers (BENCHMARK.md Section 2)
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

# Baseline v2 RTX 5060 Ti (85% util) rate table (M nodes/s) by (k, nw)
V2_RATE_MPS: Dict[int, Dict[int, float]] = {
    17: {4: 36.0, 5: 34.0, 7: 28.5, 8: 22.0, 10: 15.5, 12: 14.2, 14: 11.0, 16: 9.5, 20: 7.5},
    18: {4: 34.0, 5: 30.0, 7: 26.1, 8: 22.0, 10: 17.3, 12: 15.4, 14: 11.5, 16: 9.5, 20: 7.8},
    19: {4: 30.0, 5: 26.0, 7: 22.0, 8: 18.0, 10: 15.0, 12: 13.0, 14: 8.67, 16: 8.5, 20: 7.5},
    20: {4: 28.0, 5: 24.0, 7: 20.0, 8: 17.0, 10: 14.5, 12: 12.7, 14: 9.38, 16: 9.5, 20: 7.8},
    21: {4: 28.0, 5: 24.0, 7: 20.0, 8: 17.0, 10: 14.5, 12: 13.0, 14: 12.3, 16: 11.2, 20: 7.82},
}


def nw_for_prime(p: int) -> int:
    """Bitset word count `nw` in `lr-solver` for modulus `p` (`ceil(p / 64)` rounded up to kernel tier)."""
    w = (p + 63) // 64
    for tier in (4, 5, 7, 8, 10, 12, 14, 16, 20):
        if w <= tier:
            return tier
    return 20


def fit_benchmark_regression(k: int) -> Tuple[float, float, float, float]:
    """Return `(a_hat, b_hat, x_bar, beta)` from `BENCHMARK.md` Bayesian log-linear fit."""
    pts = BENCH_ANCHORS[k]
    beta = 2.1 * (k - 1)
    b0 = 0.39 * (k - 1)
    sb0 = 0.05 * (k - 1)
    xs = [math.log(p) for p, _, _ in pts]
    ys = [math.log(N) + beta * ((p - 1) % k) / (p - 1) for p, N, _ in pts]
    ws = [1.0 / (s * s) for _, _, s in pts]
    W = sum(ws)
    x_bar = sum(w * x for w, x in zip(ws, xs)) / W
    y_bar = sum(w * y for w, y in zip(ws, ys)) / W
    sxx = sum(w * (x - x_bar) ** 2 for w, x in zip(ws, xs))
    sxy = sum(w * (x - x_bar) * (y - y_bar) for w, x, y in zip(ws, xs, ys))
    b_hat = (sxy + b0 / (sb0 * sb0)) / (sxx + 1.0 / (sb0 * sb0))
    return y_bar, b_hat, x_bar, beta


def prime_1node_sec_85pct(k: int, p: int, is_composite_pp: bool = False) -> float:
    """Projected 1-node RTX 5060 Ti (85% util) wall-clock seconds for prime `p` at dimension `k`."""
    a_hat, b_hat, x_bar, beta = fit_benchmark_regression(k)
    nodes = math.exp(a_hat + b_hat * (math.log(p) - x_bar) - beta * ((p - 1) % k) / (p - 1))
    nw = nw_for_prime(p)
    r_v2 = V2_RATE_MPS[k][nw] * 1e6
    mult = 1.0 if is_composite_pp else LOGCDFS_MULT[nw]
    return nodes / (r_v2 * mult)


def list_eta_dict(k: int, primes: Sequence[int]) -> Dict[str, float]:
    """Compute calibrated 1-node (85%) and 3-GPU (`cafe-1`+`cafe-2`+`office-1` = 2.90x) ETAs at 85%, 95%, and 100%."""
    sec_1n_85 = sum(prime_1node_sec_85pct(k, p) for p in primes)
    days_1n_85 = sec_1n_85 / 86400.0
    days_2n_85 = days_1n_85 / 2.0
    days_3gpu_85 = days_1n_85 / 2.90
    # BENCHMARK.md line 5 & 90: 95% scales ~1.08x faster than 85%; 100% headless scales ~1.13x faster than 85%
    days_3gpu_95 = days_3gpu_85 / 1.08
    days_3gpu_100 = days_3gpu_85 / 1.13
    return {
        "node1_logcdfs_85pct_days": round(days_1n_85, 2),
        "cluster_2node_85pct_days": round(days_2n_85, 2),
        "cluster_3gpu_85pct_days": round(days_3gpu_85, 2),
        "cluster_3gpu_95pct_days": round(days_3gpu_95, 2),
        "cluster_3gpu_100pct_days": round(days_3gpu_100, 2),
        "cluster_100node_hours": round(days_1n_85 * 24.0 / 100.0, 2),
    }


def run_wbounds_pick_primes(
    wbounds_bin: Path,
    k: int,
    bound: float,
    d0: int,
    p_min: int,
    pp_mult: int = 1,
    extras: Sequence[int] = (),
    exclude: Sequence[int] = (),
) -> Dict[str, Any]:
    """Invoke `lr-wbounds pick-primes` and parse exact output + `verify_log_bound_cert_sub: PASS`."""
    cmd = [
        str(wbounds_bin),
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
        cmd += ["--extras", ",".join(str(x) for x in extras)]
    if exclude:
        cmd += ["--exclude", ",".join(str(x) for x in exclude)]

    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    out = proc.stdout
    consec_m = re.search(
        r"Consecutive:\s+count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)\s+cost=([0-9.eE+-]+)",
        out,
    )
    knap_m = re.search(
        r"Knapsack DP:\s+count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)\s+cost=([0-9.eE+-]+)",
        out,
    )
    primes_m = re.search(r"Primes:\s+\[([0-9,\s]+)\]", out)
    cert_pass = "verify_log_bound_cert_sub: PASS" in out
    if not (knap_m and primes_m and cert_pass):
        raise RuntimeError(f"Failed parsing lr-wbounds pick-primes output:\n{out}")

    primes = [int(x.strip()) for x in primes_m.group(1).split(",") if x.strip()]
    ln_total = float(knap_m.group(3))
    margin = float(knap_m.group(4))
    res: Dict[str, Any] = {
        "count": int(knap_m.group(1)),
        "p_min_req": p_min,
        "p_min_actual": primes[0],
        "p_max": int(knap_m.group(2)),
        "ln_D_total": round(ln_total, 6),
        "bound": bound,
        "margin": round(margin, 6),
        "verify_log_bound_cert_sub": "PASS" if cert_pass else "FAIL",
        "picker": "lr-wbounds pick-primes",
        "knapsack_model_cost": float(knap_m.group(5)),
        "primes": primes,
        "pp_mult": pp_mult,
    }
    if consec_m:
        res["consecutive"] = {
            "count": int(consec_m.group(1)),
            "p_max": int(consec_m.group(2)),
            "ln_D_total": round(float(consec_m.group(3)), 4),
            "margin": round(float(consec_m.group(4)), 4),
        }
    return res


def run_phase1(solver_bin: Path, out_json: Path, threads: int = 8) -> Dict[str, Any]:
    """Run systematic Phase 1 odd prime-power gate sweep across k = 12..21."""
    results: Dict[str, Any] = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "solver_bin": str(solver_bin),
        "full_closures": [],
        "sharded_probes": [],
        "ht_samples": [],
        "obstructions": [],
    }

    # 1. Exact obstruction & nats matrix for all target (k, q, e)
    targets: List[Tuple[int, int, int]] = []
    for k in range(12, 22):
        targets.append((k, 3, 4))  # 3^4 = 81
        targets.append((k, 3, 5))  # 3^5 = 243
    for k in range(18, 22):
        targets.append((k, 3, 6))  # 3^6 = 729
        targets.append((k, 5, 4))  # 5^4 = 625
        targets.append((k, 23, 2))  # 23^2 = 529
    for k in (20, 21):
        targets.append((k, 29, 2))  # 29^2 = 841

    for k, q, e in targets:
        ob = theoretical_obstruction(k, q, e)
        mult, nats = pp_extra_mult(k, q, e)
        ob["extra_mult_over_baseLcm"] = mult
        ob["extra_nats_over_baseLcm"] = round(nats, 6)
        ob["extra_nats_over_q"] = round(math.log(q), 6) if q > k else round(nats, 6)
        results["obstructions"].append(ob)

    print("=== Phase 1A: Fast Full-Tree Closures (3^4=81, 3^5=243 on k=12..15) ===", flush=True)
    full_jobs: List[Tuple[int, int, str, int]] = [
        # (k, qe, chain, timeout_ms)
        (12, 81, "3,2,2,3", 10000),
        (12, 81, "2,2,3,3", 10000),
        (12, 243, "3,2,2", 10000),
        (12, 243, "2,2,3", 10000),
        (13, 81, "3,3", 10000),
        (13, 81, "3,2", 10000),
        (13, 243, "3,2", 15000),
        (13, 243, "3,3", 15000),
        (13, 243, "2,3", 15000),
        (14, 243, "3", 20000),
        (14, 243, "3,2", 20000),
        (15, 243, "3", 15000),
        (15, 243, "3,2", 15000),
    ]
    for k, qe, chain, tmo in full_jobs:
        r = run_solve(solver_bin, k, qe, chain, threads=threads, timeout_ms=tmo, max_survivors=1, gpu=1)
        print(
            f"  k={k:2d} p={qe:3d} ch={chain:8s} => {r['verdict']:8s} "
            f"t={r['time_ms']}ms nodes={r['total_nodes']:,} l1={r['l1_covers']:,} "
            f"lifts={r['lifts']:,} ({r['lifts_per_cover']:.4f}/cov) rate={r['total_nodes_per_s']/1e6:.2f}M/s",
            flush=True,
        )
        results["full_closures"].append(r)

    print("\n=== Phase 1B: Stratified Sharded Probes (Survivor Check + Throughput) ===", flush=True)
    # Test stratified shards across the tree for every target gate on k=14..21
    shard_jobs: List[Tuple[int, int, str, List[int], int, int]] = [
        # 3^4 = 81 on k = 14..21
        (14, 81, "3,2", [0, 32], 64, 4000),
        (15, 81, "3,2", [0, 32], 64, 4000),
        (16, 81, "3,2", [0, 32], 64, 4000),
        (17, 81, "3,2", [0, 32], 64, 4000),
        (18, 81, "3,2", [0, 32], 64, 4000),
        (19, 81, "3,2", [0, 32], 64, 4000),
        (20, 81, "3,2", [0, 32], 64, 4000),
        (21, 81, "3,2", [0, 32], 64, 4000),
        # 3^5 = 243 on k = 14..21 (confirm zero absorbed survivors + measure steady throughput)
        (14, 243, "3,2", [0, 16, 32, 48], 64, 8000),
        (15, 243, "3,2", [0, 32, 64, 96], 128, 6000),
        (16, 243, "3,2", [0, 32, 64, 96], 128, 6000),
        (17, 243, "3,2", [0, 32, 64, 96], 128, 6000),
        (18, 243, "3,2", [0, 64, 128, 192], 256, 6000),
        (18, 243, "3,3", [0, 128], 256, 5000),
        (18, 243, "2,3", [0, 128], 256, 5000),
        (19, 243, "3,2", [0, 64, 128, 192], 256, 6000),
        (20, 243, "3,2", [0, 64, 128, 192], 256, 6000),
        (21, 243, "3,2", [0, 64, 128, 192], 256, 6000),
        # 3^6 = 729 on k = 18..21
        (18, 729, "3", [0, 128], 256, 5000),
        (19, 729, "3", [0, 128], 256, 5000),
        (20, 729, "3", [0, 128], 256, 5000),
        (21, 729, "3", [0, 128], 256, 5000),
        # 5^4 = 625 on k = 18..21
        (18, 625, "5", [0, 128], 256, 5000),
        (18, 625, "2,5", [0, 128], 256, 5000),
        (19, 625, "5", [0, 128], 256, 5000),
        (20, 625, "5", [0, 128], 256, 5000),
        (21, 625, "5", [0, 128], 256, 5000),
        # 23^2 = 529 on k = 18..21 (unobstructed for k <= 24!)
        (18, 529, "2,2", [0, 128], 256, 5000),
        (19, 529, "2,2", [0, 128], 256, 5000),
        (20, 529, "2,2", [0, 128], 256, 5000),
        (21, 529, "2,2", [0, 128], 256, 5000),
        # 29^2 = 841 on k = 20..21 (unobstructed for k <= 30!)
        (20, 841, "2,2", [0, 128], 256, 5000),
        (21, 841, "2,2", [0, 128], 256, 5000),
    ]
    for k, qe, chain, idxs, nsh, tmo in shard_jobs:
        sp = run_sharded_probe(solver_bin, k, qe, chain, idxs, n_shards=nsh, threads=threads, timeout_ms=tmo, gpu=1)
        print(
            f"  k={k:2d} p={qe:3d} ch={chain:5s} shards={len(idxs)}/{nsh}: "
            f"surv={sp['any_survivor']} closed={sp['all_closed_empty']} "
            f"l1={sp['tot_l1']:,} lifts={sp['tot_lifts']:,} ({sp['lifts_per_cover']:.4f}/cov) "
            f"rate={sp['nodes_per_s']/1e6:.2f}M/s proj_s={sp['proj_full_metal_sec_if_closed']}",
            flush=True,
        )
        results["sharded_probes"].append(sp)

    print("\n=== Phase 1C: Horvitz-Thompson LR_SAMPLE Full-Tree Size & Metal ETA Estimates ===", flush=True)
    # Depth chosen so single sampled subtrees finish cleanly within per_sample_timeout_ms
    ht_jobs: List[Tuple[int, int, str, int, int, int]] = [
        # (k, qe, chain, n_samples, sample_depth, per_sample_timeout_ms)
        (14, 243, "3,2", 24, 5, 3500),
        (15, 243, "3,2", 24, 6, 3500),
        (16, 243, "3,2", 24, 7, 3500),
        (17, 243, "3,2", 24, 8, 3500),
        (18, 243, "3,2", 32, 9, 3500),
        (19, 243, "3,2", 24, 10, 3500),
        (20, 243, "3,2", 24, 11, 3500),
        (21, 243, "3,2", 24, 12, 3500),
        (18, 729, "3", 20, 9, 3500),
        (19, 729, "3", 20, 10, 3500),
        (20, 729, "3", 20, 11, 3500),
        (21, 729, "3", 20, 12, 3500),
        (18, 625, "5", 20, 9, 3500),
        (20, 625, "5", 20, 11, 3500),
        (21, 625, "5", 20, 12, 3500),
        (18, 529, "2,2", 20, 9, 3500),
        (20, 529, "2,2", 20, 11, 3500),
        (21, 529, "2,2", 20, 12, 3500),
        (20, 841, "2,2", 20, 11, 3500),
        (21, 841, "2,2", 20, 12, 3500),
    ]
    for k, qe, chain, nsamp, sdepth, tmo in ht_jobs:
        ht = run_ht_sample(
            solver_bin=solver_bin,
            k=k,
            p=qe,
            chain=chain,
            n_samples=nsamp,
            sample_depth=sdepth,
            threads=4,
            per_sample_timeout_ms=tmo,
            gpu=1,
        )
        print(
            f"  HT k={k:2d} p={qe:3d} ch={chain:4s} (d={sdepth}, N={ht['n_samples']}, tmo={ht['timeouts']}, surv={ht['survivors']}): "
            f"nodes={ht['est_nodes']:.2e}±{ht['est_nodes_se']:.1e} "
            f"l1={ht['est_l1']:.2e} metal_t={ht['est_metal_sec']:.1f}s ({ht['est_metal_sec']/3600:.2f}h) "
            f"lpc={ht['lifts_per_cover']:.4f}",
            flush=True,
        )
        results["ht_samples"].append(ht)

    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(results, indent=2) + "\n")
    print(f"\nWrote Phase 1 results to {out_json}", flush=True)
    return results


def pp_bundle_multiplier(k: int, gates: Sequence[int]) -> Tuple[int, float]:
    """Exact extra factor `lcm(baseLcm(k-1), *gates) / baseLcm(k-1)` and `ln(mult)`."""
    d0 = base_lcm(k - 1)
    d_eff = d0
    for g in gates:
        d_eff = math.lcm(d_eff, int(g))
    mult = d_eff // d0
    return mult, math.log(mult)


def run_budgets(
    wbounds_bin: Path,
    suite_map: Dict[int, Dict[str, List[int]]],
    out_json: Path,
) -> Dict[str, Any]:
    """Run `lr-wbounds pick-primes` (`verify_log_bound_cert_sub: PASS`) across `k = 12..21`.

    `suite_map[k]` maps `bundle_name -> [pp_gate_1, ...]`.
    Computes exact nats shaved, dropped top primes vs `none` and vs Wave 10 baseline,
    and updated 3-GPU cluster ETAs (`cafe-1` + `cafe-2` + `office-1` @ 85%, 95%, 100%)
    for `k = 17..21`.
    """
    floors_by_k: Dict[int, List[Tuple[str, int, List[int]]]] = {
        12: [("p_gt_12", 13, []), ("B47_clean", 47, []), ("k12_p67", 67, [])],
        13: [("p_gt_13", 17, []), ("B157", 157, []), ("k13_p179", 179, [])],
        14: [("p_gt_14", 17, []), ("k14_p131", 131, []), ("B191", 191, [])],
        15: [("p_gt_15", 17, []), ("k15_p191", 191, [])],
        16: [("p_gt_16", 17, []), ("k16_p191", 191, [])],
        17: [("safe_p211_31", 211, [31]), ("safe_p211", 211, []), ("hybrid_p131", 131, [])],
        18: [("safe_p211", 211, []), ("hybrid_p173", 173, []), ("hybrid_p163", 163, []), ("hybrid_p131", 131, [])],
        19: [("safe_p211_37", 211, [37]), ("safe_p211", 211, []), ("hybrid_p127_37", 127, [37])],
        20: [("safe_p211", 211, []), ("hybrid_p127", 127, [])],
        21: [("safe_p211", 211, []), ("hybrid_p127", 127, [])],
    }

    report: Dict[str, Any] = {
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "wbounds_bin": str(wbounds_bin),
        "by_k": {},
    }

    for k in range(12, 22):
        info = BOUNDS_W10[k]
        d0 = int(info["D0"])
        tracks = [("G_deg2", float(info["G_deg2"])), ("P", float(info["P"]))]
        if abs(float(info["G"]) - float(info["G_deg2"])) > 1e-6:
            tracks.insert(1, ("G", float(info["G"])))

        k_out: Dict[str, Any] = {"k": k, "n": info["n"], "D0": d0, "bounds": info, "runs": {}}
        suites = suite_map.get(k, {"none": []})
        for tname, bound in tracks:
            k_out["runs"][tname] = {}
            for sname, gates in suites.items():
                pp_mult, ln_bonus = pp_bundle_multiplier(k, gates)
                k_out["runs"][tname][sname] = {
                    "pp_gates": list(gates),
                    "pp_mult": pp_mult,
                    "ln_bonus": round(ln_bonus, 6),
                    "floors": {},
                }
                for fname, p_min, extras in floors_by_k[k]:
                    # Exclude any extra that divides d0 * pp_mult
                    eff_d = d0 * pp_mult
                    clean_ex = [x for x in extras if eff_d % x != 0]
                    r = run_wbounds_pick_primes(wbounds_bin, k, bound, d0, p_min, pp_mult=pp_mult, extras=clean_ex)
                    r["pp_gates"] = list(gates)
                    r["ln_bonus"] = round(ln_bonus, 6)
                    if k >= 17:
                        r["eta_3gpu_cluster"] = list_eta_dict(k, r["primes"])
                    k_out["runs"][tname][sname]["floors"][fname] = r

            # Annotate diffs vs `none`
            if "none" in k_out["runs"][tname]:
                base_floors = k_out["runs"][tname]["none"]["floors"]
                for sname in k_out["runs"][tname]:
                    if sname == "none":
                        continue
                    for fname, r in k_out["runs"][tname][sname]["floors"].items():
                        b_pr = set(base_floors[fname]["primes"])
                        c_pr = set(r["primes"])
                        r["diff_vs_none"] = {
                            "dropped": sorted(b_pr - c_pr),
                            "added": sorted(c_pr - b_pr),
                            "count_delta": r["count"] - base_floors[fname]["count"],
                            "p_max_delta": r["p_max"] - base_floors[fname]["p_max"],
                        }
                        if k >= 17:
                            b_d = base_floors[fname]["eta_3gpu_cluster"]["cluster_3gpu_85pct_days"]
                            c_d = r["eta_3gpu_cluster"]["cluster_3gpu_85pct_days"]
                            r["diff_vs_none"]["eta_speedup_vs_none"] = round(b_d / c_d, 4) if c_d > 0 else None
                            r["diff_vs_none"]["eta_pct_cut_vs_none"] = round((1.0 - c_d / b_d) * 100.0, 2) if b_d > 0 else None

        report["by_k"][str(k)] = k_out

    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Wrote combined k=12..21 budgets to {out_json}", flush=True)
    return report


def update_k18_manifest(
    wbounds_bin: Path,
    manifest_path: Path,
    new_bundles: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    """Update `ideas/lists/k18_floor_validated.json` cleanly with Wave 11 unobstructed bundles.

    Preserves all Wave 8 empirical validation records (`c2_tree_pure_19_337`,
    `gpu_hybrid_floor_19_211`, `gpu_cpu_parity_checks`, `lr_solver_and_pp_checks`,
    `concrete_q_schedule_19_773`) and verifies `lr-wbounds pick-primes` PASS on every entry.
    """
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    from emit_concrete_q_k18 import k18_concrete_q_for_prime  # noqa: E402

    data = json.loads(manifest_path.read_text())
    d0 = 12_252_240
    bounds = {
        "G": 503.5910,  # StagedCellsWSqrt18Deg2 (WSqrt + HKZ-3 + Deg2 (17,5,7)<=531)
        "P": 516.1285,  # StagedCellsWSqrt18 (pure-kernel, zero GenumCaps)
    }
    floors = [
        ("safe_p211", 211),
        ("hybrid_p173", 173),
        ("hybrid_p163", 163),
        ("hybrid_p131", 131),
    ]

    # Reference Allikvere p>=211 baselines already stored in manifest
    base_G = data["allikvere_baselines_p211_none"]["G"]
    base_P = data["allikvere_baselines_p211_none"]["P"]

    def dyadic_e(p: int, q0: int) -> int:
        e = 0
        while (p << e) < q0:
            e += 1
        return e

    # Merge existing + new unobstructed bundles
    bundles: Dict[str, Dict[str, Any]] = dict(data["pp_bundles_unobstructed"])
    for bname, binfo in new_bundles.items():
        gates = list(binfo["pp_gates"])
        # Safety guard: NEVER allow universally q^2-obstructed 121 or 169 on k=18
        assert 121 not in gates and 169 not in gates, f"Obstructed gate in {bname}: {gates}"
        pp_mult, ln_bonus = pp_bundle_multiplier(18, gates)
        bundles[bname] = {
            "pp_gates": gates,
            "pp_mult": pp_mult,
            "ln_bonus": ln_bonus,
            "notes": binfo["notes"],
        }

    data["pp_bundles_unobstructed"] = bundles
    data["meta"]["generated_utc"] = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    data["meta"]["wave11_high_pp_update"] = (
        "Added verified unobstructed Wave 11 high prime-power bundles (3^5 = 243 and verified 2^e gates) "
        "with lr-wbounds pick-primes (verify_log_bound_cert_sub: PASS) and calibrated 3-GPU cluster ETAs "
        "(cafe-1 + cafe-2 + office-1 @ 85%, 95%, and 100%). Obstructed 121 & 169 remain strictly excluded."
    )

    total_entries = 0
    for track in ("G", "P"):
        bound = bounds[track]
        ref_base = base_G if track == "G" else base_P
        for bname, binfo in bundles.items():
            pp_mult = int(binfo["pp_mult"])
            gates = list(binfo["pp_gates"])
            data["prime_lists"].setdefault(track, {})[bname] = {}
            for fname, p_min in floors:
                r = run_wbounds_pick_primes(wbounds_bin, 18, bound, d0, p_min, pp_mult=pp_mult)
                primes = r["primes"]
                per_prime_schedule = []
                l_hist: Dict[str, int] = {}
                for p in primes:
                    L, Q = k18_concrete_q_for_prime(p)
                    e = L.bit_length() - 1
                    e_old = dyadic_e(p, 1621)
                    chain = "1" if e == 0 else ",".join(["2"] * e)
                    per_prime_schedule.append(
                        {
                            "p": p,
                            "L": L,
                            "e": e,
                            "Q": Q,
                            "chain": chain,
                            "doublings_saved": e_old - e,
                        }
                    )
                    lk = f"L={L}"
                    l_hist[lk] = l_hist.get(lk, 0) + 1

                sum_p85 = sum(p ** 8.5 for p in primes)
                sum_p9 = sum(p ** 9 for p in primes)
                sum_p10 = sum(p ** 10 for p in primes)
                eta = list_eta_dict(18, primes)
                entry = {
                    "count": r["count"],
                    "p_min_req": p_min,
                    "p_min_actual": primes[0],
                    "p_max": r["p_max"],
                    "ln_D_total": r["ln_D_total"],
                    "bound": bound,
                    "margin": r["margin"],
                    "verify_log_bound_cert_sub": r["verify_log_bound_cert_sub"],
                    "picker": r["picker"],
                    "knapsack_model_cost": r["knapsack_model_cost"],
                    "consecutive": r.get("consecutive"),
                    "primes": primes,
                    "pp_mult": pp_mult,
                    "pp_gates": gates,
                    "concrete_q_L_histogram": l_hist,
                    "sum_p85": sum_p85,
                    "sum_p9": sum_p9,
                    "sum_p10": sum_p10,
                    "eta_3gpu_cluster": eta,
                    "speedup_vs_allikvere_p211_none": {
                        "p85_speedup": round(ref_base["sum_p85"] / sum_p85, 4),
                        "p9_speedup": round(ref_base["sum_p9"] / sum_p9, 4),
                        "p10_speedup": round(ref_base["sum_p10"] / sum_p10, 4),
                        "p9_pct_cut": round((1.0 - sum_p9 / ref_base["sum_p9"]) * 100.0, 2),
                    },
                    "speedup_vs_allikvere_P_p211_none": {
                        "p9_speedup": round(base_P["sum_p9"] / sum_p9, 4),
                        "p9_pct_cut": round((1.0 - sum_p9 / base_P["sum_p9"]) * 100.0, 2),
                    },
                    "per_prime_concrete_q": per_prime_schedule,
                }
                data["prime_lists"][track][bname][fname] = entry
                total_entries += 1

    data["meta"]["prime_picker"] = (
        f"lr-wbounds pick-primes (verify_log_bound_cert_sub: PASS on all {total_entries} entries)"
    )

    # Refresh existing recommended_3gpu_launch entries with updated 85%/95%/100% ETAs
    # and add Wave 11 recommended launch configurations
    def make_rec(track: str, bname: str, fname: str, track_desc: str, engine_rec: str) -> Dict[str, Any]:
        e = data["prime_lists"][track][bname][fname]
        return {
            "track": track_desc,
            "bundle": bname,
            "pp_gates": e["pp_gates"],
            "obstructed_removed": [121, 169],
            "engine_recommendation": engine_rec,
            "bound": e["bound"],
            "count": e["count"],
            "p_min": e["p_min_actual"],
            "p_max": e["p_max"],
            "ln_D_total": e["ln_D_total"],
            "margin": e["margin"],
            "verify_log_bound_cert_sub": e["verify_log_bound_cert_sub"],
            "concrete_q_L_histogram": e["concrete_q_L_histogram"],
            "eta_3gpu_cluster": e["eta_3gpu_cluster"],
            "speedup_vs_allikvere_p211_none": e["speedup_vs_allikvere_p211_none"],
            "primes": e["primes"],
        }

    # Update 95% ETA on existing recommendations too
    for rkey, rval in list(data["recommended_3gpu_launch"].items()):
        t = "P" if rval["track"].startswith("P") else "G"
        b = rval["bundle"]
        fn = "hybrid_p131" if "p131" in rkey else ("hybrid_p163" if "p163" in rkey else "safe_p211")
        if b in data["prime_lists"][t] and fn in data["prime_lists"][t][b]:
            rval["eta_3gpu_cluster"] = data["prime_lists"][t][b][fn]["eta_3gpu_cluster"]

    if "pp_243_256_289_343" in bundles:
        data["recommended_3gpu_launch"]["w11_fast_G_deg2_pp243_256_289_343_safe_p211"] = make_rec(
            "G",
            "pp_243_256_289_343",
            "safe_p211",
            "G (WSqrt+HKZ3+Deg2 (17,5,7)<=531, zero lift-bound 125)",
            "lr-solver CUDA GPU + Wave 11 fast PP gates [3^5=243 (31m), 2^8=256 (2m), 17^2=289, 7^3=343]",
        )
    if "pp_243_289_343_512_529_625" in bundles:
        data["recommended_3gpu_launch"]["w11_full_G_deg2_pp243_289_343_512_529_625_safe_p211"] = make_rec(
            "G",
            "pp_243_289_343_512_529_625",
            "safe_p211",
            "G (WSqrt+HKZ3+Deg2 (17,5,7)<=531, full Wave 11 high-ROI PP suite, +24.59 nats)",
            "lr-solver CUDA GPU + Wave 11 high-ROI PP gates [243,289,343,512,529,625] (~5.5h total PP cost on 3-GPU@95%)",
        )
        data["recommended_3gpu_launch"]["w11_full_P_pp243_289_343_512_529_625_safe_p211"] = make_rec(
            "P",
            "pp_243_289_343_512_529_625",
            "safe_p211",
            "P (WSqrt+HKZ3 pure-kernel, zero GenumCaps, full Wave 11 high-ROI PP suite, +24.59 nats)",
            "lr-solver CUDA GPU + Wave 11 high-ROI PP gates [243,289,343,512,529,625] (zero GenumCaps)",
        )
        data["recommended_3gpu_launch"]["w11_full_G_deg2_pp243_289_343_512_529_625_hybrid_p131"] = make_rec(
            "G",
            "pp_243_289_343_512_529_625",
            "hybrid_p131",
            "G (WSqrt+HKZ3+Deg2) + B5 GPU lr_hybrid floor [131..251] + full Wave 11 PP suite",
            "B5 CUDA lr_hybrid on [131..251] + lr-solver CUDA on p>=257 + Wave 11 PP [243,289,343,512,529,625]",
        )

    manifest_path.write_text(json.dumps(data, indent=2) + "\n")
    print(f"Updated {manifest_path} ({total_entries} verified prime-list entries)", flush=True)
    return data


def main() -> None:
    ap = argparse.ArgumentParser(description="Wave 11 High Prime-Power Gate Probe & Budget Suite.")
    ap.add_argument("--mode", choices=["phase1", "budgets", "update-k18"], default="phase1")
    ap.add_argument("--threads", type=int, default=8)
    ap.add_argument(
        "--out-json",
        type=Path,
        default=Path("w11_high_pp_phase1.json"),
        help="Path for intermediate JSON output",
    )
    ap.add_argument(
        "--suites-json",
        type=Path,
        default=None,
        help="Optional JSON mapping k -> {suite_name: [pp_gates]} for --mode budgets",
    )
    args = ap.parse_args()

    solver_bin = find_binary("tools/solver/target/release/lr-solver", "LR_SOLVER_BIN")
    wbounds_bin = find_binary("tools/wbounds/target/release/lr-wbounds", "LR_WBOUNDS_BIN")

    if args.mode == "phase1":
        if not solver_bin.exists():
            print(f"ERROR: lr-solver not found at {solver_bin}", file=sys.stderr)
            sys.exit(1)
        run_phase1(solver_bin, args.out_json, threads=args.threads)
    elif args.mode == "budgets":
        if not wbounds_bin.exists():
            print(f"ERROR: lr-wbounds not found at {wbounds_bin}", file=sys.stderr)
            sys.exit(1)
        if args.suites_json and args.suites_json.exists():
            raw = json.loads(args.suites_json.read_text())
            suite_map = {int(k): v for k, v in raw.items()}
        else:
            suite_map = {k: {"none": []} for k in range(12, 22)}
        run_budgets(wbounds_bin, suite_map, args.out_json)
    elif args.mode == "update-k18":
        if not wbounds_bin.exists():
            print(f"ERROR: lr-wbounds not found at {wbounds_bin}", file=sys.stderr)
            sys.exit(1)
        if not (args.suites_json and args.suites_json.exists()):
            print("ERROR: --suites-json required for --mode update-k18", file=sys.stderr)
            sys.exit(1)
        new_bundles = json.loads(args.suites_json.read_text())
        update_k18_manifest(wbounds_bin, REPO_ROOT / "ideas" / "lists" / "k18_floor_validated.json", new_bundles)


if __name__ == "__main__":
    main()
