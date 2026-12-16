#!/usr/bin/env python3
"""SQLite + HTTP distributed work queue for lr-solver sharded sieve runs.

Uses lr-solver's deterministic sharding (`LR_SPLIT_DEPTH=D`, `LR_SHARD=i/N`,
`LR_SHARD_INFO=1`) so shards 0..N-1 form an exact partition of the search tree.
Zero third-party dependencies; compatible with Python 3.9+ on macOS/Linux/Windows.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import sqlite3
import subprocess
import sys
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import parse_qs, urlparse

VALID_ENGINES: Tuple[str, ...] = ("lr-solver", "hybrid", "tree-pure")

DEFAULT_SOLVER_ENV: Dict[str, str] = {
    "LR_ORDERLY": "4",
    "LR_ORDERLY_LEAF": "1",
    "LR_WSHIFT": "1",
    "LR_COSET_WSHIFT": "1",
    "LR_BRANCH": "4",
    "LR_WGAIN": "4",
    "LR_WGAIN_ROUNDS": "9",
    "LR_WGAIN_MIN_REM": "2",
    "LR_WGAIN_PATTAB": "2",
    "LR_WGAIN_STEP": "1",
    "LR_HW": "0",
    "LR_CPU_STEAL": "1",
    "LR_GPU_CPU_STEAL": "1",
    "LR_DOM_LIFT": "1",
    "LR_GPU": "1",
    "LR_GPU_FLAGS": "1735124037",
    "LR_GPU_BATCH": "65536",
    "LR_GPU_STEPS": "1024",
}

# Sound S6 Track G presets from LonelyRunner/Sieve/BOUNDS.md
RUN_PRESETS: Dict[str, Dict[str, Any]] = {
    "k15": {
        "k": 15,
        "n": 14,
        "bound": 314.3662,
        "d_val": 360360,
        "chain": "2,3,5",
        "expect": "EMPTY",
        "p_min": 191,
        "split_depth": 3,
        "shard_map": "0:1,350:4,430:8,480:16",
    },
    "k16": {
        "k": 16,
        "n": 15,
        "bound": 375.3193,
        "d_val": 720720,
        "chain": "2,2,2,2",
        "expect": "EMPTY",
        "p_min": 191,
        "split_depth": 3,
        "shard_map": "0:1,330:4,420:8,490:16,540:32",
    },
}

# Base LCM values baseLcm(k - 1) and unobstructed PrimePowerGate suites from
# LonelyRunner/Sieve/PrimePowerGate.lean & ideas/RESULTS_pp_gates_k12_k21.md
BASE_LCM_BY_K: Dict[int, int] = {
    12: 27720,
    13: 360360,
    14: 360360,
    15: 360360,
    16: 720720,
    17: 12252240,
    18: 12252240,
    19: 232792560,
    20: 232792560,
    21: 232792560,
}

PP_GATE_SUITES: Dict[int, Dict[str, List[int]]] = {
    12: {"no7": [121], "q2_7c": [343, 121], "5c_7c": [125, 343, 121]},
    13: {"no7": [121, 169], "q2_7c": [343, 121, 169], "5c_7c": [125, 343, 121, 169]},
    14: {"no7": [121, 169], "q2_7c": [343, 121, 169], "5c_7c": [125, 343, 121, 169]},
    15: {"no7": [121, 169], "q2_7c": [343, 121, 169], "5c_7c": [125, 343, 121, 169]},
    16: {"no7": [121, 169], "q2_7c": [343, 121, 169], "5c_7c": [125, 343, 121, 169]},
    17: {"no7": [121, 169, 289], "q2_7c": [343, 121, 169, 289], "5c_7c": [125, 343, 121, 169, 289]},
    18: {
        "no7": [289, 512, 529, 625],
        "q2_7c": [289, 512, 529, 625],
        "5c_7c": [289, 512, 529, 625],
        "screened": [289, 512, 529, 625],
    },
    19: {
        "no7": [243, 361, 512, 529, 625],
        "q2_7c": [243, 361, 512, 529, 625],
        "5c_7c": [243, 361, 512, 529, 625],
        "screened": [243, 361, 512, 529, 625],
    },
    20: {
        "no7": [512, 361, 529, 625, 243],
        "q2_7c": [512, 361, 529, 625, 243, 343],
        "screened": [512, 361, 529, 625, 243, 343],
    },
    21: {
        "no7": [512, 529, 625, 729, 841],
        "q2_7c": [343, 512, 529, 625, 729, 841],
        "screened": [343, 512, 529, 625, 729, 841],
    },
}

# Recommended safe lift chains per (k, q^e) from ideas/RESULTS_pp_gates_k12_k21.md
# (k = 18..21 screened to remove obstructed/dominated powers and enforce valid lift chains).
PP_GATE_SAFE_CHAINS: Dict[int, Dict[int, str]] = {
    12: {125: "2,2,3", 343: "2,2,3", 121: "2,2,3"},
    13: {125: "13", 343: "13", 121: "13", 169: "2,2"},
    14: {125: "2,7", 343: "2,2,3", 121: "2,7", 169: "2,7"},
    15: {125: "2,2,3", 343: "3,5", 121: "3,5", 169: "3,5"},
    16: {125: "2,2,2,2", 343: "2,2,2,2", 121: "2,2,2,2", 169: "2,2,2,2"},
    17: {125: "17", 343: "17", 121: "17", 169: "17", 289: "2,2"},
    18: {289: "2,3,3", 512: "2,3,3", 529: "2,3,3", 625: "2,3,3"},
    19: {243: "3,2", 361: "2,2", 512: "2,2", 529: "2", 625: "5"},
    20: {512: "2,2", 361: "2,2,5", 529: "2,2,5", 625: "2,2", 243: "2,2,5", 343: "2,2,5"},
    21: {343: "3,5", 512: "3,7", 529: "3,7", 625: "3,7", 729: "3,7", 841: "3,7"},
}


def pp_gate_lean_theorem(k: int, suite: str) -> str:
    """Return the Lean theorem name in LonelyRunner/Sieve/PrimePowerGate.lean for (k, suite)."""
    if suite in ("q2_7c", "5c_7c") and 12 <= k <= 19:
        return f"LonelyRunner.log_speedProd_k{k}_of_ppGates_{suite}"
    if suite in ("q2_7c", "no7", "q2") and k in (20, 21):
        return f"LonelyRunner.log_speedProd_k{k}_of_ppGates_{suite}"
    if suite == "no7" and 12 <= k <= 19:
        return f"LonelyRunner.log_lcm_extraPrimePowersK{k}_no7_base"
    return "LonelyRunner.dvd_speedProd_of_no_extImproper_prime_pow"

SCHEMA_SQL = """
PRAGMA journal_mode = WAL;
PRAGMA synchronous = NORMAL;
PRAGMA busy_timeout = 30000;

CREATE TABLE IF NOT EXISTS runs (
    run_id TEXT PRIMARY KEY,
    k INTEGER NOT NULL,
    n INTEGER NOT NULL,
    bound REAL NOT NULL,
    d_val INTEGER NOT NULL,
    chain TEXT NOT NULL,
    expect TEXT NOT NULL,
    created_at REAL NOT NULL,
    notes TEXT DEFAULT '',
    pp_gates TEXT DEFAULT '',
    run_kind TEXT DEFAULT 'prime_sieve',
    engine TEXT NOT NULL DEFAULT 'lr-solver'
);

CREATE TABLE IF NOT EXISTS tasks (
    task_id INTEGER PRIMARY KEY AUTOINCREMENT,
    run_id TEXT NOT NULL,
    n INTEGER NOT NULL,
    p INTEGER NOT NULL,
    modulus_kind TEXT NOT NULL DEFAULT 'prime',
    engine TEXT NOT NULL DEFAULT 'lr-solver',
    chain TEXT NOT NULL,
    expect TEXT NOT NULL,
    split_depth INTEGER NOT NULL,
    shard_idx INTEGER NOT NULL,
    shard_total INTEGER NOT NULL,
    use_gpu INTEGER NOT NULL DEFAULT 1,
    priority INTEGER NOT NULL DEFAULT 0,
    env_json TEXT NOT NULL,
    status TEXT NOT NULL DEFAULT 'pending',
    worker_id TEXT,
    lease_token TEXT,
    leased_at REAL,
    heartbeat_at REAL,
    lease_ttl_s REAL NOT NULL DEFAULT 180.0,
    attempts INTEGER NOT NULL DEFAULT 0,
    max_attempts INTEGER NOT NULL DEFAULT 5,
    finished_at REAL,
    wall_s REAL,
    verdict TEXT,
    tight_only INTEGER,
    non_tight INTEGER,
    l1_covers INTEGER,
    l1_hash TEXT,
    lifts INTEGER,
    cover_nodes INTEGER,
    gpu_nodes INTEGER,
    work_items INTEGER,
    total_work_items INTEGER,
    binary_sha256 TEXT,
    git_sha TEXT,
    stdout_line TEXT,
    error_msg TEXT,
    UNIQUE(run_id, n, p, chain, split_depth, shard_idx, shard_total)
);

CREATE INDEX IF NOT EXISTS idx_tasks_claim
    ON tasks(status, priority DESC, p DESC, shard_idx ASC);

CREATE INDEX IF NOT EXISTS idx_tasks_run_p
    ON tasks(run_id, p, shard_idx);

CREATE TABLE IF NOT EXISTS workers (
    worker_id TEXT PRIMARY KEY,
    hostname TEXT,
    gpu_name TEXT,
    threads INTEGER,
    os_name TEXT,
    last_seen REAL,
    tasks_completed INTEGER NOT NULL DEFAULT 0,
    total_wall_s REAL NOT NULL DEFAULT 0.0
);
"""


def open_db(db_path: str) -> sqlite3.Connection:
    parent = os.path.dirname(os.path.abspath(db_path))
    if parent:
        os.makedirs(parent, exist_ok=True)
    conn = sqlite3.connect(db_path, timeout=30.0, check_same_thread=False)
    conn.row_factory = sqlite3.Row
    conn.executescript(SCHEMA_SQL)
    existing_run_cols = {r[1] for r in conn.execute("PRAGMA table_info(runs)").fetchall()}
    for col, typ in (
        ("pp_gates", "TEXT DEFAULT ''"),
        ("run_kind", "TEXT DEFAULT 'prime_sieve'"),
        ("engine", "TEXT NOT NULL DEFAULT 'lr-solver'"),
    ):
        if col not in existing_run_cols:
            conn.execute(f"ALTER TABLE runs ADD COLUMN {col} {typ}")
    existing_cols = {r[1] for r in conn.execute("PRAGMA table_info(tasks)").fetchall()}
    for col, typ in (
        ("l1_hash", "TEXT"),
        ("binary_sha256", "TEXT"),
        ("git_sha", "TEXT"),
        ("modulus_kind", "TEXT NOT NULL DEFAULT 'prime'"),
        ("engine", "TEXT NOT NULL DEFAULT 'lr-solver'"),
    ):
        if col not in existing_cols:
            conn.execute(f"ALTER TABLE tasks ADD COLUMN {col} {typ}")
    conn.commit()
    return conn


def is_prime(x: int) -> bool:
    if x < 2:
        return False
    if x % 2 == 0:
        return x == 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            return False
        d += 2
    return True


def parse_prime_power(m: int) -> Optional[Tuple[int, int]]:
    """Return (q, e) if m == q^e with q prime and e >= 2, else None."""
    if m < 4:
        return None
    d = 2
    while d * d <= m:
        if m % d == 0:
            q = d
            e = 0
            x = m
            while x % q == 0:
                x //= q
                e += 1
            return (q, e) if (x == 1 and e >= 2 and is_prime(q)) else None
        d = 3 if d == 2 else d + 2
    return None


def is_prime_power(m: int) -> bool:
    return parse_prime_power(m) is not None


def parse_shard_map(spec: str) -> List[Tuple[int, int]]:
    rules: List[Tuple[int, int]] = []
    for tok in spec.split(","):
        tok = tok.strip()
        if not tok:
            continue
        lo_s, n_s = tok.split(":")
        rules.append((int(lo_s), max(1, int(n_s))))
    rules.sort(key=lambda pair: pair[0])
    return rules or [(0, 1)]


def shards_for_prime(p: int, fixed_shards: Optional[int], rules: List[Tuple[int, int]]) -> int:
    if fixed_shards is not None:
        return max(1, fixed_shards)
    chosen = 1
    for lo, cnt in rules:
        if p >= lo:
            chosen = cnt
    return chosen


def pick_primes_via_wbounds(
    wbounds_bin: str,
    k: int,
    bound: float,
    d_val: int,
    p_min: int,
    exclude: List[int],
) -> List[int]:
    cmd = [
        wbounds_bin,
        "pick-primes",
        "--k", str(k),
        "--bound", f"{bound:.4f}",
        "--d", str(d_val),
        "--p-min", str(p_min),
    ]
    if exclude:
        cmd += ["--exclude", ",".join(str(x) for x in sorted(set(exclude)))]
    out = subprocess.check_output(cmd, text=True)
    if "verify_log_bound_cert_sub: PASS" not in out:
        raise RuntimeError(f"lr-wbounds verification failed:\n{out}")
    m = re.search(r"Primes:\s*\[([^\]]+)\]", out)
    if not m:
        raise RuntimeError(f"Could not parse Primes from lr-wbounds:\n{out}")
    return [int(x.strip()) for x in m.group(1).split(",") if x.strip()]


# Default per-run 1-box (8-vCPU Sailbox) wall-time ROI caps (hours) for tree-pure cherry runs by k,
# calibrated against Campaign E 5-PC Hybrid full-proof times & per-cherry GPU savings (~$0.16/box-hr).
# Overridable per run by including `max_1n_h=<hours>` in runs.notes.
TREE_PURE_DEFAULT_MAX_1N_HOURS: Dict[int, float] = {
    14: 0.1,
    15: 0.2,
    16: 0.25,
    17: 1.0,
    18: 6.0,
    19: 40.0,
    20: 250.0,
    21: 300.0,
}
TREE_PURE_PROBE_DONE_THRESH = 4
TREE_PURE_PROBE_MAX_CONCURRENT = 2


class FleetStore:
    def __init__(self, db_path: str) -> None:
        self.db_path = db_path
        self.conn = open_db(db_path)
        self.lock = threading.Lock()
        self._timeout_splits: Dict[Tuple[str, int, int], int] = {}
        self._wi1_timeouts: Dict[Tuple[str, int], int] = {}

    def close(self) -> None:
        with self.lock:
            self.conn.close()

    def enqueue_run(
        self,
        run_id: str,
        k: int,
        n: int,
        bound: float,
        d_val: int,
        chain: str,
        expect: str,
        primes: List[int],
        split_depth: int,
        fixed_shards: Optional[int],
        shard_rules: List[Tuple[int, int]],
        gpu_thresh: int,
        env_overrides: Dict[str, str],
        lease_ttl_s: float,
        max_attempts: int,
        priority_mode: str = "lpt",
        notes: str = "",
        pp_gates: Optional[List[int]] = None,
        pp_chains: Optional[Dict[int, str]] = None,
        semiprime_gates: Optional[List[int]] = None,
        run_kind: Optional[str] = None,
        engine: str = "lr-solver",
        use_gpu_opt: Optional[bool] = None,
    ) -> Tuple[int, int]:
        if engine not in VALID_ENGINES:
            raise ValueError(f"Unsupported engine={engine!r} (expected one of {VALID_ENGINES})")
        now = time.time()
        pp_list = list(pp_gates or [])
        pp_chain_map = dict(pp_chains or {})
        sp_list = list(semiprime_gates or [])
        for p in primes:
            if not is_prime(p):
                raise ValueError(f"Normal prime list contains non-prime modulus p={p}")
            if p <= k:
                raise ValueError(f"Normal prime p={p} must exceed k={k}")
        for m in pp_list:
            pp = parse_prime_power(m)
            if pp is None:
                raise ValueError(f"Prime-power gate m={m} is not a strict prime power q^e (q prime, e >= 2)")
            if m <= k:
                raise ValueError(f"Prime-power gate m={m} must exceed k={k} (already divides baseLcm)")
        for m in sp_list:
            if m < 15 or (m & 1) == 0 or is_prime(m):
                raise ValueError(f"Semiprime gate m={m} must be an odd squarefree semiprime p*q (p < q odd primes)")
            f = 3
            while f * f <= m and m % f != 0:
                f += 2
            q_fac = m // f
            if not (is_prime(f) and is_prime(q_fac) and f < q_fac):
                raise ValueError(f"Semiprime gate m={m} must be an odd squarefree semiprime p*q (p < q odd primes)")
        if not primes and not pp_list and not sp_list:
            raise ValueError("Nothing to enqueue: primes, pp_gates, and semiprime_gates are all empty")

        eff_run_kind = run_kind or (
            "semiprime_units"
            if (sp_list and not primes and not pp_list)
            else ("pp_gate" if (pp_list and not primes and not sp_list) else ("mixed" if (pp_list or sp_list) else "prime_sieve"))
        )
        pp_gates_str = ",".join(str(m) for m in pp_list)

        base_env = dict(DEFAULT_SOLVER_ENV) if engine == "lr-solver" else {}
        base_env.update(env_overrides)
        inserted = 0
        total = 0

        moduli_entries: List[Tuple[int, str, str]] = [(p, "prime", chain) for p in primes]
        for m in pp_list:
            m_chain = pp_chain_map.get(m) or PP_GATE_SAFE_CHAINS.get(k, {}).get(m) or chain
            moduli_entries.append((m, "prime_power", m_chain))
        for m in sp_list:
            m_chain = pp_chain_map.get(m) or chain
            moduli_entries.append((m, "semiprime_units", m_chain))

        with self.lock:
            self.conn.execute(
                """
                INSERT OR REPLACE INTO runs(
                    run_id, k, n, bound, d_val, chain, expect, created_at, notes, pp_gates, run_kind, engine
                )
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (run_id, k, n, bound, d_val, chain, expect, now, notes, pp_gates_str, eff_run_kind, engine),
            )
            for p, mod_kind, m_chain in moduli_entries:
                n_shards = shards_for_prime(p, fixed_shards, shard_rules)
                if engine == "lr-solver":
                    if use_gpu_opt is False or base_env.get("LR_GPU") == "0":
                        use_gpu = 0
                    else:
                        use_gpu = 1 if p >= gpu_thresh else 0
                elif engine == "hybrid":
                    if use_gpu_opt is False or base_env.get("LR_GPU") == "0":
                        use_gpu = 0
                    elif use_gpu_opt is True or base_env.get("LR_GPU", "0") not in ("", "0") or gpu_thresh > 0:
                        use_gpu = 1 if p >= gpu_thresh else 0
                    else:
                        use_gpu = 0
                else:
                    use_gpu = 0
                task_env = dict(base_env)
                if engine in ("lr-solver", "hybrid"):
                    task_env["LR_GPU"] = "1" if use_gpu else "0"
                env_json = json.dumps(task_env, sort_keys=True)
                if priority_mode == "lpt":
                    prio = p
                elif priority_mode == "asc":
                    prio = -p
                else:
                    prio = 0
                # Ensure O4 has split_depth >= 2, and large shard counts have enough root items
                eff_split = max(split_depth, 2) if engine == "lr-solver" else split_depth
                if engine == "lr-solver" and n_shards > 16 and eff_split < 3:
                    eff_split = 3
                existing_cfg = self.conn.execute(
                    """
                    SELECT DISTINCT chain, split_depth, shard_total
                      FROM tasks
                     WHERE run_id = ? AND p = ?
                    """,
                    (run_id, p),
                ).fetchall()
                for ex in existing_cfg:
                    if (ex["chain"], ex["split_depth"], ex["shard_total"]) != (m_chain, eff_split, n_shards):
                        raise ValueError(
                            f"Refusing to mix shard layouts for run={run_id} p={p}: "
                            f"existing=({ex['chain']}, d={ex['split_depth']}, N={ex['shard_total']}) vs "
                            f"new=({m_chain}, d={eff_split}, N={n_shards})"
                        )
                for si in range(n_shards):
                    total += 1
                    cur = self.conn.execute(
                        """
                        INSERT OR IGNORE INTO tasks(
                            run_id, n, p, modulus_kind, engine, chain, expect, split_depth, shard_idx, shard_total,
                            use_gpu, priority, env_json, status, lease_ttl_s, max_attempts
                        )
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'pending', ?, ?)
                        """,
                        (
                            run_id, n, p, mod_kind, engine, m_chain, expect, eff_split, si, n_shards,
                            use_gpu, prio, env_json, lease_ttl_s, max_attempts,
                        ),
                    )
                    if cur.rowcount > 0:
                        inserted += 1
            self.conn.commit()
        return inserted, total

    def _reap_expired_locked(self, now: float) -> int:
        # Requeue expired leases if attempts < max_attempts, else mark failed
        cur1 = self.conn.execute(
            """
            UPDATE tasks
               SET status = 'pending',
                   worker_id = NULL,
                   lease_token = NULL,
                   leased_at = NULL,
                   heartbeat_at = NULL,
                   error_msg = COALESCE(error_msg, '') || ' [lease expired]'
             WHERE status = 'leased'
               AND COALESCE(heartbeat_at, leased_at, 0) + lease_ttl_s < ?
               AND attempts < max_attempts
            """,
            (now,),
        )
        cur2 = self.conn.execute(
            """
            UPDATE tasks
               SET status = 'failed',
                   finished_at = ?,
                   error_msg = COALESCE(error_msg, '') || ' [lease expired: max_attempts reached]'
             WHERE status = 'leased'
               AND COALESCE(heartbeat_at, leased_at, 0) + lease_ttl_s < ?
               AND attempts >= max_attempts
            """,
            (now, now),
        )
        return (cur1.rowcount or 0) + (cur2.rowcount or 0)

    def _touch_worker_locked(
        self,
        worker_id: str,
        now: float,
        hostname: Optional[str] = None,
        gpu_name: Optional[str] = None,
        threads: Optional[int] = None,
        os_name: Optional[str] = None,
        add_done: int = 0,
        add_wall_s: float = 0.0,
    ) -> None:
        self.conn.execute(
            """
            INSERT INTO workers(worker_id, hostname, gpu_name, threads, os_name, last_seen, tasks_completed, total_wall_s)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(worker_id) DO UPDATE SET
                hostname = COALESCE(excluded.hostname, workers.hostname),
                gpu_name = COALESCE(excluded.gpu_name, workers.gpu_name),
                threads = COALESCE(excluded.threads, workers.threads),
                os_name = COALESCE(excluded.os_name, workers.os_name),
                last_seen = excluded.last_seen,
                tasks_completed = workers.tasks_completed + excluded.tasks_completed,
                total_wall_s = workers.total_wall_s + excluded.total_wall_s
            """,
            (worker_id, hostname, gpu_name, threads, os_name, now, add_done, add_wall_s),
        )

    def claim(
        self,
        worker_id: str,
        hostname: Optional[str] = None,
        gpu_name: Optional[str] = None,
        threads: Optional[int] = None,
        os_name: Optional[str] = None,
        run_id: Optional[str] = None,
        cpu_only: bool = False,
        engines: Optional[List[str]] = None,
        supports_wait: bool = False,
        supports_semiprime: bool = False,
    ) -> Optional[Dict[str, Any]]:
        now = time.time()
        with self.lock:
            self._reap_expired_locked(now)
            self._touch_worker_locked(worker_id, now, hostname, gpu_name, threads, os_name)
            clauses = ["status = 'pending'"]
            params: List[Any] = []
            if not supports_semiprime:
                clauses.append("modulus_kind != 'semiprime_units'")
            if run_id:
                clauses.append("run_id = ?")
                params.append(run_id)
            if cpu_only:
                clauses.append("use_gpu = 0")
            fleet_dir = os.path.dirname(os.path.abspath(__file__))
            bench_res_path = os.path.join(fleet_dir, ".gpu_bench_reserved")
            if os.path.exists(bench_res_path):
                try:
                    reserved = {
                        w.strip()
                        for w in open(bench_res_path, encoding="utf-8").read().replace(",", "\n").splitlines()
                        if w.strip()
                    }
                except OSError:
                    reserved = set()
                if worker_id in reserved:
                    self.conn.commit()
                    return None
            if not cpu_only and not str(worker_id).startswith("sail-") and os.path.exists(os.path.join(fleet_dir, ".gpu_no_tree_pure")):
                clauses.append("engine != 'tree-pure'")
            if engines is not None:
                eng_list = [str(e).strip() for e in engines if str(e).strip()]
                if not eng_list:
                    self.conn.commit()
                    return None
                placeholders = ",".join("?" for _ in eng_list)
                clauses.append(f"engine IN ({placeholders})")
                params.extend(eng_list)
            where_sql = " AND ".join(clauses)

            # Layer 3 (Probe-first gate, O(1) indexed): find any unprobed tree-pure (run_id, p)
            # that already has >=2 leased shards and <4 done shards, and exclude them cleanly.
            leased_tp = self.conn.execute(
                """
                SELECT run_id, p, COUNT(*) AS leased_cnt
                  FROM tasks
                 WHERE status = 'leased' AND engine = 'tree-pure'
                 GROUP BY run_id, p
                HAVING leased_cnt >= ?
                """,
                (TREE_PURE_PROBE_MAX_CONCURRENT,),
            ).fetchall()
            blocked_pairs: List[Tuple[str, int]] = []
            for lr in leased_tp:
                done_cnt = self.conn.execute(
                    "SELECT COUNT(*) FROM tasks WHERE run_id = ? AND p = ? AND status = 'done'",
                    (lr["run_id"], int(lr["p"])),
                ).fetchone()[0]
                if done_cnt < TREE_PURE_PROBE_DONE_THRESH:
                    blocked_pairs.append((str(lr["run_id"]), int(lr["p"])))

            gated_clauses = list(clauses)
            gated_params = list(params)
            for b_rid, b_p in blocked_pairs:
                gated_clauses.append("NOT (run_id = ? AND p = ?)")
                gated_params.extend([b_rid, b_p])
            gated_where = " AND ".join(gated_clauses)

            row = self.conn.execute(
                f"""
                SELECT * FROM tasks
                 WHERE {gated_where}
                 ORDER BY priority DESC, p DESC, shard_idx ASC
                 LIMIT 1
                """,
                gated_params,
            ).fetchone()
            if row is None and blocked_pairs:
                # Pending tasks exist only in probe-gated runs
                any_pending = self.conn.execute(
                    f"""
                    SELECT * FROM tasks
                     WHERE {where_sql}
                     ORDER BY priority DESC, p DESC, shard_idx ASC
                     LIMIT 1
                    """,
                    params,
                ).fetchone()
                if any_pending is None:
                    self.conn.commit()
                    return None
                if supports_wait:
                    self.conn.commit()
                    return {"_wait": True, "retry_after_s": 30}
                row = any_pending
            elif row is None:
                self.conn.commit()
                return None

            token = uuid.uuid4().hex
            self.conn.execute(
                """
                UPDATE tasks
                   SET status = 'leased',
                       worker_id = ?,
                       lease_token = ?,
                       leased_at = ?,
                       heartbeat_at = ?,
                       attempts = attempts + 1
                 WHERE task_id = ?
                """,
                (worker_id, token, now, now, row["task_id"]),
            )
            self.conn.commit()
            return {
                "task_id": row["task_id"],
                "run_id": row["run_id"],
                "n": row["n"],
                "p": row["p"],
                "modulus_kind": row["modulus_kind"] if "modulus_kind" in row.keys() else "prime",
                "engine": row["engine"] if "engine" in row.keys() and row["engine"] else "lr-solver",
                "chain": row["chain"],
                "expect": row["expect"],
                "split_depth": row["split_depth"],
                "shard_idx": row["shard_idx"],
                "shard_total": row["shard_total"],
                "use_gpu": bool(row["use_gpu"]),
                "env": json.loads(row["env_json"]),
                "lease_token": token,
                "lease_ttl_s": row["lease_ttl_s"],
                "attempt": row["attempts"] + 1,
            }

    def heartbeat(self, task_id: int, lease_token: str, worker_id: str) -> bool:
        now = time.time()
        with self.lock:
            self._touch_worker_locked(worker_id, now)
            cur = self.conn.execute(
                """
                UPDATE tasks
                   SET heartbeat_at = ?
                 WHERE task_id = ? AND lease_token = ? AND status = 'leased'
                """,
                (now, task_id, lease_token),
            )
            if (cur.rowcount or 0) > 0:
                self.conn.commit()
                return True
            if lease_token and worker_id:
                adopt = self.conn.execute(
                    """
                    UPDATE tasks
                       SET status = 'leased',
                           worker_id = ?,
                           lease_token = ?,
                           leased_at = ?,
                           heartbeat_at = ?
                     WHERE task_id = ? AND status = 'pending' AND lease_token IS NULL
                    """,
                    (worker_id, lease_token, now, now, task_id),
                )
                if (adopt.rowcount or 0) > 0:
                    self.conn.commit()
                    print(
                        f"[fleet-server] ADOPT heartbeat worker={worker_id} task={task_id} lease_token={lease_token}",
                        flush=True,
                    )
                    return True
            self.conn.commit()
            return False

    @staticmethod
    def _parse_timeout_work_items(err_msg: str) -> Tuple[Optional[int], Optional[int]]:
        wi: Optional[int] = None
        twi: Optional[int] = None
        m_wi = re.search(r'"work_items"\s*:\s*(\d+)', err_msg)
        if m_wi:
            wi = int(m_wi.group(1))
        m_twi = re.search(r'"total_work_items"\s*:\s*(\d+)', err_msg)
        if m_twi:
            twi = int(m_twi.group(1))
        return wi, twi

    def _split_row_locked(self, row: sqlite3.Row, factor: int, target_status: str = "pending") -> int:
        old_idx = int(row["shard_idx"])
        old_total = int(row["shard_total"])
        new_total = old_total * factor
        mod_kind = row["modulus_kind"] if "modulus_kind" in row.keys() and row["modulus_kind"] else "prime"
        engine = row["engine"] if "engine" in row.keys() and row["engine"] else "lr-solver"
        inserted = 0
        for j in range(factor):
            child_idx = old_idx + j * old_total
            cur = self.conn.execute(
                """
                INSERT OR IGNORE INTO tasks
                    (run_id, n, p, modulus_kind, engine, chain, expect, split_depth,
                     shard_idx, shard_total, use_gpu, priority, env_json,
                     status, lease_ttl_s, attempts, max_attempts)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, ?)
                """,
                (
                    row["run_id"],
                    int(row["n"]),
                    int(row["p"]),
                    mod_kind,
                    engine,
                    row["chain"],
                    row["expect"],
                    int(row["split_depth"]),
                    child_idx,
                    new_total,
                    int(row["use_gpu"]),
                    int(row["priority"]),
                    row["env_json"],
                    target_status,
                    float(row["lease_ttl_s"]),
                    int(row["max_attempts"]),
                ),
            )
            inserted += cur.rowcount or 0
        self.conn.execute("DELETE FROM tasks WHERE task_id = ?", (int(row["task_id"]),))
        return inserted

    def split_run_shards(
        self,
        run_id: str,
        factor: int,
        *,
        include_paused: bool = True,
        include_failed: bool = True,
        target_status: Optional[str] = None,
    ) -> Tuple[int, int]:
        """Exact stride-split of non-done, non-leased tree-pure shards in a run by `factor`."""
        if factor < 2 or factor > 64:
            raise ValueError(f"factor must be between 2 and 64 (got {factor})")
        statuses = ["pending"]
        if include_paused:
            statuses.append("paused")
        if include_failed:
            statuses.append("failed")
        placeholders = ",".join("?" for _ in statuses)
        with self.lock:
            rows = self.conn.execute(
                f"SELECT * FROM tasks WHERE run_id = ? AND status IN ({placeholders}) ORDER BY task_id",
                (run_id, *statuses),
            ).fetchall()
            n_src = 0
            n_dst = 0
            for r in rows:
                eng = r["engine"] if "engine" in r.keys() and r["engine"] else "lr-solver"
                if eng != "tree-pure":
                    continue
                if int(r["shard_total"]) * factor > 262144:
                    continue
                dst_st = target_status if target_status else (
                    "paused" if r["status"] == "paused" else "pending"
                )
                n_dst += self._split_row_locked(r, factor, target_status=dst_st)
                n_src += 1
            self.conn.commit()
            return n_src, n_dst

    def _append_run_note_locked(self, run_id: str, tag: str) -> None:
        r = self.conn.execute("SELECT notes FROM runs WHERE run_id = ?", (run_id,)).fetchone()
        if r is None:
            return
        cur_notes = str(r["notes"] or "")
        if tag in cur_notes:
            return
        new_notes = f"{cur_notes} | {tag}".strip(" |")
        self.conn.execute("UPDATE runs SET notes = ? WHERE run_id = ?", (new_notes, run_id))

    def _get_tree_pure_roi_cap_s_locked(self, run_id: str, k_val: int) -> float:
        r = self.conn.execute("SELECT notes FROM runs WHERE run_id = ?", (run_id,)).fetchone()
        if r is not None and r["notes"]:
            m = re.search(r"max_1n_h\s*=\s*([0-9]+(?:\.[0-9]+)?)", str(r["notes"]))
            if m:
                return float(m.group(1)) * 3600.0
        default_h = TREE_PURE_DEFAULT_MAX_1N_HOURS.get(int(k_val), 2000.0 if int(k_val) > 21 else 1.0)
        return default_h * 3600.0

    def _check_tree_pure_roi_locked(self, run_id: str, p_val: int, k_val: int) -> Optional[str]:
        """Layer 1: Auto-pause tree-pure (run_id, p) if projected 1-box wall time exceeds ROI cap."""
        agg = self.conn.execute(
            """
            SELECT COUNT(*) AS tot,
                   SUM(CASE WHEN status = 'done' THEN 1 ELSE 0 END) AS done_cnt,
                   SUM(CASE WHEN status = 'pending' THEN 1 ELSE 0 END) AS pend_cnt,
                   SUM(CASE WHEN status = 'done' THEN COALESCE(wall_s, 0.0) ELSE 0.0 END) AS sum_wall,
                   SUM(CASE WHEN status = 'done' THEN COALESCE(work_items, 0) ELSE 0 END) AS sum_wi,
                   MAX(CASE WHEN status = 'done' THEN COALESCE(total_work_items, 0) ELSE 0 END) AS max_twi
              FROM tasks
             WHERE run_id = ? AND p = ? AND engine = 'tree-pure'
            """,
            (run_id, p_val),
        ).fetchone()
        if agg is None:
            return None
        pend_cnt = int(agg["pend_cnt"] or 0)
        if pend_cnt <= 0:
            return None
        done_cnt = int(agg["done_cnt"] or 0)
        sum_wall = float(agg["sum_wall"] or 0.0)
        cap_s = self._get_tree_pure_roi_cap_s_locked(run_id, k_val)
        if cap_s <= 0:
            return None

        proj_s: Optional[float] = None
        if done_cnt >= 8:
            sum_wi = int(agg["sum_wi"] or 0)
            max_twi = int(agg["max_twi"] or 0)
            tot = int(agg["tot"] or 0)
            if sum_wi > 0 and max_twi > 0:
                proj_s = max(sum_wall, (sum_wall / float(sum_wi)) * float(max_twi))
            elif tot > 0:
                proj_s = max(sum_wall, (sum_wall / float(done_cnt)) * float(tot))
            safety = 1.25 if done_cnt < 32 else 1.0
            if proj_s is not None and proj_s > cap_s * safety:
                cur = self.conn.execute(
                    "UPDATE tasks SET status = 'paused' WHERE run_id = ? AND p = ? AND status = 'pending'",
                    (run_id, p_val),
                )
                reason = f"[AUTO-PAUSED ROI: proj={proj_s / 3600.0:.1f}h > cap={cap_s / 3600.0:.1f}h at done={done_cnt}]"
                self._append_run_note_locked(run_id, reason)
                print(
                    f"[fleet-server] AUTO_PAUSE_ROI run={run_id} p={p_val} paused={cur.rowcount} "
                    f"proj={proj_s / 3600.0:.1f}h cap={cap_s / 3600.0:.1f}h done={done_cnt}",
                    flush=True,
                )
                return reason
        elif sum_wall > cap_s * 1.1:
            cur = self.conn.execute(
                "UPDATE tasks SET status = 'paused' WHERE run_id = ? AND p = ? AND status = 'pending'",
                (run_id, p_val),
            )
            reason = f"[AUTO-PAUSED ROI: spent={sum_wall / 3600.0:.1f}h > cap={cap_s / 3600.0:.1f}h at done={done_cnt}]"
            self._append_run_note_locked(run_id, reason)
            print(
                f"[fleet-server] AUTO_PAUSE_ROI run={run_id} p={p_val} paused={cur.rowcount} "
                f"spent={sum_wall / 3600.0:.1f}h cap={cap_s / 3600.0:.1f}h done={done_cnt}",
                flush=True,
            )
            return reason
        return None

    def complete(self, payload: Dict[str, Any]) -> Tuple[bool, str]:
        now = time.time()
        task_id = int(payload["task_id"])
        lease_token = str(payload["lease_token"])
        worker_id = str(payload.get("worker_id", "unknown"))
        ok = bool(payload.get("ok", False))
        wall_s = float(payload.get("wall_s", 0.0))

        with self.lock:
            row = self.conn.execute(
                "SELECT * FROM tasks WHERE task_id = ?",
                (task_id,),
            ).fetchone()
            if row is None:
                return False, "task_id not found"
            adopted = False
            if row["status"] != "leased" or row["lease_token"] != lease_token:
                if ok and row["status"] == "pending" and row["lease_token"] is None and lease_token:
                    adopted = True
                else:
                    return False, "stale or mismatched lease_token"

            if ok:
                verdict = str(payload.get("verdict", "UNKNOWN"))
                if adopted:
                    cur = self.conn.execute(
                        """
                        UPDATE tasks
                           SET status = 'done',
                               worker_id = ?,
                               lease_token = ?,
                               leased_at = COALESCE(leased_at, ?),
                               heartbeat_at = ?,
                               finished_at = ?,
                               wall_s = ?,
                               verdict = ?,
                               tight_only = ?,
                               non_tight = ?,
                               l1_covers = ?,
                               l1_hash = ?,
                               lifts = ?,
                               cover_nodes = ?,
                               gpu_nodes = ?,
                               work_items = ?,
                               total_work_items = ?,
                               binary_sha256 = ?,
                               git_sha = ?,
                               stdout_line = ?,
                               error_msg = NULL
                         WHERE task_id = ? AND status = 'pending' AND lease_token IS NULL
                        """,
                        (
                            worker_id,
                            lease_token,
                            max(0.0, now - wall_s),
                            now,
                            now,
                            wall_s,
                            verdict,
                            payload.get("tight_only"),
                            payload.get("non_tight"),
                            payload.get("l1_covers"),
                            payload.get("l1_hash"),
                            payload.get("lifts"),
                            payload.get("cover_nodes"),
                            payload.get("gpu_nodes"),
                            payload.get("work_items"),
                            payload.get("total_work_items"),
                            payload.get("binary_sha256"),
                            payload.get("git_sha"),
                            payload.get("stdout_line"),
                            task_id,
                        ),
                    )
                    if (cur.rowcount or 0) == 0:
                        return False, "stale or mismatched lease_token"
                    print(
                        f"[fleet-server] ADOPT complete worker={worker_id} task={task_id} "
                        f"verdict={verdict} lease_token={lease_token}",
                        flush=True,
                    )
                else:
                    self.conn.execute(
                        """
                        UPDATE tasks
                           SET status = 'done',
                               finished_at = ?,
                               wall_s = ?,
                               verdict = ?,
                               tight_only = ?,
                               non_tight = ?,
                               l1_covers = ?,
                               l1_hash = ?,
                               lifts = ?,
                               cover_nodes = ?,
                               gpu_nodes = ?,
                               work_items = ?,
                               total_work_items = ?,
                               binary_sha256 = ?,
                               git_sha = ?,
                               stdout_line = ?,
                               error_msg = NULL
                         WHERE task_id = ? AND lease_token = ?
                        """,
                        (
                            now,
                            wall_s,
                            verdict,
                            payload.get("tight_only"),
                            payload.get("non_tight"),
                            payload.get("l1_covers"),
                            payload.get("l1_hash"),
                            payload.get("lifts"),
                            payload.get("cover_nodes"),
                            payload.get("gpu_nodes"),
                            payload.get("work_items"),
                            payload.get("total_work_items"),
                            payload.get("binary_sha256"),
                            payload.get("git_sha"),
                            payload.get("stdout_line"),
                            task_id,
                            lease_token,
                        ),
                    )
                self._touch_worker_locked(worker_id, now, add_done=1, add_wall_s=wall_s)
                row_engine = row["engine"] if "engine" in row.keys() and row["engine"] else "lr-solver"
                if row_engine == "tree-pure":
                    self._check_tree_pure_roi_locked(str(row["run_id"]), int(row["p"]), int(row["n"]) + 1)
                self.conn.commit()
                return True, "recorded done (adopted)" if adopted else "recorded done"
            else:
                err_msg = str(payload.get("error_msg", "worker reported error"))[:2000]
                is_timeout = ("verdict=TIMEOUT" in err_msg) or ("hard timeout" in err_msg)
                row_engine = row["engine"] if "engine" in row.keys() and row["engine"] else "lr-solver"
                if is_timeout and row_engine == "tree-pure":
                    wi, twi = self._parse_timeout_work_items(err_msg)
                    if wi is None and payload.get("work_items") is not None:
                        wi = int(payload["work_items"])
                    if twi is None and payload.get("total_work_items") is not None:
                        twi = int(payload["total_work_items"])
                    old_total = int(row["shard_total"])
                    if wi is not None and wi <= 1:
                        factor = 0
                    elif wi is not None:
                        capped = min(32, wi)
                        factor = 1 << (capped.bit_length() - 1)
                    else:
                        factor = 32
                    if (
                        factor >= 2
                        and old_total * factor <= 262144
                        and (twi is None or old_total < twi)
                    ):
                        new_total = old_total * factor
                        self._split_row_locked(row, factor, target_status="pending")
                        key = (str(row["run_id"]), int(row["p"]), old_total)
                        self._timeout_splits[key] = self._timeout_splits.get(key, 0) + 1
                        print(
                            f"[fleet-server] AUTO_SPLIT task={task_id} run={row['run_id']} p={row['p']} "
                            f"shard={row['shard_idx']}/{old_total} -> {factor}x (total={new_total}, wi={wi})",
                            flush=True,
                        )
                        bulk_n = 0
                        if self._timeout_splits[key] >= 1:
                            done_at_t = self.conn.execute(
                                "SELECT COUNT(*) FROM tasks WHERE run_id = ? AND p = ? AND shard_total = ? AND status = 'done'",
                                (row["run_id"], int(row["p"]), old_total),
                            ).fetchone()[0]
                            if done_at_t == 0:
                                pend_rows = self.conn.execute(
                                    "SELECT * FROM tasks WHERE run_id = ? AND p = ? AND shard_total = ? AND status = 'pending'",
                                    (row["run_id"], int(row["p"]), old_total),
                                ).fetchall()
                                for pr in pend_rows:
                                    self._split_row_locked(pr, factor, target_status="pending")
                                bulk_n = len(pend_rows)
                                if bulk_n > 0:
                                    print(
                                        f"[fleet-server] BULK_SPLIT run={row['run_id']} p={row['p']} "
                                        f"{old_total} -> {new_total} ({bulk_n} pending -> {bulk_n * factor} sub-shards "
                                        f"after 1st TIMEOUT with 0 done)",
                                        flush=True,
                                    )
                        self._touch_worker_locked(worker_id, now)
                        self.conn.commit()
                        return (
                            True,
                            f"auto-split {row['shard_idx']}/{old_total} -> {factor}x (total={new_total}, bulk={bulk_n})",
                        )
                    elif wi is not None and wi <= 1:
                        # Layer 2: Unsplittable single L1 item hit 60m TIMEOUT — pause it immediately
                        # instead of retrying 3x, and auto-pause the whole run after 3 such items.
                        self.conn.execute(
                            """
                            UPDATE tasks
                               SET status = 'paused',
                                   worker_id = NULL,
                                   lease_token = NULL,
                                   leased_at = NULL,
                                   heartbeat_at = NULL,
                                   finished_at = ?,
                                   wall_s = ?,
                                   verdict = 'TIMEOUT',
                                   error_msg = ?
                             WHERE task_id = ? AND lease_token = ?
                            """,
                            (now, wall_s, f"needs LR_E1_SHARD (wi=1 timeout): {err_msg}"[:2000], task_id, lease_token),
                        )
                        wkey = (str(row["run_id"]), int(row["p"]))
                        self._wi1_timeouts[wkey] = self._wi1_timeouts.get(wkey, 0) + 1
                        wcnt = self._wi1_timeouts[wkey]
                        print(
                            f"[fleet-server] PAUSE_WI1 task={task_id} run={row['run_id']} p={row['p']} "
                            f"shard={row['shard_idx']}/{old_total} (wi=1 timeout #{wcnt}; needs LR_E1_SHARD)",
                            flush=True,
                        )
                        run_paused = 0
                        if wcnt >= 3:
                            pcur = self.conn.execute(
                                "UPDATE tasks SET status = 'paused' WHERE run_id = ? AND p = ? AND status = 'pending'",
                                (row["run_id"], int(row["p"])),
                            )
                            run_paused = pcur.rowcount or 0
                            self._append_run_note_locked(
                                str(row["run_id"]),
                                f"[AUTO-PAUSED WI1: {wcnt} single-item 60m timeouts]",
                            )
                            print(
                                f"[fleet-server] AUTO_PAUSE_WI1 run={row['run_id']} p={row['p']} "
                                f"paused={run_paused} pending shards after {wcnt} single-item timeouts",
                                flush=True,
                            )
                        self._touch_worker_locked(worker_id, now)
                        self.conn.commit()
                        return True, f"paused wi=1 timeout (count={wcnt}, run_paused={run_paused})"
                if row["attempts"] < row["max_attempts"]:
                    self.conn.execute(
                        """
                        UPDATE tasks
                           SET status = 'pending',
                               worker_id = NULL,
                               lease_token = NULL,
                               leased_at = NULL,
                               heartbeat_at = NULL,
                               error_msg = ?
                         WHERE task_id = ? AND lease_token = ?
                        """,
                        (err_msg, task_id, lease_token),
                    )
                    self._touch_worker_locked(worker_id, now)
                    self.conn.commit()
                    return True, "requeued after error"
                else:
                    self.conn.execute(
                        """
                        UPDATE tasks
                           SET status = 'failed',
                               finished_at = ?,
                               wall_s = ?,
                               verdict = 'ERROR',
                               error_msg = ?
                         WHERE task_id = ? AND lease_token = ?
                        """,
                        (now, wall_s, err_msg, task_id, lease_token),
                    )
                    self._touch_worker_locked(worker_id, now)
                    self.conn.commit()
                    return True, "marked failed (max_attempts reached)"

    def requeue_failed(self, run_id: Optional[str] = None, include_leased: bool = False) -> int:
        statuses = ("failed", "leased") if include_leased else ("failed",)
        placeholders = ",".join("?" for _ in statuses)
        with self.lock:
            if run_id:
                cur = self.conn.execute(
                    f"""
                    UPDATE tasks
                       SET status = 'pending',
                           worker_id = NULL,
                           lease_token = NULL,
                           leased_at = NULL,
                           heartbeat_at = NULL,
                           attempts = 0,
                           error_msg = NULL
                     WHERE status IN ({placeholders}) AND run_id = ?
                    """,
                    (*statuses, run_id),
                )
            else:
                cur = self.conn.execute(
                    f"""
                    UPDATE tasks
                       SET status = 'pending',
                           worker_id = NULL,
                           lease_token = NULL,
                           leased_at = NULL,
                           heartbeat_at = NULL,
                           attempts = 0,
                           error_msg = NULL
                     WHERE status IN ({placeholders})
                    """,
                    statuses,
                )
            self.conn.commit()
            return cur.rowcount or 0

    def get_status(self, run_id: Optional[str] = None) -> Dict[str, Any]:
        now = time.time()
        with self.lock:
            self._reap_expired_locked(now)
            self.conn.commit()
            runs_q = "SELECT * FROM runs" + (" WHERE run_id = ?" if run_id else "") + " ORDER BY created_at"
            runs_rows = self.conn.execute(runs_q, (run_id,) if run_id else ()).fetchall()
            runs_out = []
            for r in runs_rows:
                rid = r["run_id"]
                counts = {
                    row["status"]: row["c"]
                    for row in self.conn.execute(
                        "SELECT status, COUNT(*) AS c FROM tasks WHERE run_id = ? GROUP BY status",
                        (rid,),
                    )
                }
                agg = self.conn.execute(
                    """
                    SELECT COUNT(DISTINCT p) AS total_primes,
                           SUM(COALESCE(wall_s, 0.0)) AS sum_wall_s,
                           SUM(COALESCE(l1_covers, 0)) AS sum_l1,
                           SUM(COALESCE(lifts, 0)) AS sum_lifts,
                           SUM(CASE WHEN status='done' AND verdict='SURVIVOR' AND (expect='EMPTY' OR COALESCE(non_tight, 1) > 0) THEN 1 ELSE 0 END) AS bad_surv
                      FROM tasks WHERE run_id = ?
                    """,
                    (rid,),
                ).fetchone()
                done_primes = self.conn.execute(
                    """
                    SELECT COUNT(*) AS c FROM (
                        SELECT p
                          FROM tasks
                         WHERE run_id = ?
                         GROUP BY p
                        HAVING COUNT(*) = SUM(CASE WHEN status = 'done' THEN 1 ELSE 0 END)
                    )
                    """,
                    (rid,),
                ).fetchone()["c"]
                runs_out.append({
                    "run_id": rid,
                    "k": r["k"],
                    "n": r["n"],
                    "bound": r["bound"],
                    "d_val": r["d_val"],
                    "chain": r["chain"],
                    "expect": r["expect"],
                    "engine": r["engine"] if "engine" in r.keys() and r["engine"] else "lr-solver",
                    "primes_done": done_primes,
                    "primes_total": agg["total_primes"],
                    "pending": counts.get("pending", 0),
                    "leased": counts.get("leased", 0),
                    "done": counts.get("done", 0),
                    "failed": counts.get("failed", 0),
                    "bad_survivors": agg["bad_surv"] or 0,
                    "sum_wall_s": round(agg["sum_wall_s"] or 0.0, 2),
                    "sum_l1_covers": agg["sum_l1"] or 0,
                    "sum_lifts": agg["sum_lifts"] or 0,
                })
            workers_out = [
                {
                    "worker_id": w["worker_id"],
                    "hostname": w["hostname"],
                    "gpu_name": w["gpu_name"],
                    "threads": w["threads"],
                    "os_name": w["os_name"],
                    "age_s": round(now - (w["last_seen"] or now), 1),
                    "tasks_completed": w["tasks_completed"],
                    "total_wall_s": round(w["total_wall_s"], 1),
                }
                for w in self.conn.execute("SELECT * FROM workers ORDER BY worker_id")
            ]
        return {"now": now, "runs": runs_out, "workers": workers_out}


def make_handler(store: FleetStore, auth_token: Optional[str]):
    class Handler(BaseHTTPRequestHandler):
        def log_message(self, fmt: str, *args: Any) -> None:
            sys.stderr.write(f"[fleet-server] {self.address_string()} - {fmt % args}\n")

        def _send_json(self, code: int, obj: Dict[str, Any]) -> None:
            body = json.dumps(obj).encode("utf-8")
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def _check_auth(self) -> bool:
            if not auth_token:
                return True
            hdr = self.headers.get("Authorization", "")
            if hdr == f"Bearer {auth_token}":
                return True
            self._send_json(401, {"error": "unauthorized"})
            return False

        def _read_json(self) -> Optional[Dict[str, Any]]:
            length = int(self.headers.get("Content-Length", "0"))
            raw = self.rfile.read(length) if length > 0 else b"{}"
            try:
                return json.loads(raw.decode("utf-8"))
            except Exception as exc:
                self._send_json(400, {"error": f"invalid JSON: {exc}"})
                return None

        def do_GET(self) -> None:
            if not self._check_auth():
                return
            parsed = urlparse(self.path)
            if parsed.path == "/health":
                self._send_json(200, {"ok": True, "now": time.time()})
            elif parsed.path == "/status":
                qs = parse_qs(parsed.query)
                rid = qs.get("run_id", [None])[0]
                self._send_json(200, store.get_status(rid))
            else:
                self._send_json(404, {"error": "not found"})

        def do_POST(self) -> None:
            if not self._check_auth():
                return
            parsed = urlparse(self.path)
            data = self._read_json()
            if data is None:
                return
            if parsed.path == "/claim":
                raw_engines = data.get("engines")
                engines_arg: Optional[List[str]] = None
                if raw_engines is not None:
                    if isinstance(raw_engines, str):
                        engines_arg = [e.strip() for e in raw_engines.split(",") if e.strip()]
                    elif isinstance(raw_engines, list):
                        engines_arg = [str(e).strip() for e in raw_engines if str(e).strip()]
                    else:
                        self._send_json(
                            400,
                            {"error": "engines must be a list of strings or comma-separated string"},
                        )
                        return
                raw_cpu_only = data.get("cpu_only", False)
                if isinstance(raw_cpu_only, str):
                    cpu_only_arg = raw_cpu_only.strip().lower() in ("1", "true", "yes")
                else:
                    cpu_only_arg = bool(raw_cpu_only)
                worker_id_arg = str(data.get("worker_id", "unknown"))
                task = store.claim(
                    worker_id=worker_id_arg,
                    hostname=data.get("hostname"),
                    gpu_name=data.get("gpu_name"),
                    threads=data.get("threads"),
                    os_name=data.get("os_name"),
                    run_id=data.get("run_id"),
                    cpu_only=cpu_only_arg,
                    engines=engines_arg,
                    supports_wait=bool(data.get("supports_wait", False)),
                    supports_semiprime=bool(data.get("supports_semiprime", False)),
                )
                if isinstance(task, dict) and task.get("_wait"):
                    self._send_json(200, {"task": None, "retry_after_s": int(task.get("retry_after_s", 30))})
                else:
                    if task is not None:
                        print(
                            f"[fleet-server] CLAIM worker={worker_id_arg} task={task['task_id']} "
                            f"run={task['run_id']} p={task['p']} shard={task['shard_idx']}/{task['shard_total']} "
                            f"lease_token={task['lease_token']}",
                            flush=True,
                        )
                    self._send_json(200, {"task": task})
            elif parsed.path == "/heartbeat":
                ok = store.heartbeat(
                    task_id=int(data["task_id"]),
                    lease_token=str(data["lease_token"]),
                    worker_id=str(data.get("worker_id", "unknown")),
                )
                self._send_json(200 if ok else 409, {"ok": ok})
            elif parsed.path == "/complete":
                ok, msg = store.complete(data)
                self._send_json(200 if ok else 409, {"ok": ok, "msg": msg})
            else:
                self._send_json(404, {"error": "not found"})

    return Handler


def print_status(st: Dict[str, Any]) -> None:
    print("=== Fleet Queue Status ===")
    for r in st["runs"]:
        tot = r["pending"] + r["leased"] + r["done"] + r["failed"]
        pct = (100.0 * r["done"] / tot) if tot else 100.0
        eng_tag = f" engine={r['engine']}" if r.get("engine", "lr-solver") != "lr-solver" else ""
        print(
            f"  run={r['run_id']} k={r['k']} (n={r['n']}){eng_tag} chain=[{r['chain']}] expect={r['expect']} "
            f"| primes {r['primes_done']}/{r['primes_total']} "
            f"| shards {r['done']}/{tot} ({pct:.1f}%) "
            f"[pend={r['pending']} leased={r['leased']} fail={r['failed']} bad_surv={r['bad_survivors']}] "
            f"| gpu_wall={r['sum_wall_s']:.1f}s l1={r['sum_l1_covers']} lifts={r['sum_lifts']}"
        )
    if st["workers"]:
        print("  Workers:")
        for w in st["workers"]:
            print(
                f"    {w['worker_id']} ({w['hostname']}, {w['os_name']}, {w['gpu_name']}, {w['threads']}T): "
                f"done={w['tasks_completed']} wall={w['total_wall_s']:.1f}s last_seen={w['age_s']:.1f}s ago"
            )


def main() -> None:
    ap = argparse.ArgumentParser(description="SQLite + HTTP sharded work queue for lr-solver")
    ap.add_argument("--db", default="tools/fleet/fleet.db", help="SQLite database path")
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_enq = sub.add_parser("enqueue", help="Enqueue primes as sharded tasks")
    p_enq.add_argument("--run-id", required=True)
    p_enq.add_argument("--preset", choices=sorted(RUN_PRESETS.keys()))
    p_enq.add_argument("--k", type=int)
    p_enq.add_argument("--n", type=int)
    p_enq.add_argument("--bound", type=float)
    p_enq.add_argument("--d", type=int, dest="d_val")
    p_enq.add_argument("--chain")
    p_enq.add_argument("--expect", choices=["EMPTY", "TIGHT"])
    p_enq.add_argument("--primes", help="Comma-separated primes OR range lo..hi")
    p_enq.add_argument(
        "--pp-gates",
        default="",
        help="Comma-separated prime-power gate moduli q^e (q prime, e >= 2), e.g. 121,169,343",
    )
    p_enq.add_argument(
        "--semiprime-gates",
        default="",
        help="Comma-separated odd squarefree semiprime moduli p*q for --units-only disjunction gates, e.g. 667,713",
    )
    p_enq.add_argument(
        "--pp-suite",
        choices=["no7", "q2_7c", "5c_7c"],
        default=None,
        help="Standard unobstructed PrimePowerGate suite for k=12..21 (LonelyRunner/Sieve/PrimePowerGate.lean)",
    )
    p_enq.add_argument(
        "--pp-chains",
        default="",
        help='Optional per-gate chain overrides, e.g. "121:2,2,3;169:2,2"',
    )
    p_enq.add_argument("--p-min", type=int, help="Use lr-wbounds pick-primes starting at p-min")
    p_enq.add_argument("--exclude", default="", help="Comma-separated primes to exclude")
    p_enq.add_argument("--wbounds", default="tools/wbounds/target/release/lr-wbounds")
    p_enq.add_argument("--split-depth", type=int)
    p_enq.add_argument("--shards", type=int, help="Fixed shard count N for every prime")
    p_enq.add_argument("--shard-map", help='Adaptive shards by prime threshold, e.g. "0:1,350:4,450:8"')
    p_enq.add_argument("--gpu-thresh", type=int, default=0, help="Min p to enable LR_GPU=1 for lr-solver/hybrid (default 0 = always when GPU enabled)")
    gpu_grp = p_enq.add_mutually_exclusive_group()
    gpu_grp.add_argument("--gpu", dest="gpu", action="store_true", default=None, help="Enable GPU (LR_GPU=1) for lr-solver/hybrid tasks")
    gpu_grp.add_argument("--no-gpu", dest="gpu", action="store_false", help="Disable GPU (LR_GPU=0) for all tasks")
    p_enq.add_argument("--lease-ttl-s", type=float, default=180.0)
    p_enq.add_argument("--max-attempts", type=int, default=5)
    p_enq.add_argument("--priority-mode", choices=["lpt", "asc", "flat"], default="lpt")
    p_enq.add_argument(
        "--cascade",
        nargs="?",
        const="auto",
        default=None,
        help='Smallest-level-first cascade spec (e.g. "auto" or "2,2,5;2,2,7;5,7;2,2,5,7")',
    )
    p_enq.add_argument(
        "--inb-prod",
        action="store_true",
        help="Enable LR_INB_PROD=1 product-nondivisible PrimePowerGate filter (sum v_q < e)",
    )
    p_enq.add_argument(
        "--engine",
        choices=list(VALID_ENGINES),
        default="lr-solver",
        help="Solver engine: lr-solver (default), hybrid (lr_hybrid), or tree-pure (lr_tree_pure)",
    )
    p_enq.add_argument("--s0", type=int, default=None, help="Hybrid partition threshold s0 (default: n-1)")
    p_enq.add_argument("--max-e", type=int, default=None, help="Max dyadic lift exponent for hybrid/tree-pure")
    p_enq.add_argument("--q0", type=int, default=None, help="Tight-orbit threshold Q0 for hybrid/tree-pure")
    p_enq.add_argument("--env", action="append", default=[], help="Extra KEY=VAL solver env override")
    p_enq.add_argument("--notes", default="")

    p_srv = sub.add_parser("serve", help="Run HTTP fleet queue server")
    p_srv.add_argument("--host", default="0.0.0.0")
    p_srv.add_argument("--port", type=int, default=8765)
    p_srv.add_argument("--token", default=os.environ.get("LR_FLEET_TOKEN"))

    p_st = sub.add_parser("status", help="Show queue status")
    p_st.add_argument("--run-id")
    p_st.add_argument("--json", action="store_true")

    p_rq = sub.add_parser("requeue-failed", help="Requeue failed (and optionally leased) tasks")
    p_rq.add_argument("--run-id")
    p_rq.add_argument("--include-leased", action="store_true")

    args = ap.parse_args()
    store = FleetStore(args.db)

    if args.cmd == "enqueue":
        preset = RUN_PRESETS[args.preset] if args.preset else {}
        k = args.k if args.k is not None else preset.get("k")
        n = args.n if args.n is not None else preset.get("n", (k - 1) if k else None)
        if k is None and n is not None:
            k = n + 1
        bound = args.bound if args.bound is not None else preset.get("bound", 0.0)
        d_val = args.d_val if args.d_val is not None else preset.get("d_val", BASE_LCM_BY_K.get(k, 1))
        chain = args.chain if args.chain is not None else preset.get("chain")
        expect = args.expect if args.expect is not None else preset.get("expect", "EMPTY")
        split_depth = args.split_depth if args.split_depth is not None else preset.get("split_depth", 3)
        shard_map_s = args.shard_map if args.shard_map is not None else preset.get("shard_map", "0:1")

        pp_gates: List[int] = []
        if args.pp_suite:
            suite_map = PP_GATE_SUITES.get(k or 0, {})
            if args.pp_suite not in suite_map:
                ap.error(f"Prime-power suite '{args.pp_suite}' is not defined for k={k}")
            pp_gates.extend(suite_map[args.pp_suite])
        if args.pp_gates:
            for tok in args.pp_gates.split(","):
                tok = tok.strip()
                if tok:
                    val = int(tok)
                    if val not in pp_gates:
                        pp_gates.append(val)

        semiprime_gates: List[int] = []
        if args.semiprime_gates:
            for tok in args.semiprime_gates.split(","):
                tok = tok.strip()
                if tok:
                    val = int(tok)
                    if val not in semiprime_gates:
                        semiprime_gates.append(val)

        pp_chains: Dict[int, str] = {}
        if args.pp_chains:
            for item in args.pp_chains.split(";"):
                item = item.strip()
                if not item:
                    continue
                if ":" not in item:
                    ap.error(f"--pp-chains entries must be M:chain (got {item!r})")
                m_s, ch_s = item.split(":", 1)
                pp_chains[int(m_s.strip())] = ch_s.strip()

        if k is None or n is None:
            ap.error("Specify --preset or --k/--n")
        if chain is None:
            if args.engine in ("hybrid", "tree-pure"):
                chain = "2,2,2,2,2,2"
            elif pp_gates and not args.primes and args.p_min is None and not args.preset:
                # Default to first gate's safe chain when enqueueing a standalone pp-gate run
                first_m = pp_gates[0]
                chain = pp_chains.get(first_m) or PP_GATE_SAFE_CHAINS.get(k, {}).get(first_m)
            if chain is None:
                ap.error("Specify --preset or (--k/--n and --chain)")

        exclude = [int(x) for x in args.exclude.split(",") if x.strip()]
        primes: List[int] = []
        if args.primes is not None:
            if args.primes.strip() == "":
                primes = []
            elif ".." in args.primes:
                lo_s, hi_s = args.primes.split("..", 1)
                primes = [
                    p for p in range(int(lo_s), int(hi_s) + 1)
                    if is_prime(p) and (d_val % p != 0) and (p not in exclude)
                ]
            else:
                primes = [int(x.strip()) for x in args.primes.split(",") if x.strip() and int(x.strip()) not in exclude]
        elif args.p_min is not None or preset.get("p_min") is not None:
            p_min = args.p_min if args.p_min is not None else preset.get("p_min")
            primes = pick_primes_via_wbounds(args.wbounds, k, bound, d_val, p_min, exclude)
        elif not pp_gates and not semiprime_gates:
            ap.error("Specify --primes, --p-min, --preset, --pp-gates, --semiprime-gates, or --pp-suite")

        env_overrides: Dict[str, str] = {}
        if args.cascade:
            env_overrides["LR_CASCADE"] = args.cascade
        if args.inb_prod:
            env_overrides["LR_INB_PROD"] = "1"
        if args.s0 is not None:
            env_overrides["LR_HYBRID_S0"] = str(args.s0)
        if args.max_e is not None:
            env_overrides["LR_MAX_E"] = str(args.max_e)
        if args.q0 is not None:
            env_overrides["LR_Q0"] = str(args.q0)
        for kv in args.env:
            key, val = kv.split("=", 1)
            env_overrides[key] = val

        shard_rules = parse_shard_map(shard_map_s)
        ins, tot = store.enqueue_run(
            run_id=args.run_id,
            k=k,
            n=n,
            bound=bound,
            d_val=d_val,
            chain=chain,
            expect=expect,
            primes=primes,
            split_depth=split_depth,
            fixed_shards=args.shards,
            shard_rules=shard_rules,
            gpu_thresh=args.gpu_thresh,
            env_overrides=env_overrides,
            lease_ttl_s=args.lease_ttl_s,
            max_attempts=args.max_attempts,
            priority_mode=args.priority_mode,
            notes=args.notes,
            pp_gates=pp_gates,
            pp_chains=pp_chains,
            semiprime_gates=semiprime_gates,
            engine=args.engine,
            use_gpu_opt=args.gpu,
        )
        d_eff = d_val
        for m in pp_gates:
            d_eff = math.lcm(d_eff, m)
        log_sum = math.log(d_eff) + sum(math.log(p) for p in primes)
        p_desc = f"{len(primes)} primes [{primes[0]}..{primes[-1]}]" if primes else "0 primes"
        pp_desc = f" + {len(pp_gates)} pp_gates {pp_gates}" if pp_gates else ""
        print(
            f"Enqueued run={args.run_id}: {p_desc}{pp_desc}, "
            f"ln(D_eff)+sum(ln p)={log_sum:.4f} vs B={bound:.4f} (margin={log_sum - bound:+.4f}), "
            f"{ins} new shards ({tot} total)."
        )
    elif args.cmd == "serve":
        class FleetHTTPServer(ThreadingHTTPServer):
            request_queue_size = 128
            allow_reuse_address = True

        httpd = FleetHTTPServer((args.host, args.port), make_handler(store, args.token))
        print(f"[fleet-server] Listening on http://{args.host}:{args.port} (db={args.db})", flush=True)
        try:
            httpd.serve_forever()
        except KeyboardInterrupt:
            print("\n[fleet-server] Shutting down.", flush=True)
        finally:
            httpd.server_close()
    elif args.cmd == "status":
        st = store.get_status(args.run_id)
        if args.json:
            print(json.dumps(st, indent=2))
        else:
            print_status(st)
    elif args.cmd == "requeue-failed":
        cnt = store.requeue_failed(args.run_id, args.include_leased)
        print(f"Requeued {cnt} tasks.")


if __name__ == "__main__":
    main()
