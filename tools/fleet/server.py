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

DEFAULT_SOLVER_ENV: Dict[str, str] = {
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
    "LR_GPU_CPU_STEAL": "1",
    "LR_DOM_LIFT": "1",
    "LR_GPU": "1",
    "LR_GPU_FLAGS": "2876485",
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
    notes TEXT DEFAULT ''
);

CREATE TABLE IF NOT EXISTS tasks (
    task_id INTEGER PRIMARY KEY AUTOINCREMENT,
    run_id TEXT NOT NULL,
    n INTEGER NOT NULL,
    p INTEGER NOT NULL,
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
    existing_cols = {r[1] for r in conn.execute("PRAGMA table_info(tasks)").fetchall()}
    for col, typ in (("l1_hash", "TEXT"), ("binary_sha256", "TEXT"), ("git_sha", "TEXT")):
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


class FleetStore:
    def __init__(self, db_path: str) -> None:
        self.db_path = db_path
        self.conn = open_db(db_path)
        self.lock = threading.Lock()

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
    ) -> Tuple[int, int]:
        now = time.time()
        base_env = dict(DEFAULT_SOLVER_ENV)
        base_env.update(env_overrides)
        inserted = 0
        total = 0
        with self.lock:
            self.conn.execute(
                """
                INSERT OR REPLACE INTO runs(run_id, k, n, bound, d_val, chain, expect, created_at, notes)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (run_id, k, n, bound, d_val, chain, expect, now, notes),
            )
            for p in primes:
                n_shards = shards_for_prime(p, fixed_shards, shard_rules)
                use_gpu = 1 if p >= gpu_thresh else 0
                task_env = dict(base_env)
                task_env["LR_GPU"] = "1" if use_gpu else "0"
                env_json = json.dumps(task_env, sort_keys=True)
                if priority_mode == "lpt":
                    prio = p
                elif priority_mode == "asc":
                    prio = -p
                else:
                    prio = 0
                # Ensure O4 has split_depth >= 2, and large shard counts have enough root items
                eff_split = max(split_depth, 2)
                if n_shards > 16 and eff_split < 3:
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
                    if (ex["chain"], ex["split_depth"], ex["shard_total"]) != (chain, eff_split, n_shards):
                        raise ValueError(
                            f"Refusing to mix shard layouts for run={run_id} p={p}: "
                            f"existing=({ex['chain']}, d={ex['split_depth']}, N={ex['shard_total']}) vs "
                            f"new=({chain}, d={eff_split}, N={n_shards})"
                        )
                for si in range(n_shards):
                    total += 1
                    cur = self.conn.execute(
                        """
                        INSERT OR IGNORE INTO tasks(
                            run_id, n, p, chain, expect, split_depth, shard_idx, shard_total,
                            use_gpu, priority, env_json, status, lease_ttl_s, max_attempts
                        )
                        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'pending', ?, ?)
                        """,
                        (
                            run_id, n, p, chain, expect, eff_split, si, n_shards,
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
    ) -> Optional[Dict[str, Any]]:
        now = time.time()
        with self.lock:
            self._reap_expired_locked(now)
            self._touch_worker_locked(worker_id, now, hostname, gpu_name, threads, os_name)
            if run_id:
                row = self.conn.execute(
                    """
                    SELECT * FROM tasks
                     WHERE status = 'pending' AND run_id = ?
                     ORDER BY priority DESC, p DESC, shard_idx ASC
                     LIMIT 1
                    """,
                    (run_id,),
                ).fetchone()
            else:
                row = self.conn.execute(
                    """
                    SELECT * FROM tasks
                     WHERE status = 'pending'
                     ORDER BY priority DESC, p DESC, shard_idx ASC
                     LIMIT 1
                    """
                ).fetchone()
            if row is None:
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
            self.conn.commit()
            return (cur.rowcount or 0) > 0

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
            if row["status"] != "leased" or row["lease_token"] != lease_token:
                return False, "stale or mismatched lease_token"

            if ok:
                verdict = str(payload.get("verdict", "UNKNOWN"))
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
                self.conn.commit()
                return True, "recorded done"
            else:
                err_msg = str(payload.get("error_msg", "worker reported error"))[:2000]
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
                task = store.claim(
                    worker_id=str(data.get("worker_id", "unknown")),
                    hostname=data.get("hostname"),
                    gpu_name=data.get("gpu_name"),
                    threads=data.get("threads"),
                    os_name=data.get("os_name"),
                    run_id=data.get("run_id"),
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
        print(
            f"  run={r['run_id']} k={r['k']} (n={r['n']}) chain=[{r['chain']}] expect={r['expect']} "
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
    p_enq.add_argument("--p-min", type=int, help="Use lr-wbounds pick-primes starting at p-min")
    p_enq.add_argument("--exclude", default="", help="Comma-separated primes to exclude")
    p_enq.add_argument("--wbounds", default="tools/wbounds/target/release/lr-wbounds")
    p_enq.add_argument("--split-depth", type=int)
    p_enq.add_argument("--shards", type=int, help="Fixed shard count N for every prime")
    p_enq.add_argument("--shard-map", help='Adaptive shards by prime threshold, e.g. "0:1,350:4,450:8"')
    p_enq.add_argument("--gpu-thresh", type=int, default=0, help="Min p to enable LR_GPU=1 (default 0 = always)")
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
        d_val = args.d_val if args.d_val is not None else preset.get("d_val", 1)
        chain = args.chain if args.chain is not None else preset.get("chain")
        expect = args.expect if args.expect is not None else preset.get("expect", "EMPTY")
        split_depth = args.split_depth if args.split_depth is not None else preset.get("split_depth", 3)
        shard_map_s = args.shard_map if args.shard_map is not None else preset.get("shard_map", "0:1")
        if k is None or n is None or chain is None:
            ap.error("Specify --preset or (--k/--n and --chain)")

        exclude = [int(x) for x in args.exclude.split(",") if x.strip()]
        if args.primes:
            if ".." in args.primes:
                lo_s, hi_s = args.primes.split("..", 1)
                primes = [
                    p for p in range(int(lo_s), int(hi_s) + 1)
                    if is_prime(p) and (d_val % p != 0) and (p not in exclude)
                ]
            else:
                primes = [int(x.strip()) for x in args.primes.split(",") if x.strip() and int(x.strip()) not in exclude]
        else:
            p_min = args.p_min if args.p_min is not None else preset.get("p_min")
            if p_min is None:
                ap.error("Specify --primes or --p-min / --preset")
            primes = pick_primes_via_wbounds(args.wbounds, k, bound, d_val, p_min, exclude)

        env_overrides: Dict[str, str] = {}
        if args.cascade:
            env_overrides["LR_CASCADE"] = args.cascade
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
        )
        log_sum = math.log(d_val) + sum(math.log(p) for p in primes)
        print(
            f"Enqueued run={args.run_id}: {len(primes)} primes [{primes[0]}..{primes[-1]}], "
            f"ln(D)+sum(ln p)={log_sum:.4f} vs B={bound:.4f} (margin={log_sum - bound:+.4f}), "
            f"{ins} new shards ({tot} total)."
        )
    elif args.cmd == "serve":
        httpd = ThreadingHTTPServer((args.host, args.port), make_handler(store, args.token))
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
