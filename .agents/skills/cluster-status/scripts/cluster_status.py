#!/usr/bin/env python3
"""Read-only status inspector for the Lonely Runner 3-PC fleet cluster.

Queries tools/fleet/fleet.db via SQLite read-only URI (?mode=ro) and checks
http://127.0.0.1:8765/status liveness without ever mutating fleet.db or
printing personal hostnames/paths.
"""

import argparse
import datetime
import sqlite3
import sys
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import List, Optional


def default_db_path() -> Path:
    script = Path(__file__).resolve()
    for parent in script.parents:
        cand = parent / "tools" / "fleet" / "fleet.db"
        if cand.exists():
            return cand
    return Path("tools/fleet/fleet.db")


def fmt_dur(seconds: Optional[float]) -> str:
    if seconds is None or seconds < 0:
        return "-"
    s = int(round(seconds))
    if s < 60:
        return f"{s}s"
    m, rem = divmod(s, 60)
    if m < 60:
        return f"{m}m{rem:02d}s"
    h, m = divmod(m, 60)
    if h < 48:
        return f"{h}h{m:02d}m"
    d, h = divmod(h, 24)
    return f"{d}d{h:02d}h"


def fmt_ts(ts: Optional[float]) -> str:
    if not ts:
        return "-"
    return datetime.datetime.fromtimestamp(ts).strftime("%Y-%m-%d %H:%M:%S")


def check_http_status(url: str = "http://127.0.0.1:8765/status") -> str:
    try:
        req = urllib.request.Request(url, method="GET")
        with urllib.request.urlopen(req, timeout=1.5) as resp:
            return f"UP (HTTP {resp.status})"
    except urllib.error.HTTPError as e:
        return f"UP (HTTP {e.code})"
    except Exception:
        return "DOWN / unreachable"


def connect_ro(db_path: Path) -> sqlite3.Connection:
    uri = f"file:{db_path.resolve().as_posix()}?mode=ro"
    return sqlite3.connect(uri, uri=True, timeout=5.0)


def _fetch_overview(conn: sqlite3.Connection, recent: int, show_all: bool):
    workers = conn.execute(
        "SELECT worker_id, gpu_name, threads, last_seen, tasks_completed "
        "FROM workers ORDER BY worker_id"
    ).fetchall()
    leased = conn.execute(
        "SELECT worker_id, run_id, n, p, engine, shard_idx, shard_total, "
        "leased_at, heartbeat_at "
        "FROM tasks WHERE status = 'leased' ORDER BY worker_id, task_id"
    ).fetchall()
    queue_rows = conn.execute(
        """
        SELECT
            r.run_id,
            r.k,
            r.engine,
            MAX(CASE WHEN t.status IN ('pending', 'leased') THEN t.priority ELSE -999999 END) AS active_prio,
            MAX(t.priority) AS max_prio,
            COUNT(*) AS total,
            SUM(CASE WHEN t.status = 'done' THEN 1 ELSE 0 END) AS n_done,
            SUM(CASE WHEN t.status = 'leased' THEN 1 ELSE 0 END) AS n_leased,
            SUM(CASE WHEN t.status = 'pending' THEN 1 ELSE 0 END) AS n_pending,
            SUM(CASE WHEN t.status = 'paused' THEN 1 ELSE 0 END) AS n_paused,
            SUM(CASE WHEN t.status = 'failed' THEN 1 ELSE 0 END) AS n_failed,
            SUM(CASE WHEN t.status = 'done' AND t.verdict = 'TIGHT' THEN 1 ELSE 0 END) AS n_tight,
            SUM(CASE WHEN t.status = 'done' THEN COALESCE(t.non_tight, 0) ELSE 0 END) AS bad_surv,
            SUM(CASE WHEN t.status = 'done' THEN COALESCE(t.wall_s, 0.0) ELSE 0.0 END) AS done_wall
        FROM runs r
        JOIN tasks t ON r.run_id = t.run_id
        GROUP BY r.run_id, r.k, r.engine
        HAVING n_pending > 0 OR n_leased > 0 OR (? = 1 AND (n_paused > 0 OR n_failed > 0))
        ORDER BY active_prio DESC, max_prio DESC, r.run_id
        """,
        (1 if show_all else 0,),
    ).fetchall()
    done_rows = []
    if recent > 0:
        done_rows = conn.execute(
            """
            SELECT
                r.run_id,
                r.k,
                r.engine,
                COUNT(*) AS total,
                SUM(CASE WHEN t.status = 'done' THEN 1 ELSE 0 END) AS n_done,
                SUM(CASE WHEN t.status = 'done' AND t.verdict = 'TIGHT' THEN 1 ELSE 0 END) AS n_tight,
                SUM(CASE WHEN t.status = 'done' THEN COALESCE(t.non_tight, 0) ELSE 0 END) AS bad_surv,
                SUM(CASE WHEN t.status = 'done' THEN COALESCE(t.wall_s, 0.0) ELSE 0.0 END) AS wall_1n,
                MAX(t.finished_at) AS last_fin
            FROM runs r
            JOIN tasks t ON r.run_id = t.run_id
            GROUP BY r.run_id, r.k, r.engine
            HAVING SUM(CASE WHEN t.status IN ('pending', 'leased', 'paused') THEN 1 ELSE 0 END) = 0
               AND n_done > 0
            ORDER BY last_fin DESC
            LIMIT ?
            """,
            (recent,),
        ).fetchall()
    failed = conn.execute(
        """
        SELECT run_id, p, shard_idx, shard_total, error_msg
        FROM tasks
        WHERE status = 'failed'
        ORDER BY finished_at DESC, task_id DESC
        LIMIT 5
        """
    ).fetchall()
    return workers, leased, queue_rows, done_rows, failed


def _render_overview_text(
    conn: sqlite3.Connection, recent: int, show_all: bool, check_http: bool
) -> str:
    now = time.time()
    out: List[str] = []
    workers, leased, queue_rows, done_rows, failed = _fetch_overview(conn, recent, show_all)

    if check_http:
        out.append(f"Fleet HTTP Server (127.0.0.1:8765): {check_http_status()}")

    out.append("\n=== WORKERS ===")
    online_count = 0
    if not workers:
        out.append("  (no workers registered)")
    for wid, gpu, threads, last_seen, completed in workers:
        age = (now - last_seen) if last_seen else None
        is_online = age is not None and age <= 120.0
        if is_online:
            online_count += 1
        state = "ONLINE" if is_online else "STALE"
        gpu_str = gpu or "-"
        thr_str = f"{threads}T" if threads else "-"
        out.append(
            f"  {wid:10s}  {state:6s}  last_seen={fmt_dur(age):>7s} ago  "
            f"thr={thr_str:>4s}  done={completed:5d}  gpu={gpu_str}"
        )
    eff_workers = max(online_count, 1)

    out.append("\n=== CURRENTLY RUNNING (leased) ===")
    if not leased:
        out.append("  (none)")
    for wid, rid, n, p, eng, sidx, stot, leased_at, hb_at in leased:
        elap = (now - leased_at) if leased_at else None
        hb = (now - hb_at) if hb_at else None
        out.append(
            f"  {str(wid or '-'):10s}  {rid:20s}  k={n+1:2d} p={p:<5d} {eng:10s}  "
            f"shard {sidx}/{stot}  elapsed={fmt_dur(elap):>7s}  hb={fmt_dur(hb):>5s} ago"
        )

    out.append("\n=== ACTIVE & PENDING QUEUE ===")
    if not queue_rows:
        out.append("  (queue empty)")
    else:
        out.append(
            f"  {'PRIO':>4s}  {'RUN_ID':20s}  {'K':>2s}  {'ENGINE':10s}  "
            f"{'DONE/TOT':>10s}  {'PCT':>5s}  {'ACT':>3s}  {'PND':>4s}  "
            f"{'TIGHT':>5s}  {'BAD':>3s}  {'AVG/SH':>7s}  {'ETA(' + str(eff_workers) + 'w)':>8s}"
        )
        for row in queue_rows:
            (
                rid, k, eng, aprio, mprio, tot, n_done, n_leased,
                n_pend, n_paused, n_failed, n_tight, bad_surv, done_wall,
            ) = row
            prio_disp = aprio if aprio > -999999 else mprio
            pct = (100.0 * n_done / tot) if tot else 0.0
            if n_done > 0:
                avg_s = done_wall / n_done
                avg_str = fmt_dur(avg_s)
                rem_shards = n_pend + n_leased
                eta_str = fmt_dur((rem_shards * avg_s) / eff_workers) if rem_shards > 0 else "0s"
            else:
                avg_str = "-"
                eta_str = "-"
            extra = []
            if n_paused:
                extra.append(f"paused={n_paused}")
            if n_failed:
                extra.append(f"failed={n_failed}")
            extra_str = f"  [{', '.join(extra)}]" if extra else ""
            out.append(
                f"  {prio_disp:4d}  {rid:20s}  {k:2d}  {eng:10s}  "
                f"{n_done:4d}/{tot:<5d}  {pct:4.1f}%  {n_leased:3d}  {n_pend:4d}  "
                f"{n_tight:5d}  {bad_surv:3d}  {avg_str:>7s}  {eta_str:>8s}{extra_str}"
            )

    if recent > 0:
        out.append(f"\n=== RECENTLY COMPLETED RUNS (top {recent}) ===")
        if not done_rows:
            out.append("  (none)")
        for rid, k, eng, tot, n_done, n_tight, bad_surv, wall_1n, last_fin in done_rows:
            out.append(
                f"  {rid:20s}  k={k:2d}  {eng:10s}  {n_done}/{tot:<4d}  "
                f"tight={n_tight:<3d}  bad={bad_surv:<3d}  1n_wall={fmt_dur(wall_1n):>8s}  "
                f"finished={fmt_ts(last_fin)}"
            )

    if failed:
        out.append("\n=== FAILED TASKS (showing up to 5) ===")
        for rid, p, sidx, stot, err in failed:
            msg = (err or "").splitlines()[0][:100]
            out.append(f"  {rid:20s}  p={p} shard {sidx}/{stot}  err={msg}")

    return "\n".join(out).lstrip("\n")


def _render_overview_md(
    conn: sqlite3.Connection, recent: int, show_all: bool, check_http: bool
) -> str:
    now = time.time()
    out: List[str] = []
    workers, leased, queue_rows, done_rows, failed = _fetch_overview(conn, recent, show_all)

    online_count = 0
    leased_by_worker = {}
    for wid, rid, n, p, eng, sidx, stot, leased_at, hb_at in leased:
        elap = (now - leased_at) if leased_at else None
        leased_by_worker.setdefault(wid, []).append(
            f"`{rid}` (`k={n+1}, p={p}`) `{sidx}/{stot}` ({fmt_dur(elap)})"
        )

    for _, _, _, last_seen, _ in workers:
        if last_seen and (now - last_seen) <= 120.0:
            online_count += 1
    eff_workers = max(online_count, 1)

    hdr = f"**Cluster Status** · `{online_count}/{len(workers)}` workers online"
    if check_http:
        hdr += f" · Fleet Server (`127.0.0.1:8765`): `{check_http_status()}`"
    out.append(hdr)

    out.append("\n### Workers & Currently Running")
    if not workers:
        out.append("_No workers registered._")
    else:
        out.append("| Worker | Status | Last Seen | Threads | GPU | Active Shard |")
        out.append("|---|---|---:|---:|---|---|")
        for wid, gpu, threads, last_seen, _ in workers:
            age = (now - last_seen) if last_seen else None
            state = "`ONLINE`" if (age is not None and age <= 120.0) else "`STALE`"
            thr_str = f"`{threads}T`" if threads else "-"
            gpu_short = (gpu or "-").replace("NVIDIA GeForce ", "")
            act = ", ".join(leased_by_worker.get(wid, [])) or "_idle_"
            out.append(
                f"| `{wid}` | {state} | `{fmt_dur(age)}` ago | {thr_str} | {gpu_short} | {act} |"
            )

    out.append("\n### Active & Pending Queue")
    if not queue_rows:
        out.append("_Queue empty._")
    else:
        out.append(
            f"| Prio | Run ID | `k` | Engine | Done / Total | % | Act | Pend | Tight | Bad | Avg/Sh | ETA ({eff_workers}w) |"
        )
        out.append("|---:|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|")
        for row in queue_rows:
            (
                rid, k, eng, aprio, mprio, tot, n_done, n_leased,
                n_pend, n_paused, n_failed, n_tight, bad_surv, done_wall,
            ) = row
            prio_disp = aprio if aprio > -999999 else mprio
            pct = (100.0 * n_done / tot) if tot else 0.0
            if n_done > 0:
                avg_s = done_wall / n_done
                avg_str = f"`{fmt_dur(avg_s)}`"
                rem_shards = n_pend + n_leased
                eta_str = f"**`{fmt_dur((rem_shards * avg_s) / eff_workers)}`**" if rem_shards > 0 else "`0s`"
            else:
                avg_str = "—"
                eta_str = "—"
            rid_disp = f"**`{rid}`**" if n_leased > 0 else f"`{rid}`"
            bad_disp = f"**`{bad_surv}`**" if bad_surv > 0 else "`0`"
            out.append(
                f"| {prio_disp} | {rid_disp} | {k} | `{eng}` | `{n_done} / {tot}` | `{pct:.1f}%` | "
                f"`{n_leased}` | `{n_pend}` | `{n_tight}` | {bad_disp} | {avg_str} | {eta_str} |"
            )

    if recent > 0 and done_rows:
        out.append(f"\n### Recently Completed (Top {recent})")
        for rid, k, eng, tot, n_done, n_tight, bad_surv, wall_1n, last_fin in done_rows:
            out.append(
                f"- `{rid}` (`k={k}`, `{eng}`): `{n_done}/{tot}`, `tight={n_tight}`, "
                f"`bad={bad_surv}`, `1n={fmt_dur(wall_1n)}` (`{fmt_ts(last_fin)}`)"
            )

    if failed:
        out.append("\n### Failed Tasks (Latest 5)")
        for rid, p, sidx, stot, err in failed:
            msg = (err or "").splitlines()[0][:100]
            out.append(f"- `{rid}` `p={p}` shard `{sidx}/{stot}`: `{msg}`")

    return "\n".join(out)


def _render_run_detail(conn: sqlite3.Connection, run_id: str, markdown: bool) -> str:
    meta = conn.execute(
        "SELECT run_id, k, n, bound, d_val, chain, expect, engine, run_kind, notes "
        "FROM runs WHERE run_id = ?",
        (run_id,),
    ).fetchone()
    if not meta:
        raise ValueError(f"Run '{run_id}' not found in fleet.db.")

    rid, k, n, bound, d_val, chain, expect, eng, rkind, notes = meta
    status_rows = conn.execute(
        """
        SELECT status, COUNT(*), MAX(priority), SUM(COALESCE(wall_s, 0.0)),
               SUM(CASE WHEN verdict = 'TIGHT' THEN 1 ELSE 0 END),
               SUM(COALESCE(non_tight, 0))
        FROM tasks WHERE run_id = ?
        GROUP BY status ORDER BY status
        """,
        (run_id,),
    ).fetchall()
    primes = conn.execute(
        """
        SELECT p, COUNT(*),
               SUM(CASE WHEN status = 'done' THEN 1 ELSE 0 END),
               SUM(CASE WHEN status = 'leased' THEN 1 ELSE 0 END),
               SUM(CASE WHEN status = 'pending' THEN 1 ELSE 0 END),
               SUM(CASE WHEN status = 'done' THEN COALESCE(wall_s, 0.0) ELSE 0.0 END),
               SUM(CASE WHEN status = 'done' THEN COALESCE(non_tight, 0) ELSE 0.0 END)
        FROM tasks WHERE run_id = ?
        GROUP BY p ORDER BY p
        """,
        (run_id,),
    ).fetchall()
    slow = conn.execute(
        """
        SELECT p, shard_idx, shard_total, worker_id, wall_s, verdict, non_tight
        FROM tasks
        WHERE run_id = ? AND status = 'done'
        ORDER BY wall_s DESC
        LIMIT 5
        """,
        (run_id,),
    ).fetchall()

    out: List[str] = []
    if markdown:
        out.append(f"### Run Detail: `{rid}`")
        out.append(
            f"- `k={k}` (`n={n}`), engine `{eng}` (`{rkind}`), `bound={bound}`, `D={d_val}`, "
            f"`chain={chain}`, `expect={expect}`"
        )
        if notes:
            out.append(f"- Notes: {notes}")
        out.append("\n| Status | Shards | Prio | 1n Wall | Tight | Bad Surv |")
        out.append("|---|---:|---:|---:|---:|---:|")
        for st, cnt, prio, wall_s, n_tight, bad_surv in status_rows:
            out.append(
                f"| `{st}` | `{cnt}` | `{prio}` | `{fmt_dur(wall_s)}` | `{n_tight}` | `{bad_surv}` |"
            )
        if len(primes) > 1:
            out.append(f"\n**Per-Prime Progress ({len(primes)} primes):**")
            out.append("| `p` | Done / Total | Act | Pend | 1n Wall | Bad |")
            out.append("|---:|---:|---:|---:|---:|---:|")
            for p, tot, dn, ls, pd, ws, bs in primes:
                out.append(
                    f"| `{p}` | `{dn}/{tot}` | `{ls}` | `{pd}` | `{fmt_dur(ws)}` | `{int(bs)}` |"
                )
        out.append("\n**Slowest 5 Done Shards:**")
        if not slow:
            out.append("_None done yet._")
        else:
            for p, sidx, stot, wid, ws, verd, nt in slow:
                out.append(
                    f"- `p={p}` shard `{sidx}/{stot}` (`{wid or '-'}`): `{fmt_dur(ws)}`, "
                    f"`verdict={verd}`, `non_tight={nt}`"
                )
        return "\n".join(out)

    out.append(f"=== RUN DETAIL: {rid} ===")
    out.append(f"  k={k} (n={n})  engine={eng}  kind={rkind}  bound={bound}  D={d_val}")
    out.append(f"  chain={chain}  expect={expect}")
    if notes:
        out.append(f"  notes={notes}")
    out.append("\n--- Status Summary ---")
    for st, cnt, prio, wall_s, n_tight, bad_surv in status_rows:
        out.append(
            f"  {st:10s}: {cnt:5d} shards  prio={prio}  "
            f"1n_wall={fmt_dur(wall_s):>8s}  tight={n_tight}  bad_surv={bad_surv}"
        )
    if len(primes) > 1:
        out.append(f"\n--- Per-Prime Progress ({len(primes)} primes) ---")
        for p, tot, dn, ls, pd, ws, bs in primes:
            out.append(
                f"  p={p:<5d}  done={dn:4d}/{tot:<4d}  leased={ls:2d}  "
                f"pend={pd:4d}  1n_wall={fmt_dur(ws):>8s}  bad={int(bs)}"
            )
    out.append("\n--- Slowest 5 Done Shards ---")
    if not slow:
        out.append("  (none done yet)")
    for p, sidx, stot, wid, ws, verd, nt in slow:
        out.append(
            f"  p={p:<5d} shard {sidx}/{stot}  worker={str(wid or '-'):8s}  "
            f"wall={fmt_dur(ws):>7s}  verdict={verd}  non_tight={nt}"
        )
    return "\n".join(out)


def render_status(
    db_path: Optional[Path] = None,
    recent: int = 5,
    run_id: Optional[str] = None,
    show_all: bool = False,
    check_http: bool = True,
    markdown: bool = False,
) -> str:
    path = db_path if db_path is not None else default_db_path()
    if not path.exists():
        raise FileNotFoundError(f"fleet.db not found at {path}")
    conn = connect_ro(path)
    try:
        if run_id:
            return _render_run_detail(conn, run_id, markdown=markdown)
        if markdown:
            return _render_overview_md(
                conn, recent=recent, show_all=show_all, check_http=check_http
            )
        return _render_overview_text(
            conn, recent=recent, show_all=show_all, check_http=check_http
        )
    finally:
        conn.close()


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Inspect Lonely Runner 3-PC fleet cluster status (read-only)."
    )
    parser.add_argument("--db", type=Path, default=None, help="Path to fleet.db")
    parser.add_argument(
        "--recent", type=int, default=5, help="Number of recently completed runs to show"
    )
    parser.add_argument(
        "--run", type=str, default=None, help="Drill into a specific run_id"
    )
    parser.add_argument(
        "--all", action="store_true", help="Include paused/failed runs in queue overview"
    )
    parser.add_argument(
        "--no-http", action="store_true", help="Skip 127.0.0.1:8765 HTTP liveness probe"
    )
    parser.add_argument(
        "--markdown", action="store_true", help="Format output as GitHub-Flavored Markdown"
    )
    args = parser.parse_args()

    try:
        text = render_status(
            db_path=args.db,
            recent=args.recent,
            run_id=args.run,
            show_all=args.all,
            check_http=not args.no_http,
            markdown=args.markdown,
        )
        print(text)
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
