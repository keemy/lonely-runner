---
name: cluster-status
description: >-
  Inspects the Lonely Runner 3-PC fleet cluster (cafe-1, cafe-2, office-1):
  worker heartbeats, currently leased shards, active/pending work queue with
  ETAs, bad-survivor counts, and recently completed runs from tools/fleet/fleet.db.
  Use when the user asks what the cluster is working on, queue status, ETAs,
  or whether a fleet run has finished.
---

# Cluster Status

Read-only status check for the Lonely Runner 3-PC fleet (`cafe-1`, `cafe-2`, `office-1`) backed by `tools/fleet/fleet.db` and the local fleet server (`http://127.0.0.1:8765`).

## Quick Check

Run the bundled read-only helper script from the repository root:

```bash
python3 .agents/skills/cluster-status/scripts/cluster_status.py
```

This prints:
1. Local fleet HTTP server liveness (`127.0.0.1:8765/status`) and per-worker heartbeat status (`ONLINE` vs `STALE > 120s`).
2. Currently leased shards per worker (`run_id`, `k`, `p`, `engine`, `shard_idx/shard_total`, elapsed time, heartbeat age).
3. Active and pending queue ordered by `priority DESC`, with completion percentage, `tight` / `bad_surv` counts, mean shard wall time, and projected ETA across active workers.
4. Recently completed runs (`--recent 5` by default) and any failed tasks.

## Drill-Down Options

- Inspect a single run (per-status breakdown, per-prime progress, slowest 5 shards):
  ```bash
  python3 .agents/skills/cluster-status/scripts/cluster_status.py --run <run_id>
  ```
- Show more recently completed runs or include paused/failed runs in the queue view:
  ```bash
  python3 .agents/skills/cluster-status/scripts/cluster_status.py --recent 10 --all
  ```
- Skip the HTTP liveness check (SQLite-only) or emit Markdown tables:
  ```bash
  python3 .agents/skills/cluster-status/scripts/cluster_status.py --no-http --markdown
  ```

## Zero-LLM Fast Path (`.agents/hooks.json`)

The workspace `PreInvocation` hook (`cluster-status-fast` in `.agents/hooks.json` -> `scripts/pre_invocation_hook.py`) intercepts `/cluster-status`:
- Pure `/cluster-status` (or strictly known flags `--all`, `--no-http`, `--recent N`, `--run <id>`) renders live Markdown inline via `metadata.user_markdown` and terminates before any model call (`~30–50ms`, 0 tokens).
- `/cluster-status <question>` pre-injects the live snapshot into `systemMessage` so the model can answer in one turn without a tool call.

## Safety & Privacy Rules

- **Strictly read-only by default:** `cluster_status.py` opens `tools/fleet/fleet.db` with SQLite URI `?mode=ro` so status checks never lock or modify the live WAL database.
- **Never touch `tools/fleet/fleet.db` in git:** Do not `git add`, `git commit`, or `git checkout` it.
- **Privacy:** Always refer to workers by `worker_id` (`cafe-1`, `cafe-2`, `office-1`); never print personal Windows usernames or hostnames.

## Reprioritizing a Queued Run (Only When Explicitly Requested)

If the user explicitly asks to move a pending run ahead in the queue, update only its `pending` tasks with a short SQLite timeout (leaving `fleet.db` untouched in git):

```bash
python3 -c "
import sqlite3
c = sqlite3.connect('tools/fleet/fleet.db', timeout=10.0)
cur = c.execute(\"UPDATE tasks SET priority = <NEW_PRIO> WHERE run_id = '<RUN_ID>' AND status = 'pending'\")
c.commit()
print('updated:', cur.rowcount)
"
```

Then re-run `python3 .agents/skills/cluster-status/scripts/cluster_status.py` to confirm the new queue order.
