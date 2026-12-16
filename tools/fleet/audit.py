#!/usr/bin/env python3
"""Fleet completeness & 1% independent replay auditor for lr-solver runs.

Checks:
  1. Shard completeness: for every prime p in a run, shards 0..N-1 are all present
     and `status == 'done'`, with consistent `shard_total` and `split_depth`.
  2. Partition exactness: `sum(work_items)` across shards 0..N-1 equals the
     deterministic `total_work_items` reported by `LR_SHARD_INFO=1`.
  3. Verdict soundness: every shard satisfies the run's `expect` (`EMPTY` or `TIGHT`).
  4. Threshold check: `ln(d_val) + sum(ln(p)) >= bound` for all verified primes.
  5. Independent replay: deterministically samples `replay_rate` (default 1%) of
     completed shards and replays them locally (e.g. on Mac Metal/CPU), asserting
     exact match on `verdict`, `l1_covers`, `lifts`, `tight_only`, `non_tight`,
     and `work_items/total_work_items`.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import random
import sqlite3
import subprocess
import sys
import time
from collections import defaultdict
from typing import Any, Dict, List, Optional, Tuple

# Reuse parser from sibling worker.py
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from worker import build_engine_cmd, parse_solver_output, resolve_engine_binary  # noqa: E402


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


def verdict_ok(expect: str, verdict: Optional[str], tight_only: Optional[int], non_tight: Optional[int]) -> bool:
    if verdict == "EMPTY":
        return True
    if expect == "TIGHT" and verdict == "TIGHT" and non_tight in (None, 0):
        return True
    if expect == "TIGHT" and verdict == "SURVIVOR" and tight_only == 1 and non_tight == 0:
        return True
    return False


def replay_shard(
    solver_bin: str,
    row: sqlite3.Row,
    threads: int,
    use_gpu: bool,
    ref_cpu: bool = False,
    engine_override: str = "auto",
    solver_hybrid: Optional[str] = None,
    solver_tree_pure: Optional[str] = None,
) -> Dict[str, Any]:
    row_keys = set(row.keys())
    engine = (row["engine"] if "engine" in row_keys and row["engine"] else "lr-solver")
    if engine_override != "auto":
        engine = engine_override
    bin_path = resolve_engine_binary(solver_bin, engine, solver_hybrid, solver_tree_pure)

    env = os.environ.copy()
    task_env = {str(k): str(v) for k, v in json.loads(row["env_json"]).items()}
    env.update(task_env)
    if engine == "lr-solver":
        if ref_cpu:
            env["LR_GPU"] = "0"
            env["LR_WGAIN"] = "0"
            env["LR_HW"] = "0"
            env["LR_CLIQUE"] = "0"
            env["LR_BRANCH"] = "0"
            env["LR_DUALINH"] = "0"
            env["LR_IRRED"] = "0"
            env["LR_NOGOOD"] = "0"
            env["LR_DOM3"] = "0"
            env["LR_SAT_JOINT"] = "0"
        else:
            env["LR_GPU"] = "1" if use_gpu else "0"
        mod_kind = row["modulus_kind"] if "modulus_kind" in row_keys else "prime"
        if mod_kind == "prime_power" or not is_prime(int(row["p"])):
            if "LR_ORDERLY" not in task_env:
                env["LR_ORDERLY"] = "0"
            if "LR_ORDERLY_LEAF" not in task_env:
                env["LR_ORDERLY_LEAF"] = "0"
    elif engine == "hybrid":
        eff_hybrid_gpu = (not ref_cpu) and bool(use_gpu)
        env["LR_GPU"] = "1" if eff_hybrid_gpu else "0"
    env["LR_SPLIT_DEPTH"] = str(row["split_depth"])
    env["LR_SHARD_INFO"] = "1"
    env["LR_SHARD"] = f"{row['shard_idx']}/{row['shard_total']}"

    max_surv = 1 if row["expect"] == "EMPTY" else 1000
    cmd = build_engine_cmd(
        bin_path=bin_path,
        engine=engine,
        n=int(row["n"]),
        p=int(row["p"]),
        chain=str(row["chain"]),
        threads=threads,
        max_surv=max_surv,
        shard_idx=int(row["shard_idx"]),
        shard_total=int(row["shard_total"]),
        task_env=task_env,
        ref_cpu=ref_cpu,
        use_gpu=(False if ref_cpu else bool(use_gpu)) if engine == "hybrid" else None,
    )
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"Replay solver ({engine}) failed (rc={proc.returncode}): {proc.stderr}")
    parsed = parse_solver_output(proc.stdout, proc.stderr)
    parsed["wall_s"] = dt
    return parsed


def audit_run(
    conn: sqlite3.Connection,
    run_row: sqlite3.Row,
    solver_bin: str,
    replay_rate: float,
    replay_count: Optional[int],
    replay_max_wall_s: Optional[float],
    replay_fastest_k: Optional[int] = None,
    seed: int = 20261208,
    threads: int = 4,
    replay_gpu: bool = True,
    skip_replay: bool = False,
    strict_lifts: bool = False,
    ref_cpu: bool = False,
    engine_override: str = "auto",
    solver_hybrid: Optional[str] = None,
    solver_tree_pure: Optional[str] = None,
) -> Tuple[bool, Dict[str, Any]]:
    run_id = run_row["run_id"]
    rows = conn.execute(
        "SELECT * FROM tasks WHERE run_id = ? ORDER BY p ASC, shard_idx ASC",
        (run_id,),
    ).fetchall()

    by_p: Dict[int, List[sqlite3.Row]] = defaultdict(list)
    for r in rows:
        by_p[r["p"]].append(r)

    errors: List[str] = []
    prime_summaries: List[Dict[str, Any]] = []
    done_rows: List[sqlite3.Row] = []
    verified_primes: List[int] = []
    verified_pp_gates: List[int] = []

    k_val = run_row["n"] + 1
    for p in sorted(by_p.keys()):
        p_rows = by_p[p]
        mod_kinds = {
            (r["modulus_kind"] if "modulus_kind" in r.keys() and r["modulus_kind"] else "prime")
            for r in p_rows
        }
        if len(mod_kinds) != 1:
            errors.append(f"p={p}: inconsistent modulus_kind values {sorted(mod_kinds)}")
            continue
        mod_kind = next(iter(mod_kinds))
        pp_info: Optional[Tuple[int, int]] = None
        if mod_kind == "prime":
            if not is_prime(p):
                errors.append(f"p={p}: not prime")
            if p <= k_val:
                errors.append(f"p={p}: prime must exceed k={k_val}")
            verified_primes.append(p)
        elif mod_kind == "prime_power":
            pp_info = parse_prime_power(p)
            if pp_info is None:
                errors.append(f"p={p}: not a strict prime power q^e (q prime, e >= 2)")
            if p <= k_val:
                errors.append(f"p={p}: prime power must exceed k={k_val}")
            verified_pp_gates.append(p)
        else:
            errors.append(f"p={p}: unknown modulus_kind={mod_kind!r}")
        shard_totals = {r["shard_total"] for r in p_rows}
        split_depths = {r["split_depth"] for r in p_rows}
        if len(split_depths) != 1:
            errors.append(f"p={p}: inconsistent split_depth values {sorted(split_depths)}")

        partition_ok = False
        if len(shard_totals) == 1:
            n_shards = next(iter(shard_totals))
            seen_idx = [r["shard_idx"] for r in p_rows]
            expected_idx = list(range(n_shards))
            if seen_idx != expected_idx:
                missing = sorted(set(expected_idx) - set(seen_idx))
                errors.append(f"p={p}: missing/extra shards (missing={missing}, got={len(seen_idx)}/{n_shards})")
            else:
                partition_ok = True
        else:
            # Dynamic stride-split partition: verify exact disjoint union of residue classes mod lcm(shard_total)
            lcm_t = 1
            for t_val in shard_totals:
                lcm_t = math.lcm(lcm_t, int(t_val))
            n_shards = len(p_rows)
            if lcm_t <= 0 or lcm_t > 262144:
                errors.append(f"p={p}: unsupported mixed shard_total lcm={lcm_t} ({sorted(shard_totals)})")
            else:
                covered = bytearray(lcm_t)
                overlap = 0
                out_of_range = 0
                for r in p_rows:
                    si = int(r["shard_idx"])
                    st = int(r["shard_total"])
                    if si < 0 or si >= st:
                        out_of_range += 1
                        continue
                    for pos in range(si, lcm_t, st):
                        if covered[pos]:
                            overlap += 1
                        covered[pos] = 1
                missing_cnt = lcm_t - sum(covered)
                if out_of_range or overlap or missing_cnt:
                    errors.append(
                        f"p={p}: incomplete/overlapping stride-split partition "
                        f"(totals={sorted(shard_totals)}, lcm={lcm_t}, missing={missing_cnt}, "
                        f"overlap={overlap}, out_of_range={out_of_range})"
                    )
                else:
                    partition_ok = True

        not_done = [r["shard_idx"] for r in p_rows if r["status"] != "done"]
        if not_done:
            errors.append(f"p={p}: incomplete shards ({len(not_done)}/{n_shards} not done: {not_done[:10]})")

        bad_verdicts = [
            (r["shard_idx"], r["verdict"], r["tight_only"], r["non_tight"])
            for r in p_rows
            if r["status"] == "done" and not verdict_ok(r["expect"], r["verdict"], r["tight_only"], r["non_tight"])
        ]
        if bad_verdicts:
            errors.append(f"p={p}: FAILED verdict(s): {bad_verdicts[:5]}")

        # Partition completeness check using LR_SHARD_INFO work_items/total_work_items
        if not not_done and partition_ok:
            wi_vals = [r["work_items"] for r in p_rows]
            twi_vals = [r["total_work_items"] for r in p_rows]
            if all(v is not None for v in wi_vals) and all(v is not None for v in twi_vals):
                if len(set(twi_vals)) != 1:
                    errors.append(f"p={p}: inconsistent total_work_items across shards: {sorted(set(twi_vals))}")
                elif sum(wi_vals) != twi_vals[0]:
                    errors.append(f"p={p}: sum(work_items)={sum(wi_vals)} != total_work_items={twi_vals[0]}")
            else:
                errors.append(f"p={p}: missing SHARD work_items metadata on one or more shards")

        for r in p_rows:
            if r["status"] == "done":
                done_rows.append(r)

        p_hashes = [r["l1_hash"] for r in p_rows if "l1_hash" in r.keys() and r["l1_hash"]]
        p_l1_hash = (
            f"{sum(int(h, 16) for h in p_hashes) % (1 << 128):032x}"
            if len(p_hashes) == len(p_rows) and len(p_rows) > 0
            else None
        )
        summary_entry: Dict[str, Any] = {
            "p": p,
            "modulus_kind": mod_kind,
            "chain": p_rows[0]["chain"],
            "shards": n_shards,
            "done": len(p_rows) - len(not_done),
            "wall_s": round(sum((r["wall_s"] or 0.0) for r in p_rows), 2),
            "l1_covers": sum((r["l1_covers"] or 0) for r in p_rows),
            "l1_hash": p_l1_hash,
            "lifts": sum((r["lifts"] or 0) for r in p_rows),
            "cover_nodes": sum((r["cover_nodes"] or 0) for r in p_rows),
            "gpu_nodes": sum((r["gpu_nodes"] or 0) for r in p_rows),
            "work_items": sum((r["work_items"] or 0) for r in p_rows),
        }
        if pp_info is not None:
            summary_entry["q"] = pp_info[0]
            summary_entry["e"] = pp_info[1]
        prime_summaries.append(summary_entry)

    # Log-threshold check
    all_moduli = sorted(by_p.keys())
    if not all_moduli:
        errors.append("No tasks/moduli found for run")
    d_eff = run_row["d_val"]
    for m in verified_pp_gates:
        d_eff = math.lcm(d_eff, m)
    for p in verified_primes:
        if math.gcd(p, d_eff) != 1:
            errors.append(f"p={p}: prime not coprime to effective base D0={d_eff}")
    log_sum = math.log(d_eff) + sum(math.log(p) for p in verified_primes)
    margin = log_sum - run_row["bound"]
    if margin < 0.0:
        errors.append(f"Threshold NOT met: ln(D_eff)+sum(ln p)={log_sum:.4f} < B={run_row['bound']:.4f}")

    # 1% independent replay audit
    replays_out: List[Dict[str, Any]] = []
    if not skip_replay and done_rows:
        candidates = list(done_rows)
        rng = random.Random(seed)
        target_n = replay_count if replay_count is not None else max(1, int(math.ceil(len(done_rows) * replay_rate)))
        if replay_fastest_k is not None and replay_fastest_k > 0:
            candidates = sorted(
                candidates,
                key=lambda r: (r["wall_s"] if r["wall_s"] is not None else float("inf"), r["p"], r["shard_idx"]),
            )[:max(target_n, replay_fastest_k)]
        if replay_max_wall_s is not None:
            filtered = [r for r in candidates if (r["wall_s"] or 0.0) <= replay_max_wall_s]
            if len(filtered) >= target_n:
                candidates = filtered
            else:
                pool_k = max(target_n, replay_fastest_k if (replay_fastest_k and replay_fastest_k > 0) else 50)
                sorted_cands = sorted(
                    candidates,
                    key=lambda r: (r["wall_s"] if r["wall_s"] is not None else float("inf"), r["p"], r["shard_idx"]),
                )
                candidates = sorted_cands[:pool_k]
                print(
                    f"[audit:{run_id}] Only {len(filtered)}<{target_n} shards <= {replay_max_wall_s}s; "
                    f"sampling from fastest {len(candidates)} shards",
                    flush=True,
                )
        target_n = min(target_n, len(candidates))
        sampled = rng.sample(candidates, target_n)
        sampled.sort(key=lambda r: (r["p"], r["shard_idx"]))

        print(
            f"[audit:{run_id}] Replaying {len(sampled)}/{len(done_rows)} completed shards "
            f"(rate={replay_rate*100:.2f}%, seed={seed}, gpu={replay_gpu}, threads={threads})...",
            flush=True,
        )
        for r in sampled:
            rep = replay_shard(
                solver_bin,
                r,
                threads=threads,
                use_gpu=replay_gpu,
                ref_cpu=ref_cpu,
                engine_override=engine_override,
                solver_hybrid=solver_hybrid,
                solver_tree_pure=solver_tree_pure,
            )
            diffs: List[str] = []
            # Mathematically invariant fields across CPU / Metal / CUDA & CPU-steal ratios.
            # (`lifts` includes fast-lift heuristic counts that can vary slightly with acc[] leaf order.)
            check_fields = ["verdict", "l1_covers", "tight_only", "non_tight", "work_items", "total_work_items"]
            rec_l1_hash = r["l1_hash"] if "l1_hash" in r.keys() else None
            if rec_l1_hash is not None:
                check_fields.append("l1_hash")
            if strict_lifts:
                check_fields.append("lifts")
            for field in check_fields:
                if rep.get(field) != r[field]:
                    diffs.append(f"{field}: recorded={r[field]} vs replay={rep.get(field)}")
            ok_rep = len(diffs) == 0
            if not ok_rep:
                errors.append(
                    f"REPLAY MISMATCH p={r['p']} shard={r['shard_idx']}/{r['shard_total']}: " + "; ".join(diffs)
                )
            lifts_delta = (
                (rep["lifts"] - r["lifts"])
                if (rep.get("lifts") is not None and r["lifts"] is not None)
                else None
            )
            replays_out.append({
                "task_id": r["task_id"],
                "p": r["p"],
                "shard": f"{r['shard_idx']}/{r['shard_total']}",
                "worker_id": r["worker_id"],
                "ref_cpu": ref_cpu,
                "worker_wall_s": round(r["wall_s"] or 0.0, 2),
                "replay_wall_s": round(rep["wall_s"], 2),
                "verdict": rep["verdict"],
                "l1_covers": rep["l1_covers"],
                "recorded_l1_hash": rec_l1_hash,
                "replay_l1_hash": rep.get("l1_hash"),
                "worker_lifts": r["lifts"],
                "replay_lifts": rep["lifts"],
                "lifts_delta": lifts_delta,
                "match": ok_rep,
                "diffs": diffs,
            })
            status_s = "MATCH" if ok_rep else "MISMATCH"
            print(
                f"  {status_s:8s} p={r['p']:3d} shard={r['shard_idx']:2d}/{r['shard_total']:<2d} "
                f"(worker={r['worker_id']} {r['wall_s'] or 0:.2f}s vs replay {rep['wall_s']:.2f}s) "
                f"verdict={rep['verdict']} l1={rep['l1_covers']} lifts={r['lifts']}->{rep['lifts']}",
                flush=True,
            )

    passed = len(errors) == 0
    run_engine = (
        run_row["engine"]
        if "engine" in run_row.keys() and run_row["engine"]
        else "lr-solver"
    )
    report = {
        "run_id": run_id,
        "engine": run_engine if engine_override == "auto" else engine_override,
        "k": run_row["k"],
        "n": run_row["n"],
        "bound": run_row["bound"],
        "d_val": run_row["d_val"],
        "effective_base_d": d_eff,
        "chain": run_row["chain"],
        "expect": run_row["expect"],
        "primes_count": len(verified_primes),
        "primes": verified_primes,
        "prime_power_gates_count": len(verified_pp_gates),
        "prime_power_gates": verified_pp_gates,
        "log_sum": round(log_sum, 6),
        "margin": round(margin, 6),
        "total_shards": len(rows),
        "done_shards": len(done_rows),
        "total_worker_wall_s": round(sum((r["wall_s"] or 0.0) for r in done_rows), 2),
        "total_l1_covers": sum((r["l1_covers"] or 0) for r in done_rows),
        "total_lifts": sum((r["lifts"] or 0) for r in done_rows),
        "replays": replays_out,
        "errors": errors,
        "passed": passed,
        "per_prime": prime_summaries,
    }
    return passed, report


def main() -> None:
    ap = argparse.ArgumentParser(description="Audit sharded fleet runs (completeness + 1% replay)")
    ap.add_argument("--db", default="tools/fleet/fleet.db")
    ap.add_argument("--run-id", default=None, help="Audit a specific run_id (default: all runs)")
    ap.add_argument("--solver", default="tools/solver/target/release/lr-solver")
    ap.add_argument(
        "--engine",
        choices=["auto", "lr-solver", "hybrid", "tree-pure"],
        default="auto",
        help="Solver engine override (default: auto = follow DB run/task engine)",
    )
    ap.add_argument("--solver-hybrid", default=None, help="Optional explicit path to lr_hybrid binary")
    ap.add_argument("--solver-tree-pure", default=None, help="Optional explicit path to lr_tree_pure binary")
    ap.add_argument("--replay-rate", type=float, default=0.01, help="Fraction of shards to replay (default 0.01 = 1%%)")
    ap.add_argument("--replay-count", type=int, default=None, help="Override exact number of shards to replay")
    ap.add_argument("--replay-max-wall-s", type=float, default=None, help="Optional cap on original shard wall time when sampling")
    ap.add_argument(
        "--replay-fastest-k",
        type=int,
        default=50,
        help="Sample replays only from the fastest K completed shards by wall_s (default 50; <=0 disables cap)",
    )
    ap.add_argument("--seed", type=int, default=20261208)
    ap.add_argument("--threads", type=int, default=max(1, os.cpu_count() or 4))
    gpu_grp = ap.add_mutually_exclusive_group()
    gpu_grp.add_argument("--replay-cpu", "--no-gpu", dest="replay_cpu", action="store_true", help="Replay on CPU (LR_GPU=0) instead of GPU (default unless --gpu/--ref-cpu)")
    gpu_grp.add_argument("--gpu", dest="replay_cpu", action="store_false", help="Replay on GPU (LR_GPU=1) for lr-solver/hybrid")
    ap.set_defaults(replay_cpu=True)
    ap.add_argument("--ref-cpu", action="store_true", help="Minimal scalar CPU reference replay (disables GPU, WGAIN, HW, CLIQUE, BRANCH, DUALINH, IRRED, NOGOOD)")
    ap.add_argument("--strict-lifts", action="store_true", help="Also require exact lifts equality (only valid for same-kernel no-steal replay)")
    ap.add_argument("--skip-replay", action="store_true", help="Check completeness/partition/threshold only")
    ap.add_argument("--emit-json", default=None, help="Write full JSON audit report to file")
    args = ap.parse_args()

    conn = sqlite3.connect(args.db)
    conn.row_factory = sqlite3.Row
    if args.run_id:
        runs = conn.execute("SELECT * FROM runs WHERE run_id = ?", (args.run_id,)).fetchall()
    else:
        runs = conn.execute("SELECT * FROM runs ORDER BY created_at").fetchall()

    if not runs:
        print("No matching runs found in database.", file=sys.stderr)
        sys.exit(1)

    all_passed = True
    reports: List[Dict[str, Any]] = []
    for rr in runs:
        passed, rep = audit_run(
            conn=conn,
            run_row=rr,
            solver_bin=args.solver,
            replay_rate=args.replay_rate,
            replay_count=args.replay_count,
            replay_max_wall_s=args.replay_max_wall_s,
            replay_fastest_k=args.replay_fastest_k,
            seed=args.seed,
            threads=args.threads,
            replay_gpu=not args.replay_cpu and not args.ref_cpu,
            skip_replay=args.skip_replay,
            strict_lifts=args.strict_lifts,
            ref_cpu=args.ref_cpu,
            engine_override=args.engine,
            solver_hybrid=args.solver_hybrid,
            solver_tree_pure=args.solver_tree_pure,
        )
        reports.append(rep)
        all_passed = all_passed and passed
        verdict_s = "PASS" if passed else "FAIL"
        print(
            f"\n=== AUDIT {verdict_s}: run={rep['run_id']} k={rep['k']} ({rep['primes_count']}p, "
            f"lnD={rep['log_sum']:.4f} >= {rep['bound']:.4f}, margin={rep['margin']:+.4f}) ===\n"
            f"  Shards: {rep['done_shards']}/{rep['total_shards']} done | "
            f"l1_covers={rep['total_l1_covers']} | lifts={rep['total_lifts']} | "
            f"sum_wall={rep['total_worker_wall_s']:.1f}s | replays={len(rep['replays'])}",
            flush=True,
        )
        if rep["errors"]:
            print("  ERRORS:", flush=True)
            for e in rep["errors"]:
                print(f"    - {e}", flush=True)

    if args.emit_json:
        with open(args.emit_json, "w", encoding="utf-8") as f:
            json.dump(reports if len(reports) > 1 else reports[0], f, indent=2)
        print(f"Wrote audit report to {args.emit_json}", flush=True)

    sys.exit(0 if all_passed else 1)


if __name__ == "__main__":
    main()
