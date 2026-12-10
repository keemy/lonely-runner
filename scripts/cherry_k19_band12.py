#!/usr/bin/env python3
"""Two-stage k=19 (n=18) small-prime cherry probe & full closure runner.

Stages:
  --stage probe : Stratified 4-shard probe on p in {53, 71, 73, 79, 83, 89}
                  using lr_tree_pure (10T, 15s cap) and lr_hybrid --gpu on {79, 83, 89} (10s cap).
                  Writes ideas/lists/k19_cherry_probe.json and prints summary table.
  --stage close : Closes p=31 first, then any unobstructed prime from Stage 1 with ETA <= 90m
                  (within 3.5h cumulative Mac budget), runs 2-shard 1T --no-wgain parity checks,
                  runs lr-wbounds pick-primes (Track G_deg2 B=578.9772), and writes
                  ideas/lists/k19_cherry_closures.json and ideas/RESULTS_k19_cherries.md.
"""

import argparse
import json
import math
import os
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LR_TREE_PURE = os.path.join(REPO_ROOT, "tools/solver/target/release/lr_tree_pure")
LR_HYBRID = os.path.join(REPO_ROOT, "tools/solver/target/release/lr_hybrid")
LR_WBOUNDS = os.path.join(REPO_ROOT, "tools/wbounds/target/release/lr-wbounds")

PROBE_JSON = os.path.join(REPO_ROOT, "ideas/lists/k19_cherry_probe.json")
CLOSURES_JSON = os.path.join(REPO_ROOT, "ideas/lists/k19_cherry_closures.json")
RESULTS_MD = os.path.join(REPO_ROOT, "ideas/RESULTS_k19_cherries.md")

K_VAL = 19
N_VAL = 18
TRACK_G_BOUND = 578.9772
D0_BASE_LCM = 232792560
PP_MULT_W11 = 410400  # [125, 243, 361, 512] over baseLcm(18)

PROBE_PRIMES = [53, 71, 73, 79, 83, 89]
HYBRID_PRIMES = [79, 83, 89]
STRAT_SHARDS = [0, 32, 64, 96]
SHARD_TOTAL = 128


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
        return proc.returncode, data, elapsed, combined[-1000:]
    except subprocess.TimeoutExpired as exc:
        elapsed = time.monotonic() - t0
        out = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        data = parse_last_json(out + "\n" + err)
        return -1, data, elapsed, "HARD_TIMEOUT"


def run_tree_pure(
    p: int,
    threads: int = 10,
    max_e: int = 7,
    shard: Optional[str] = None,
    timeout_ms: Optional[int] = None,
    no_wgain: bool = False,
) -> Dict[str, Any]:
    cmd = [LR_TREE_PURE, str(N_VAL), str(p), "--threads", str(threads), "--max-e", str(max_e)]
    if shard is not None:
        cmd += ["--shard", shard]
    if timeout_ms is not None:
        cmd += ["--timeout-ms", str(timeout_ms)]
    else:
        cmd += ["--timeout-ms", "10800000"]
    if no_wgain:
        cmd += ["--no-wgain"]
    hard_s = (timeout_ms / 1000.0 + 30.0) if timeout_ms is not None else None
    rc, data, elapsed, tail = run_solver(cmd, hard_timeout_s=hard_s)
    if data is None:
        return {
            "engine": "lr_tree_pure",
            "p": p,
            "shard": shard or "0/1",
            "threads": threads,
            "no_wgain": no_wgain,
            "rc": rc,
            "verdict": "HARD_TIMEOUT" if rc == -1 else "PARSE_ERROR",
            "wall_s": round(elapsed, 3),
            "nodes": 0,
            "l1_covers": 0,
            "l1_hash": "",
            "survivors": 0,
            "tail": tail,
        }
    return {
        "engine": "lr_tree_pure",
        "p": p,
        "shard": shard or "0/1",
        "threads": threads,
        "no_wgain": no_wgain,
        "rc": rc,
        "verdict": data.get("verdict", "UNKNOWN"),
        "wall_s": round(float(data.get("wall_ms", elapsed * 1000.0)) / 1000.0, 4),
        "nodes": int(data.get("nodes", 0)),
        "l1_covers": int(data.get("l1_covers", 0)),
        "l1_hash": str(data.get("l1_hash", "")),
        "survivors": int(data.get("survivors", 0)),
        "work_items": int(data.get("work_items", 0)),
        "total_work_items": int(data.get("total_work_items", 0)),
        "q0": int(data.get("q0", 0)),
        "max_e": int(data.get("max_e", max_e)),
    }


def run_hybrid(
    p: int,
    threads: int = 10,
    gpu: bool = True,
    shard: Optional[str] = None,
    timeout_ms: Optional[int] = None,
    no_wgain: bool = False,
) -> Dict[str, Any]:
    cmd = [LR_HYBRID, str(N_VAL), str(p), "--threads", str(threads)]
    if gpu:
        cmd += ["--gpu"]
    else:
        cmd += ["--no-gpu"]
    if shard is not None:
        cmd += ["--shard", shard]
    if timeout_ms is not None:
        cmd += ["--timeout-ms", str(timeout_ms)]
    else:
        cmd += ["--timeout-ms", "10800000"]
    if no_wgain:
        cmd += ["--no-wgain"]
    hard_s = (timeout_ms / 1000.0 + 30.0) if timeout_ms is not None else None
    rc, data, elapsed, tail = run_solver(cmd, hard_timeout_s=hard_s)
    if data is None:
        return {
            "engine": "lr_hybrid_gpu" if gpu else "lr_hybrid_cpu",
            "p": p,
            "shard": shard or "0/1",
            "threads": threads,
            "gpu": gpu,
            "no_wgain": no_wgain,
            "rc": rc,
            "verdict": "HARD_TIMEOUT" if rc == -1 else "PARSE_ERROR",
            "wall_s": round(elapsed, 3),
            "nodes": 0,
            "l1_covers": 0,
            "l1_hash": "",
            "survivors": 0,
            "tail": tail,
        }
    return {
        "engine": "lr_hybrid_gpu" if gpu else "lr_hybrid_cpu",
        "p": p,
        "shard": shard or "0/1",
        "threads": threads,
        "gpu": gpu,
        "no_wgain": no_wgain,
        "rc": rc,
        "verdict": data.get("verdict", "UNKNOWN"),
        "wall_s": round(float(data.get("wall_ms", elapsed * 1000.0)) / 1000.0, 4),
        "nodes": int(data.get("cover_nodes", 0)),
        "l1_covers": int(data.get("l1_covers", 0)),
        "census_covers": int(data.get("census_covers", 0)),
        "tree_covers": int(data.get("tree_covers", 0)),
        "phase1_s": round(float(data.get("phase1_ms", 0.0)) / 1000.0, 4),
        "phase2_s": round(float(data.get("phase2_ms", 0.0)) / 1000.0, 4),
        "l1_hash": str(data.get("l1_hash", "")),
        "survivors": int(data.get("survivors", 0)),
        "work_items": int(data.get("work_items", 0)),
        "total_work_items": int(data.get("total_work_items", 0)),
    }


def summarize_probe(p: int, engine: str, shard_runs: List[Dict[str, Any]]) -> Dict[str, Any]:
    saw_surv = any(r["verdict"] == "SURVIVOR" and r["survivors"] > 0 for r in shard_runs)
    n_done = sum(1 for r in shard_runs if r["verdict"] in ("EMPTY", "TIGHT"))
    n_to = sum(1 for r in shard_runs if "TIMEOUT" in r["verdict"])
    mean_wall_s = sum(r["wall_s"] for r in shard_runs) / max(1, len(shard_runs))
    est_full_s = mean_wall_s * SHARD_TOTAL
    if saw_surv:
        status = "NON_TIGHT_SURVIVOR"
    elif n_to == 0 and n_done == len(shard_runs):
        status = "UNOBSTRUCTED_EXACT_ETA"
    elif n_done > 0:
        status = "UNOBSTRUCTED_LOWER_BOUND"
    else:
        status = "ALL_TIMEOUT"
    return {
        "p": p,
        "nats": round(math.log(p), 4),
        "engine": engine,
        "status": status,
        "shards_completed": n_done,
        "shards_timeout": n_to,
        "shards_total_probed": len(shard_runs),
        "mean_shard_s": round(mean_wall_s, 3),
        "est_full_s": round(est_full_s, 1),
        "est_full_min": round(est_full_s / 60.0, 2),
        "is_lower_bound": n_to > 0,
        "shards": shard_runs,
    }


def stage_probe(threads: int) -> None:
    print(f"=== Stage 1: k={K_VAL} (n={N_VAL}) Stratified Probe (threads={threads}) ===", flush=True)
    results: Dict[str, Any] = {
        "meta": {
            "k": K_VAL,
            "n": N_VAL,
            "threads": threads,
            "shard_total": SHARD_TOTAL,
            "strat_shards": STRAT_SHARDS,
            "timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
        },
        "tree_pure": [],
        "hybrid_gpu": [],
    }

    for p in PROBE_PRIMES:
        shard_runs: List[Dict[str, Any]] = []
        print(f"\n[lr_tree_pure] k=19 p={p} (+{math.log(p):.2f} nats):", flush=True)
        for s in STRAT_SHARDS:
            r = run_tree_pure(p, threads=threads, max_e=7, shard=f"{s}/{SHARD_TOTAL}", timeout_ms=15000)
            shard_runs.append(r)
            print(
                f"  shard {s:2d}/{SHARD_TOTAL}: {r['verdict']:10s} wall={r['wall_s']:6.2f}s "
                f"nodes={r['nodes']:10d} l1={r['l1_covers']:8d} surv={r['survivors']}",
                flush=True,
            )
            if r["verdict"] == "SURVIVOR" and r["survivors"] > 0:
                print(f"  -> early stop p={p}: NON_TIGHT_SURVIVOR", flush=True)
                break
        results["tree_pure"].append(summarize_probe(p, "lr_tree_pure", shard_runs))

    for p in HYBRID_PRIMES:
        shard_runs = []
        print(f"\n[lr_hybrid --gpu] k=19 p={p} (+{math.log(p):.2f} nats):", flush=True)
        for s in STRAT_SHARDS:
            r = run_hybrid(p, threads=threads, gpu=True, shard=f"{s}/{SHARD_TOTAL}", timeout_ms=10000)
            shard_runs.append(r)
            print(
                f"  shard {s:2d}/{SHARD_TOTAL}: {r['verdict']:10s} wall={r['wall_s']:6.2f}s "
                f"l1={r['l1_covers']:8d} tree={r.get('tree_covers', 0):6d} surv={r['survivors']}",
                flush=True,
            )
            if r["verdict"] == "SURVIVOR" and r["survivors"] > 0:
                print(f"  -> early stop p={p}: NON_TIGHT_SURVIVOR", flush=True)
                break
        results["hybrid_gpu"].append(summarize_probe(p, "lr_hybrid_gpu", shard_runs))

    os.makedirs(os.path.dirname(PROBE_JSON), exist_ok=True)
    with open(PROBE_JSON, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    print("\n=== Stage 1 Probe Summary Table ===", flush=True)
    print("| p | +nats | Engine | Status | Done/4 | Mean Shard | Est. Full Tree |", flush=True)
    print("|---:|---:|---|---|---:|---:|---:|", flush=True)
    for rec in results["tree_pure"] + results["hybrid_gpu"]:
        prefix = "> " if rec["is_lower_bound"] else ""
        est_str = "N/A (surv)" if rec["status"] == "NON_TIGHT_SURVIVOR" else f"{prefix}{rec['est_full_min']:.1f} min"
        print(
            f"| {rec['p']} | +{rec['nats']:.2f} | {rec['engine']} | {rec['status']} | "
            f"{rec['shards_completed']}/{rec['shards_total_probed']} | {rec['mean_shard_s']:.2f}s | {est_str} |",
            flush=True,
        )
    print(f"\nSaved probe JSON -> {PROBE_JSON}", flush=True)


def run_parity_checks(p: int, engine: str, threads: int) -> List[Dict[str, Any]]:
    checks: List[Dict[str, Any]] = []
    # Pick 2 fast shards (use /256 or /128 so 1T --no-wgain finishes quickly)
    shard_den = 256 if p == 31 else 128
    shard_ids = [0, shard_den // 2]
    for sid in shard_ids:
        sh = f"{sid}/{shard_den}"
        if engine == "lr_tree_pure":
            fast = run_tree_pure(p, threads=threads, max_e=7, shard=sh, timeout_ms=120000, no_wgain=False)
            ref = run_tree_pure(p, threads=1, max_e=7, shard=sh, timeout_ms=300000, no_wgain=True)
        else:
            fast = run_hybrid(p, threads=threads, gpu=True, shard=sh, timeout_ms=120000, no_wgain=False)
            ref = run_hybrid(p, threads=1, gpu=False, shard=sh, timeout_ms=300000, no_wgain=True)
        match = (
            fast["verdict"] == ref["verdict"]
            and fast["l1_covers"] == ref["l1_covers"]
            and fast["l1_hash"] == ref["l1_hash"]
            and fast["verdict"] in ("EMPTY", "TIGHT")
        )
        rec = {
            "p": p,
            "engine": engine,
            "shard": sh,
            "fast_verdict": fast["verdict"],
            "ref_verdict": ref["verdict"],
            "fast_l1": fast["l1_covers"],
            "ref_l1": ref["l1_covers"],
            "fast_hash": fast["l1_hash"],
            "ref_hash": ref["l1_hash"],
            "fast_s": fast["wall_s"],
            "ref_s": ref["wall_s"],
            "bit_exact_match": match,
        }
        checks.append(rec)
        print(
            f"  [parity] p={p} {engine} shard={sh}: match={match} "
            f"verdict={fast['verdict']}/{ref['verdict']} l1={fast['l1_covers']}/{ref['l1_covers']} "
            f"hash={fast['l1_hash'][:12]}",
            flush=True,
        )
    return checks


def run_wbounds_track_g(closed_extras: List[int]) -> Dict[str, Any]:
    all_extras = sorted(set([37] + closed_extras))
    extras_csv = ",".join(str(x) for x in all_extras)
    cmd = [
        LR_WBOUNDS,
        "pick-primes",
        "--k", str(K_VAL),
        "--bound", str(TRACK_G_BOUND),
        "--d", str(D0_BASE_LCM),
        "--p-min", "127",
        "--extras", extras_csv,
        "--exclude", "139,229,233",
        "--pp-mult", str(PP_MULT_W11),
    ]
    proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True)
    out = proc.stdout.strip()
    return {
        "cmd": " ".join(cmd),
        "rc": proc.returncode,
        "extras": all_extras,
        "verify_pass": "verify_log_bound_cert_sub: PASS" in out,
        "raw": out,
    }


def write_results_md(probe: Dict[str, Any], closures: Dict[str, Any]) -> None:
    lines: List[str] = []
    lines.append("# `k = 19` (`n = 18`, Track `G_deg2`) Band-1/2 Small-Prime Cherry Probe & Closures")
    lines.append("")
    lines.append(f"**Track `G_deg2` Bound:** `B = {TRACK_G_BOUND}`, `D₀ = {D0_BASE_LCM}` (`baseLcm(18)`), Wave 11 PP `[125, 243, 361, 512]` (`pp_mult = {PP_MULT_W11}`).")
    lines.append("")
    lines.append("## 1. Stage 1 Stratified Probe (`4/128` shards, `10T`)")
    lines.append("")
    lines.append("| Prime `p` | `+nats` | Engine | Status | Done/4 | Mean Shard | Est. Full Tree |")
    lines.append("|---:|---:|---|---|---:|---:|---:|")
    for rec in probe.get("tree_pure", []) + probe.get("hybrid_gpu", []):
        prefix = "> " if rec["is_lower_bound"] else ""
        est_str = "N/A (surv)" if rec["status"] == "NON_TIGHT_SURVIVOR" else f"{prefix}{rec['est_full_min']:.1f} min"
        lines.append(
            f"| `{rec['p']}` | `+{rec['nats']:.2f}` | `{rec['engine']}` | `{rec['status']}` | "
            f"{rec['shards_completed']}/{rec['shards_total_probed']} | `{rec['mean_shard_s']:.2f}s` | `{est_str}` |"
        )
    lines.append("")
    lines.append("## 2. Stage 2 Full Closures & Scalar `1T --no-wgain` Parity")
    lines.append("")
    lines.append("| Prime `p` | `+nats` | Engine | Verdict | Wall Time | `l1_covers` | 128-bit `l1_hash` | 2-Shard `1T` Parity |")
    lines.append("|---:|---:|---|---|---:|---:|---|---|")
    for c in closures.get("closures", []):
        p_ok = sum(1 for x in c.get("parity", []) if x["bit_exact_match"])
        p_tot = len(c.get("parity", []))
        lines.append(
            f"| `{c['p']}` | `+{math.log(c['p']):.2f}` | `{c['engine']}` | **`{c['verdict']}`** | "
            f"`{c['wall_s']/60.0:.2f}m` (`{c['wall_s']:.1f}s`) | `{c['l1_covers']:,}` | `{c['l1_hash']}` | **`{p_ok}/{p_tot}` MATCH** |"
        )
    lines.append("")
    wb = closures.get("wbounds_track_g")
    if wb:
        lines.append("## 3. Updated `k = 19` Track `G_deg2` Budget (`lr-wbounds pick-primes`)")
        lines.append("")
        lines.append("```")
        lines.append(wb["raw"])
        lines.append("```")
        lines.append("")
    with open(RESULTS_MD, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    print(f"Wrote report -> {RESULTS_MD}", flush=True)


def stage_close(threads: int, max_single_min: float = 90.0, max_total_hours: float = 3.5) -> None:
    if not os.path.exists(PROBE_JSON):
        print(f"ERROR: {PROBE_JSON} not found; run --stage probe first.", file=sys.stderr)
        sys.exit(2)
    with open(PROBE_JSON, "r", encoding="utf-8") as f:
        probe = json.load(f)

    # Build closure queue: p=31 first, then qualifying unobstructed primes <= max_single_min
    queue: List[Tuple[int, str, float]] = [(31, "lr_tree_pure", 25.0)]
    best_by_p: Dict[int, Tuple[str, float]] = {}
    for rec in probe.get("tree_pure", []) + probe.get("hybrid_gpu", []):
        if rec["status"] == "UNOBSTRUCTED_EXACT_ETA" and rec["est_full_min"] <= max_single_min:
            p = int(rec["p"])
            est = float(rec["est_full_min"])
            if p not in best_by_p or est < best_by_p[p][1]:
                best_by_p[p] = (str(rec["engine"]), est)
    for p in sorted(best_by_p.keys(), key=lambda x: best_by_p[x][1]):
        eng, est = best_by_p[p]
        queue.append((p, eng, est))

    print(f"=== Stage 2: k={K_VAL} Full Closure Queue ({len(queue)} primes, threads={threads}) ===", flush=True)
    for p, eng, est in queue:
        print(f"  queued p={p} via {eng} (est ~{est:.1f} min)", flush=True)

    closures_data: Dict[str, Any] = {
        "meta": {
            "k": K_VAL,
            "n": N_VAL,
            "threads": threads,
            "max_single_min": max_single_min,
            "max_total_hours": max_total_hours,
            "started_at": time.strftime("%Y-%m-%d %H:%M:%S"),
        },
        "queue": [{"p": p, "engine": eng, "est_min": est} for p, eng, est in queue],
        "closures": [],
        "wbounds_track_g": None,
    }

    t_start = time.monotonic()
    closed_ok: List[int] = []

    for p, eng, est in queue:
        elapsed_h = (time.monotonic() - t_start) / 3600.0
        if elapsed_h >= max_total_hours:
            print(f"Stopping queue: elapsed {elapsed_h:.2f}h >= budget {max_total_hours:.2f}h", flush=True)
            break
        print(f"\n>>> Closing k=19 p={p} via {eng} (est ~{est:.1f}m, elapsed={elapsed_h*60:.1f}m)...", flush=True)
        if eng == "lr_tree_pure":
            res = run_tree_pure(p, threads=threads, max_e=7, shard=None, timeout_ms=None, no_wgain=False)
        else:
            res = run_hybrid(p, threads=threads, gpu=True, shard=None, timeout_ms=None, no_wgain=False)
        print(
            f"<<< p={p} DONE: verdict={res['verdict']} wall={res['wall_s']:.2f}s "
            f"({res['wall_s']/60.0:.2f}m) l1={res['l1_covers']} hash={res['l1_hash']} surv={res['survivors']}",
            flush=True,
        )
        parity: List[Dict[str, Any]] = []
        if res["verdict"] in ("EMPTY", "TIGHT") and res["survivors"] == 0:
            parity = run_parity_checks(p, eng, threads)
            if all(x["bit_exact_match"] for x in parity):
                closed_ok.append(p)
        res["parity"] = parity
        closures_data["closures"].append(res)
        with open(CLOSURES_JSON, "w", encoding="utf-8") as f:
            json.dump(closures_data, f, indent=2)

    closures_data["wbounds_track_g"] = run_wbounds_track_g(closed_ok)
    closures_data["meta"]["finished_at"] = time.strftime("%Y-%m-%d %H:%M:%S")
    closures_data["meta"]["total_elapsed_s"] = round(time.monotonic() - t_start, 2)
    with open(CLOSURES_JSON, "w", encoding="utf-8") as f:
        json.dump(closures_data, f, indent=2)
    write_results_md(probe, closures_data)
    print(f"\nStage 2 finished. Closed & parity-verified: {closed_ok}", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--stage", choices=["probe", "close"], required=True)
    ap.add_argument("--threads", type=int, default=10)
    ap.add_argument("--max-single-min", type=float, default=90.0)
    ap.add_argument("--max-total-hours", type=float, default=3.5)
    args = ap.parse_args()
    if args.stage == "probe":
        stage_probe(args.threads)
    else:
        stage_close(args.threads, args.max_single_min, args.max_total_hours)


if __name__ == "__main__":
    main()
