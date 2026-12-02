#!/usr/bin/env python3
"""Screen candidate sieve primes for Lean k (n = k-1 moving runners) before a proof run.

For each prime p and each candidate chain (in order):
  1. `lr-solver knuth` (O4) -> level-1 node estimate (cost model).
  2. `lr-solver klift` -> importance-sampled lift/survivor estimate. Any sampled survivor
     (E-mode) / non-tight survivor (B-mode) is a concrete improper tuple => definitive FAIL.
  3. If the estimated full solve fits in --solve-budget seconds, run `lr-solver solve`
     (orderly O4+LEAF: screening only, NOT a Lean certificate run) for a definitive verdict.

Modes:
  E : chain must contain the factors of K = n+1; verdict EMPTY needed (rustEmptyLog).
  B : K prime, chain coprime to K; verdict tight-only needed (rustTightLog) AND linPatterns(p, K).

Results are appended as JSON lines to ideas/lists/k{k}.jsonl (resumable: done (p, chain) pairs
are skipped). Verdicts:
  EMPTY / TIGHT     completed full solve, chain usable (screening run, orderly on)
  FAIL              concrete (non-tight) survivor found (klift or solve)
  LIKELY            klift found nothing, full solve over budget (not verified)
  TIMEOUT           full solve attempted, hit timeout without a failing survivor
  NOLP              B-mode prime with linPatterns(p, K) = false (unusable in Lean today)
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOLVER = ROOT / "tools" / "solver" / "target" / "release" / "lr-solver"
OUT = ROOT / "ideas" / "lists"


def is_prime(p: int) -> bool:
    return p > 1 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def lin_patterns(p: int, K: int) -> bool:
    return all(
        any(all(K * ((r * (i + 1)) % p) // p == (a * (i + 1)) % K for i in range(K - 1)) for r in range(p))
        for a in range(K)
    )


def env_orderly() -> dict:
    e = os.environ.copy()
    e["LR_ORDERLY"] = "4"
    e["LR_ORDERLY_LEAF"] = "1"
    return e


def run(cmd: list[str], timeout: float | None = None) -> str:
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, env=env_orderly(), timeout=timeout)
    except subprocess.TimeoutExpired:
        return "HARDTIMEOUT"
    return (r.stdout or "") + (r.stderr or "")


def fnum(s: str, key: str) -> float | None:
    m = re.search(rf"\b{key}=([-+0-9.eE]+)", s)
    return float(m.group(1)) if m else None


def knuth(n: int, p: int, threads: int, probes: int) -> float:
    out = run([str(SOLVER), "knuth", str(n), str(p), str(probes), str(threads)])
    v = fnum(out, "nodes")
    return v if v is not None else float("nan")


def klift(n: int, p: int, chain: str, probes: int, threads: int, timeout: float = 600.0) -> dict:
    # klift evaluates the full lift chain on every sampled leaf; at small p / large n that can take
    # hours (n=17 p=61 [2,3,3] ran >10 h). A hard timeout is reported as klift_timeout (no verdict).
    out = run([str(SOLVER), "klift", str(n), str(p), chain, str(probes), str(threads)], timeout=timeout)
    if out == "HARDTIMEOUT":
        return {"surv": 0.0, "non_tight": 0.0, "lift_core_s": float("inf"), "l1_canon": 0.0,
                "klift_raw": "HARDTIMEOUT", "klift_timeout": True}
    return {
        "surv": fnum(out, "surv") or 0.0,
        "non_tight": fnum(out, "non_tight") or 0.0,
        "lift_core_s": fnum(out, "lift_core_s") or 0.0,
        "l1_canon": fnum(out, "l1_canon") or 0.0,
        "klift_raw": out.strip()[:400],
    }


def solve(n: int, p: int, chain: str, threads: int, timeout_s: float, mode: str) -> dict:
    maxs = "1" if mode == "E" else "3000"
    cmd = [str(SOLVER), "solve", str(n), str(p), chain, "--threads", str(threads),
           "--max-survivors", maxs, "--timeout-ms", str(int(timeout_s * 1000))]
    t0 = time.time()
    out = run(cmd, timeout=timeout_s + 120)
    wall = time.time() - t0
    first = out.strip().splitlines()[0] if out.strip() else ""
    status = first.split()[0] if first else "ERR"
    nt = re.search(r"non_tight=(\d+)", out)
    tot = re.search(r"total survivors collected: (\d+)", out)
    non_tight = int(nt.group(1)) if nt else 0
    total = int(tot.group(1)) if tot else 0
    if status == "EMPTY":
        verdict = "EMPTY"
    elif status == "SURVIVOR":
        if mode == "E" or non_tight > 0:
            verdict = "FAIL"
        elif total >= int(maxs):
            verdict = "TIMEOUT"  # survivor cap hit (all tight so far): incomplete
        else:
            verdict = "TIGHT"
    elif status == "TIMEOUT":
        verdict = "FAIL" if (mode == "E" and total > 0) or non_tight > 0 else "TIMEOUT"
    else:
        verdict = "ERR"
    return {"solve_status": status, "solve_wall_s": round(wall, 2), "non_tight": non_tight,
            "survivors": total, "verdict": verdict, "solve_raw": first[:300]}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--mode", choices=["E", "B"], required=True)
    ap.add_argument("--chains", required=True, help="semicolon-separated, e.g. '2,7;2,2,7'")
    ap.add_argument("--min-p", type=int, default=0)
    ap.add_argument("--max-p", type=int, default=1021)
    ap.add_argument("--primes", default="", help="explicit comma list (overrides range)")
    ap.add_argument("--threads", type=int, default=12)
    ap.add_argument("--klift-probes", type=int, default=2_000_000)
    ap.add_argument("--knuth-probes", type=int, default=100_000)
    ap.add_argument("--solve-budget", type=float, default=300.0, help="max est. seconds for a full solve")
    ap.add_argument("--rate", type=float, default=6e6, help="level-1 nodes/s at --threads (cost model)")
    ap.add_argument("--all-chains", action="store_true", help="screen every chain even after one passes")
    ap.add_argument("--klift-timeout", type=float, default=600.0, help="hard wall-clock cap per klift call (s)")
    a = ap.parse_args()

    n = a.k - 1
    K = n + 1
    OUT.mkdir(parents=True, exist_ok=True)
    path = OUT / f"k{a.k}.jsonl"
    done = set()
    if path.exists():
        for line in path.read_text().splitlines():
            try:
                d = json.loads(line)
                done.add((d["p"], d["chain"]))
            except Exception:
                pass
    chains = [c.strip() for c in a.chains.split(";") if c.strip()]
    if a.primes:
        primes = [int(x) for x in a.primes.split(",")]
    else:
        lo = max(a.min_p, n + 2)
        primes = [p for p in range(lo, a.max_p + 1) if is_prime(p)]

    for p in primes:
        if p > 1025:
            continue
        lp = lin_patterns(p, K) if a.mode == "B" else None
        nodes = None
        for ch in chains:
            if (p, ch) in done:
                continue
            ell = math.prod(int(x) for x in ch.split(","))
            rec = {"k": a.k, "n": n, "p": p, "chain": ch, "ell": ell, "mode": a.mode, "lnp": round(math.log(p), 4),
                   "linPatterns": lp, "ts": time.strftime("%Y-%m-%d %H:%M:%S")}
            if a.mode == "E" and ell % K != 0:
                rec["verdict"] = "BADCHAIN"
            elif a.mode == "B" and math.gcd(ell, K) != 1:
                rec["verdict"] = "BADCHAIN"
            else:
                if nodes is None:
                    nodes = knuth(n, p, a.threads, a.knuth_probes)
                rec["knuth_nodes"] = nodes
                kl = klift(n, p, ch, a.klift_probes, a.threads, a.klift_timeout)
                rec.update(kl)
                failed = kl["surv"] > 0 if a.mode == "E" else kl["non_tight"] > 0
                est = nodes / a.rate + kl["lift_core_s"] / a.threads
                rec["est_solve_s"] = round(est, 2) if math.isfinite(est) else None
                if kl.get("klift_timeout"):
                    rec["verdict"] = "LIFTBLOWUP"  # lift chain too expensive to even sample: treat as unusable
                elif failed:
                    rec["verdict"] = "FAIL"
                    rec["fail_by"] = "klift"
                elif est <= a.solve_budget:
                    rec.update(solve(n, p, ch, a.threads, max(30.0, 4 * est + 20), a.mode))
                else:
                    rec["verdict"] = "LIKELY"
                if a.mode == "B" and rec["verdict"] in ("TIGHT", "EMPTY", "LIKELY") and not lp:
                    rec["verdict_chain"] = rec["verdict"]
                    rec["verdict"] = "NOLP"
            with path.open("a") as f:
                f.write(json.dumps(rec) + "\n")
            print(f"k={a.k} p={p} chain={ch} verdict={rec['verdict']} est={rec.get('est_solve_s')} "
                  f"surv={rec.get('surv')} nt={rec.get('non_tight')} solve={rec.get('solve_status')}"
                  f" wall={rec.get('solve_wall_s')}", flush=True)
            if not a.all_chains and rec["verdict"] in ("EMPTY", "TIGHT", "LIKELY", "NOLP"):
                break


if __name__ == "__main__":
    main()
