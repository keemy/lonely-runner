#!/usr/bin/env python3
"""General-k floor screening driver and Tier-B bound analyzer for lr-solver.

Drives `./tools/solver/target/release/lr-solver solve` across any `k` (composite or
prime `K = n + 1`, prime `p`, or composite prime power `q^e`) with:
  - `LR_WSHIFT=1` by default (Toner Lemma C.3 weighted shift; disable via `--no-wshift`)
  - `LR_ORDERLY=4 LR_ORDERLY_LEAF=1` automatically when `p` is prime (and automatically
    omitted when `p` is composite, because `lr-solver` requires prime modulus `p` for
    orderly canonicalization).

Also provides `--summary-bound` to compute exact greedy `p_max` impact for any
`(k, logB, baseLcm, extras, dropped_primes)`.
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
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_SOLVER = ROOT / "tools" / "solver" / "target" / "release" / "lr-solver"

# Reference thresholds from LonelyRunner/Sieve/BOUNDS.md & RelationRankTierB.lean.
# For k=18 and k=19, exact rational constants from RelationRankTierB.lean:
#   k=18 (n=17): cTB_17 = 610889 / 10^39, logB = -(17/2)*ln(cTB_17) = 650.0566...
#   k=19 (n=18): cTB_18 = 3459062 / 10^43, logB = -(18/2)*ln(cTB_18) = 755.5882...
DEFAULT_TIER_B_LOG_B: dict[int, float] = {
    16: -(15 / 2.0) * math.log(1135044 / 10**33),  # ~465.3204
    17: -(16 / 2.0) * math.log(909567 / 10**36),   # ~553.3788
    18: -(17 / 2.0) * math.log(610889 / 10**39),   # ~650.0566
    19: -(18 / 2.0) * math.log(3459062 / 10**43),  # ~755.5882
}
# Exact cTB_16QP for k=17 (n=16) if queried:
# Note in BOUNDS.md k=17 logB = 553.38 (check exact constant if needed).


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


def prime_factors(n: int) -> list[int]:
    factors: list[int] = []
    d = 2
    x = n
    while d * d <= x:
        while x % d == 0:
            factors.append(d)
            x //= d
        d += 1
    if x > 1:
        factors.append(x)
    return factors


def compute_base_lcm(k: int) -> int:
    """Return baseLcm(n) = lcm(2, ..., k) where k = n + 1."""
    return math.lcm(*range(2, k + 1)) if k >= 2 else 1


def parse_primes_spec(spec: str) -> list[int]:
    """Parse comma-separated ints and inclusive prime ranges (e.g. '71-113' or '71..113')."""
    out: list[int] = []
    seen: set[int] = set()
    for raw in spec.split(","):
        tok = raw.strip()
        if not tok:
            continue
        m = re.fullmatch(r"(\d+)\s*(?:\.\.|-)\s*(\d+)", tok)
        if m:
            lo, hi = int(m.group(1)), int(m.group(2))
            if lo > hi:
                lo, hi = hi, lo
            for x in range(max(2, lo), hi + 1):
                if is_prime(x) and x not in seen:
                    out.append(x)
                    seen.add(x)
        else:
            val = int(tok)
            if val not in seen:
                out.append(val)
                seen.add(val)
    return out


def default_chains_for_k(k: int) -> list[str]:
    """Adaptive default lift chains for composite vs prime K = k."""
    if is_prime(k):
        if k >= 17:
            return ["2,2,2,2,2", "2,2,2,2,2,2", "2,2,2,2,2,3"]
        if k >= 11:
            return ["2,2,2,2", "2,2,2,2,2", "2,2,2,2,3"]
        return ["2,2,2", "2,2,2,2"]
    pf = prime_factors(k)
    base_chain = ",".join(str(x) for x in pf)
    chains = [base_chain]
    # Add 2*K and 4*K chains, plus pure power-of-2 / 2^a*3 probes for large composite K.
    ext1 = ",".join(["2"] + [str(x) for x in pf])
    if ext1 not in chains:
        chains.append(ext1)
    if k >= 16:
        for ch in ("2,2,2,2,2,2", "2,2,2,2,2,3"):
            if ch not in chains:
                chains.append(ch)
    elif k >= 12:
        for ch in ("2,2,2,2", "2,2,2,2,2"):
            if ch not in chains:
                chains.append(ch)
    return chains


def parse_solver_output(stdout: str, stderr: str, timeout_ms: int | None, max_survivors: int) -> dict[str, Any]:
    """Parse `lr-solver solve` stdout/stderr into structured metrics and a clear verdict."""
    text = (stdout or "") + ("\n" + stderr if stderr else "")
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]

    summary_line = ""
    for ln in lines:
        if ln.startswith(("EMPTY ", "SURVIVOR ", "TIMEOUT ")):
            summary_line = ln
            break

    if not summary_line:
        return {
            "status": "ERROR",
            "verdict": "ERROR",
            "raw_head": "\n".join(lines[:10]),
        }

    status = summary_line.split()[0]

    def grab_int(pat: str) -> int | None:
        m = re.search(pat, text)
        return int(m.group(1)) if m else None

    def grab_float(pat: str) -> float | None:
        m = re.search(pat, text)
        return float(m.group(1)) if m else None

    def grab_str(pat: str) -> str | None:
        m = re.search(pat, text)
        return m.group(1) if m else None

    n_val = grab_int(r"\bn=(\d+)")
    k_val = grab_int(r"\(k=(\d+)\)")
    p_val = grab_int(r"\bp=(\d+)")
    steps_str = grab_str(r"\bsteps=\[([^\]]*)\]")
    ell_val = grab_int(r"\bell=(\d+)")
    ell_fix = grab_int(r"\bell_fix=(\d+)")
    mode_str = grab_str(r"\bmode=(\S+)")
    elapsed_ms = grab_float(r"\btime=([0-9.]+)ms")
    cover_nodes = grab_int(r"\bcover_nodes=(\d+)")
    cap_prunes = grab_int(r"\bcap_prunes=(\d+)")
    lift_prunes = grab_int(r"\blift_prunes=(\d+)")
    l1_covers = grab_int(r"\bl1_covers=(\d+)")
    lifts = grab_int(r"\blifts=(\d+)")
    fast_hits = grab_int(r"\bfast=(\d+)")
    full_hits = grab_int(r"\bfull=(\d+)")
    gcd_hits = grab_int(r"\bgcd=(\d+)")
    few_ext = grab_int(r"\bfew_ext=(\d+)")
    threads_used = grab_int(r"\bthreads=(\d+)")

    surv_match = re.search(
        r"total survivors collected:\s*(\d+)\s*\(tight_only=(true|false),\s*non_tight=(\d+)\)",
        text,
    )
    if surv_match:
        survivors = int(surv_match.group(1))
        tight_only = surv_match.group(2) == "true"
        non_tight = int(surv_match.group(3))
    else:
        survivors = 0
        tight_only = status == "EMPTY"
        non_tight = 0

    example_m = re.search(r"example survivor \(mod \d+\):\s*(\[[^\]]*\])", text)
    example_survivor = example_m.group(1) if example_m else None

    shard_m = re.search(r"SHARD\s+(\d+/\d+):\s*(\d+)\s+of\s+(\d+)\s+work items", text)
    shard_items = int(shard_m.group(2)) if shard_m else None
    shard_total = int(shard_m.group(3)) if shard_m else None

    # Note: in lr-solver (`solver.rs`), `timed_out` is only set when `survivors.is_empty()`.
    # If tight survivors were already collected before the deadline, lr-solver prints `SURVIVOR`
    # even though `elapsed_ms >= timeout_ms`. Detect deadline hit explicitly!
    hit_timeout_with_survivors = (
        status == "SURVIVOR"
        and timeout_ms is not None
        and elapsed_ms is not None
        and elapsed_ms >= timeout_ms * 0.98
        and survivors < max_survivors
    )
    hit_survivor_cap = status == "SURVIVOR" and survivors >= max_survivors

    if status == "EMPTY":
        verdict = "EMPTY"
    elif non_tight > 0:
        verdict = "NON_TIGHT_FAIL"
    elif status == "TIMEOUT" or hit_timeout_with_survivors:
        verdict = "TIMEOUT_NO_NONTIGHT"
    elif hit_survivor_cap:
        verdict = "CAPPED_TIGHT_ONLY"
    elif status == "SURVIVOR" and tight_only:
        verdict = "TIGHT_ONLY_COMPLETE"
    else:
        verdict = status

    return {
        "status": status,
        "verdict": verdict,
        "n": n_val,
        "k": k_val,
        "p": p_val,
        "steps": steps_str,
        "ell": ell_val,
        "ell_fix": ell_fix,
        "mode": mode_str,
        "elapsed_ms": elapsed_ms,
        "cover_nodes": cover_nodes,
        "cap_prunes": cap_prunes,
        "lift_prunes": lift_prunes,
        "l1_covers": l1_covers,
        "lifts": lifts,
        "fast": fast_hits,
        "full": full_hits,
        "gcd": gcd_hits,
        "few_ext": few_ext,
        "threads": threads_used,
        "survivors": survivors,
        "tight_only": tight_only,
        "non_tight": non_tight,
        "hit_timeout_with_survivors": hit_timeout_with_survivors,
        "hit_survivor_cap": hit_survivor_cap,
        "example_survivor": example_survivor,
        "shard_items": shard_items,
        "shard_total": shard_total,
    }


def run_single_solve(
    solver_bin: Path,
    k: int,
    p: int,
    chain: str,
    threads: int,
    timeout_ms: int | None,
    max_survivors: int,
    split_depth: int | None,
    shard: str | None,
    wshift: bool,
    no_orderly: bool,
    skip_tight: bool,
    no_ext: bool,
) -> dict[str, Any]:
    n = k - 1
    env = os.environ.copy()
    for var in (
        "LR_WSHIFT",
        "LR_ORDERLY",
        "LR_ORDERLY_LEAF",
        "LR_SPLIT_DEPTH",
        "LR_SHARD",
        "LR_SHARD_INFO",
        "LR_SKIP_TIGHT",
    ):
        env.pop(var, None)

    env["LR_WSHIFT"] = "1" if wshift else "0"
    p_is_prime = is_prime(p)
    use_orderly = p_is_prime and not no_orderly
    if use_orderly:
        env["LR_ORDERLY"] = "4"
        env["LR_ORDERLY_LEAF"] = "1"
    if split_depth is not None:
        env["LR_SPLIT_DEPTH"] = str(split_depth)
    if shard is not None:
        env["LR_SHARD"] = shard
        env["LR_SHARD_INFO"] = "1"
    if skip_tight:
        env["LR_SKIP_TIGHT"] = "1"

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
    if no_ext:
        cmd.append("--no-ext")
    if timeout_ms is not None:
        cmd.extend(["--timeout-ms", str(timeout_ms)])

    hard_timeout_s = (timeout_ms / 1000.0 + 30.0) if timeout_ms is not None else None
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=hard_timeout_s,
        )
        wall_s = time.monotonic() - t0
        parsed = parse_solver_output(proc.stdout, proc.stderr, timeout_ms, max_survivors)
        parsed["returncode"] = proc.returncode
        parsed["wall_s"] = round(wall_s, 3)
        if proc.returncode != 0 and parsed.get("verdict") == "ERROR":
            parsed["stderr"] = (proc.stderr or "")[:500]
    except subprocess.TimeoutExpired as exc:
        wall_s = time.monotonic() - t0
        stdout_s = exc.stdout.decode(errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        stderr_s = exc.stderr.decode(errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        parsed = parse_solver_output(stdout_s, stderr_s, timeout_ms, max_survivors)
        parsed["verdict"] = "HARD_TIMEOUT"
        parsed["wall_s"] = round(wall_s, 3)

    parsed.update(
        {
            "k": k,
            "n": n,
            "p": p,
            "p_is_prime": p_is_prime,
            "chain": chain,
            "wshift": wshift,
            "orderly": 4 if use_orderly else 0,
            "split_depth": split_depth,
            "shard": shard,
            "skip_tight_requested": skip_tight,
            "timeout_ms": timeout_ms,
            "max_survivors": max_survivors,
        }
    )
    return parsed


def greedy_prime_list(
    k: int,
    log_b: float,
    base_lcm: int,
    extras: list[int],
    dropped_primes: set[int],
) -> dict[str, Any]:
    """Build minimal greedy prime set (p > k, p not in dropped_primes) reaching ln(D) >= log_b."""
    cur = math.lcm(base_lcm, *extras) if extras else base_lcm
    ln_cur = math.log(cur)
    kept: list[int] = []
    p = k + 1
    while ln_cur < log_b:
        if is_prime(p) and p not in dropped_primes:
            if cur % p != 0:
                cur *= p
                ln_cur += math.log(p)
            kept.append(p)
        p += 1
    return {
        "k": k,
        "n": k - 1,
        "logB": log_b,
        "baseLcm": base_lcm,
        "extras": extras,
        "dropped_primes": sorted(dropped_primes),
        "num_primes": len(kept),
        "p_max": kept[-1] if kept else None,
        "ln_D": ln_cur,
        "margin": ln_cur - log_b,
        "primes": kept,
    }


def run_summary_bound(args: argparse.Namespace) -> None:
    k = args.k
    log_b = args.log_b if args.log_b is not None else DEFAULT_TIER_B_LOG_B.get(k)
    if log_b is None:
        raise SystemExit(f"No built-in Tier B logB for k={k}; please pass --log-b")
    base_lcm = args.base_lcm if args.base_lcm is not None else compute_base_lcm(k)
    extras = [int(x.strip()) for x in args.extras.split(",") if x.strip()] if args.extras else []
    dropped = {int(x.strip()) for x in args.dropped_primes.split(",") if x.strip()} if args.dropped_primes else set()

    baseline = greedy_prime_list(k, log_b, base_lcm, [], set())
    dropped_only = greedy_prime_list(k, log_b, base_lcm, [], dropped)
    with_extras = greedy_prime_list(k, log_b, base_lcm, extras, dropped)

    def fmt_row(label: str, r: dict[str, Any]) -> str:
        return (
            f"{label:<22} | #={r['num_primes']:3d} | p_max={r['p_max']} | "
            f"lnD={r['ln_D']:.4f} | logB={r['logB']:.4f} | margin=+{r['margin']:.4f}"
        )

    print(f"=== Greedy Bound Summary for k={k} (n={k-1}, baseLcm={base_lcm}, logB={log_b:.4f}) ===")
    print(fmt_row("baseline (no drop)", baseline))
    if dropped:
        print(fmt_row(f"dropped ({len(dropped)} primes)", dropped_only))
        added = [p for p in dropped_only["primes"] if p > baseline["p_max"]]
        print(f"  -> dropped primes: {sorted(dropped)}")
        print(f"  -> new top primes added vs baseline: {added}")
    if extras:
        print(fmt_row(f"extras={extras}", with_extras))
        base_cmp = dropped_only if dropped else baseline
        saved_top = [p for p in base_cmp["primes"] if p not in with_extras["primes"]]
        added_top = [p for p in with_extras["primes"] if p not in base_cmp["primes"]]
        print(f"  -> top primes saved vs {'dropped' if dropped else 'baseline'}: {saved_top}")
        if added_top:
            print(f"  -> top primes added: {added_top}")
    if args.out_jsonl:
        out_path = Path(args.out_jsonl)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with out_path.open("a") as f:
            f.write(
                json.dumps(
                    {
                        "mode": "summary_bound",
                        "baseline": {kk: vv for kk, vv in baseline.items() if kk != "primes"},
                        "dropped_only": {kk: vv for kk, vv in dropped_only.items() if kk != "primes"},
                        "with_extras": {kk: vv for kk, vv in with_extras.items() if kk != "primes"},
                    }
                )
                + "\n"
            )


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="General-k lr-solver floor screening and Tier-B bound tool")
    ap.add_argument("--k", type=int, required=True, help="Total number of runners k = n + 1")
    ap.add_argument("--primes", default="", help="Comma list and/or inclusive ranges (e.g. '71,83,89' or '71-113')")
    ap.add_argument("--chains", default="", help="Semicolon-separated chains (e.g. '2,3,3;2,2,3,3')")
    ap.add_argument("--timeout-ms", type=int, default=12000, help="Per-run solver timeout in ms (0 = no timeout)")
    ap.add_argument("--threads", type=int, default=8, help="Worker threads for lr-solver")
    ap.add_argument("--max-survivors", type=int, default=1000, help="Max survivors to collect per run")
    ap.add_argument("--split-depth", type=int, default=None, help="Set LR_SPLIT_DEPTH")
    ap.add_argument("--shard", default=None, help="Set LR_SHARD=i/N")
    ap.add_argument("--skip-tight", action="store_true", help="Request LR_SKIP_TIGHT=1 (note: stock tools/solver ignores it and reports tight_only/non_tight)")
    ap.add_argument("--no-wshift", action="store_true", help="Disable LR_WSHIFT (sets LR_WSHIFT=0)")
    ap.add_argument("--no-orderly", action="store_true", help="Disable LR_ORDERLY even for prime p")
    ap.add_argument("--no-ext", action="store_true", help="Pass --no-ext to lr-solver")
    ap.add_argument("--out-jsonl", default="", help="Append JSONL records to this path")
    ap.add_argument("--solver", default=str(DEFAULT_SOLVER), help="Path to lr-solver binary")

    # Bound summary mode
    ap.add_argument("--summary-bound", action="store_true", help="Compute greedy p_max impact without running solver")
    ap.add_argument("--log-b", type=float, default=None, help="Override target log B(n)")
    ap.add_argument("--base-lcm", type=int, default=None, help="Override baseLcm(n)")
    ap.add_argument("--extras", default="", help="Comma-separated extra prime powers (e.g. '289,529')")
    ap.add_argument("--dropped-primes", default="", help="Comma-separated dropped primes (e.g. '71,83')")
    return ap


def main() -> None:
    ap = build_arg_parser()
    args = ap.parse_args()

    if args.summary_bound:
        run_summary_bound(args)
        if not args.primes:
            return

    if not args.primes:
        ap.error("--primes is required unless running --summary-bound alone")

    solver_bin = Path(args.solver)
    if not solver_bin.exists():
        raise SystemExit(f"Solver binary not found: {solver_bin}")

    primes = parse_primes_spec(args.primes)
    chains = [c.strip() for c in args.chains.split(";") if c.strip()] if args.chains else default_chains_for_k(args.k)
    timeout_ms = None if args.timeout_ms <= 0 else args.timeout_ms
    wshift = not args.no_wshift

    if args.skip_tight:
        print(
            "NOTE: --skip-tight requested; stock tools/solver ignores LR_SKIP_TIGHT and inspects tight_only/non_tight directly.",
            file=sys.stderr,
        )

    out_path = Path(args.out_jsonl) if args.out_jsonl else None
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)

    for p in primes:
        for ch in chains:
            res = run_single_solve(
                solver_bin=solver_bin,
                k=args.k,
                p=p,
                chain=ch,
                threads=args.threads,
                timeout_ms=timeout_ms,
                max_survivors=args.max_survivors,
                split_depth=args.split_depth,
                shard=args.shard,
                wshift=wshift,
                no_orderly=args.no_orderly,
                skip_tight=args.skip_tight,
                no_ext=args.no_ext,
            )
            if out_path is not None:
                with out_path.open("a") as f:
                    f.write(json.dumps(res) + "\n")

            print(
                f"k={res['k']} p={res['p']} (prime={res['p_is_prime']}) chain=[{res['chain']}] "
                f"ell={res.get('ell')} wshift={int(wshift)} orderly={res['orderly']} "
                f"verdict={res['verdict']} (raw={res['status']}) "
                f"t={res.get('elapsed_ms')}ms nodes={res.get('cover_nodes')} "
                f"l1={res.get('l1_covers')} lifts={res.get('lifts')} "
                f"gcd={res.get('gcd')} few_ext={res.get('few_ext')} "
                f"surv={res.get('survivors')} tight_only={res.get('tight_only')} non_tight={res.get('non_tight')}",
                flush=True,
            )


if __name__ == "__main__":
    main()
