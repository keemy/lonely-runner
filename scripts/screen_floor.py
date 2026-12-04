#!/usr/bin/env python3
"""General-k floor screening driver and certified-bound analyzer for lr-solver.

Drives `./tools/solver/target/release/lr-solver solve` across `k = 3..21` (composite or
prime `K = n + 1`, prime `p`, or composite prime power `q^e`) with:
  - `LR_WSHIFT=1` by default (Toner Lemma C.3 weighted shift; disable via `--no-wshift`)
  - `LR_ORDERLY=4 LR_ORDERLY_LEAF=1` automatically when `p` is prime (override via
    `--orderly-mode {0,1,3,4}`; automatically omitted when `p` is composite because
    `lr-solver` requires prime modulus `p` for orderly canonicalization)
  - Optional forwarding for `--wgain`, `--lpactive`, `--lpcut`, `--lpcut-max`,
    `--lpwarm`, `--lprcf`, `--lpcuts`, and `--branch` (all cleared from inherited env).

Also provides `--summary-bound` to compute exact greedy `p_max` impact for any
`(k, logB, baseLcm, extras, dropped_primes)` across built-in certified bounds for `k = 7..21`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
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

# Exact certified H0 constants from ProductBound / ProductBoundExt / ProductBoundExtHigh / Bounds20_21.
CERTIFIED_H0: dict[int, int] = {
    6: 101,
    7: 157,
    8: 228,
    9: 316,
    10: 416,
    11: 530,
    12: 659,
    13: 802,
    14: 961,
    15: 1133,
    16: 1320,
    17: 1522,
    18: 1739,
    19: 1971,
    20: 2217,
}


def _flag_b_rat(n: int, r: int) -> Fraction:
    return Fraction(2 * r, (n + 1) * (n + 1 - r)) ** 2


def _flag_c_rat(n: int, r: int) -> Fraction:
    return _flag_b_rat(n, r + 1) - _flag_b_rat(n, r)


def _flag_c_dual_rat(n: int, r: int) -> Fraction:
    if r == n - 2:
        return Fraction(1, 3)
    if r == n - 3:
        return _flag_b_rat(n, n - 1) - Fraction(1, 3) - _flag_b_rat(n, n - 3)
    return _flag_c_rat(n, r)


def _flag_k_dual_rat(n: int) -> Fraction:
    out = Fraction(1, 1)
    for r in range(n - 1):
        out *= _flag_c_dual_rat(n, r)
    return out


def _dual_cap_v2_log_b(k: int) -> float:
    n = k - 1
    return -(n / 2.0) * math.log(float(CERTIFIED_H0[n] * _flag_k_dual_rat(n)))


# Reference thresholds from LonelyRunner/Sieve/BOUNDS.md:
# - k = 7..14, 20..21: DualCap + 2D-Voronoi (ZonotopeAssembly.lean / Bounds20_21.lean)
# - k = 15: Relation-Rank Tier A+ (RelationRankSchur.lean, cRR2_14 = 404469 / 10^31)
# - k = 16..19: Relation-Rank Tier B (RelationRankTierB.lean)
DEFAULT_TIER_B_LOG_B: dict[int, float] = {
    **{k: _dual_cap_v2_log_b(k) for k in range(7, 15)},
    15: -(14 / 2.0) * math.log(404469 / 10**31),  # ~409.2887 (Tier A+)
    16: -(15 / 2.0) * math.log(1135044 / 10**33),  # ~465.3204 (Tier B)
    17: -(16 / 2.0) * math.log(909567 / 10**36),   # ~553.3788 (Tier B)
    18: -(17 / 2.0) * math.log(610889 / 10**39),   # ~650.0566 (Tier B)
    19: -(18 / 2.0) * math.log(3459062 / 10**43),  # ~755.5882 (Tier B)
    20: _dual_cap_v2_log_b(20),                    # ~907.9363 (DualCap+V2)
    21: _dual_cap_v2_log_b(21),                    # ~1034.4458 (DualCap+V2)
}

DEFAULT_LOG_B_SOURCE: dict[int, str] = {
    **{k: "DualCap+V2" for k in range(7, 15)},
    15: "RelRank Tier A+",
    **{k: "RelRank Tier B" for k in range(16, 20)},
    20: "DualCap+V2",
    21: "DualCap+V2",
}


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
    wgain_prunes = grab_int(r"WGAINSTATS\b[^\n]*\bprunes=(\d+)")
    wgain_dels = grab_int(r"WGAINSTATS\b[^\n]*\bdels=(\d+)")
    lp_calls = grab_int(r"LPSTATS\b[^\n]*\bcalls=(\d+)")
    lp_prunes = grab_int(r"LPSTATS\b[^\n]*\bprunes=(\d+)")
    lp_fixed = grab_int(r"LPSTATS\b[^\n]*\bfixed=(\d+)")
    lp_warms = grab_int(r"LPSTATS\b[^\n]*\bwarms=(\d+)")
    lp_cg_calls = grab_int(r"LPSTATS\b[^\n]*\bcg_calls=(\d+)")
    lp_cg_prunes = grab_int(r"LPSTATS\b[^\n]*\bcg_prunes=(\d+)")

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
        "wgain_prunes": wgain_prunes,
        "wgain_dels": wgain_dels,
        "lp_calls": lp_calls,
        "lp_prunes": lp_prunes,
        "lp_fixed": lp_fixed,
        "lp_warms": lp_warms,
        "lp_cg_calls": lp_cg_calls,
        "lp_cg_prunes": lp_cg_prunes,
        "survivors": survivors,
        "tight_only": tight_only,
        "non_tight": non_tight,
        "hit_timeout_with_survivors": hit_timeout_with_survivors,
        "hit_survivor_cap": hit_survivor_cap,
        "example_survivor": example_survivor,
        "shard_items": shard_items,
        "shard_total": shard_total,
    }


def _resolve_effective_lpcut(
    lpcut: int | None,
    lpactive: bool,
    lpwarm: bool,
    lprcf: bool,
    lpcuts: int,
    branch: int,
) -> int:
    if lpcut is not None:
        return lpcut
    if lpactive or lpwarm or lprcf or lpcuts > 0 or branch in (1, 3):
        return 3
    return 0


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
    orderly_mode: int | None = None,
    wgain: int = 0,
    lpactive: bool = False,
    lpcut: int | None = None,
    lpcut_max: int | None = None,
    lpwarm: bool = False,
    lprcf: bool = False,
    lpcuts: int = 0,
    branch: int = 0,
) -> dict[str, Any]:
    n = k - 1
    env = os.environ.copy()
    for var in list(env.keys()):
        if var.startswith("LR_"):
            env.pop(var, None)

    env["LR_WSHIFT"] = "1" if wshift else "0"
    p_is_prime = is_prime(p)
    req_orderly = 4 if orderly_mode is None else orderly_mode
    use_orderly_mode = req_orderly if (p_is_prime and not no_orderly and req_orderly > 0) else 0
    if use_orderly_mode > 0:
        env["LR_ORDERLY"] = str(use_orderly_mode)
        env["LR_ORDERLY_LEAF"] = "1"
    if wgain > 0:
        env["LR_WGAIN"] = str(wgain)
    eff_lpcut = _resolve_effective_lpcut(lpcut, lpactive, lpwarm, lprcf, lpcuts, branch)
    if eff_lpcut > 0:
        env["LR_LPCUT"] = str(eff_lpcut)
    if lpcut_max is not None:
        env["LR_LPCUT_MAX"] = str(lpcut_max)
    if lpactive:
        env["LR_LPACTIVE"] = "1"
    if lpwarm:
        env["LR_LPWARM"] = "1"
    if lprcf:
        env["LR_LPRCF"] = "1"
    if lpcuts > 0:
        env["LR_LPCUTS"] = str(lpcuts)
    if branch > 0:
        env["LR_BRANCH"] = str(branch)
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
            "orderly": use_orderly_mode,
            "wgain": wgain,
            "lpactive": lpactive,
            "lpcut": eff_lpcut,
            "lpcut_max": lpcut_max,
            "lpwarm": lpwarm,
            "lprcf": lprcf,
            "lpcuts": lpcuts,
            "branch": branch,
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
        raise SystemExit(f"No built-in certified logB for k={k} (supported: 7..21); please pass --log-b")
    bound_src = "custom --log-b" if args.log_b is not None else DEFAULT_LOG_B_SOURCE.get(k, "built-in")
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

    print(
        f"=== Greedy Bound Summary for k={k} (n={k-1}, baseLcm={base_lcm}, "
        f"logB={log_b:.4f} [{bound_src}]) ==="
    )
    print(fmt_row("baseline (no drop)", baseline))
    if dropped:
        print(fmt_row(f"dropped ({len(dropped)} primes)", dropped_only))
        base_pmax = baseline["p_max"] if baseline["p_max"] is not None else 0
        added = [p for p in dropped_only["primes"] if p > base_pmax]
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
                        "bound_source": bound_src,
                        "baseline": {kk: vv for kk, vv in baseline.items() if kk != "primes"},
                        "dropped_only": {kk: vv for kk, vv in dropped_only.items() if kk != "primes"},
                        "with_extras": {kk: vv for kk, vv in with_extras.items() if kk != "primes"},
                    }
                )
                + "\n"
            )


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description="General-k lr-solver floor screening and certified-bound tool (k = 3..21)")
    ap.add_argument("--k", type=int, required=True, help="Total number of runners k = n + 1 (supported: 3..21)")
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
    ap.add_argument(
        "--orderly-mode",
        type=int,
        choices=[0, 1, 3, 4],
        default=None,
        help="Override LR_ORDERLY level for prime p (default: 4; 0 disables)",
    )
    ap.add_argument(
        "--wgain",
        type=int,
        choices=[0, 1, 2, 3],
        default=0,
        help="Set LR_WGAIN=0|1|2|3 (sbdd4 weighted-gain pruning)",
    )
    ap.add_argument(
        "--lpactive",
        action="store_true",
        help="Set LR_LPACTIVE=1 (active-set LP; auto-sets LR_LPCUT=3 if --lpcut omitted)",
    )
    ap.add_argument("--lpcut", type=int, default=None, help="Set LR_LPCUT=N (min rem for LP cut)")
    ap.add_argument("--lpcut-max", type=int, default=None, help="Set LR_LPCUT_MAX=N (max rem for LP cut)")
    ap.add_argument(
        "--lpwarm",
        action="store_true",
        help="Set LR_LPWARM=1 (warm-start LP; auto-sets LR_LPCUT=3 if --lpcut omitted)",
    )
    ap.add_argument(
        "--lprcf",
        action="store_true",
        help="Set LR_LPRCF=1 (LP reduced-cost fixing; auto-sets LR_LPCUT=3 if --lpcut omitted)",
    )
    ap.add_argument(
        "--lpcuts",
        type=int,
        choices=[0, 1, 2],
        default=0,
        help="Set LR_LPCUTS=0|1|2 (0-1/2 Chvatal-Gomory cuts)",
    )
    ap.add_argument(
        "--branch",
        type=int,
        choices=[0, 1, 2, 3],
        default=0,
        help="Set LR_BRANCH=0|1|2|3 (0=MRV, 1=DualMrv, 2=Cap2Strong, 3=LpDualStrong)",
    )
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

    if args.k < 3 or args.k > 21:
        ap.error(f"--k must be in 3..21 (got k={args.k}; lr-solver MAX_N=20)")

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

    eff_lpcut = _resolve_effective_lpcut(
        args.lpcut, args.lpactive, args.lpwarm, args.lprcf, args.lpcuts, args.branch
    )
    if args.lpcut is None and eff_lpcut > 0:
        print(
            f"NOTE: auto-setting LR_LPCUT={eff_lpcut} for LP lever (override with --lpcut N).",
            file=sys.stderr,
        )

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
                orderly_mode=args.orderly_mode,
                wgain=args.wgain,
                lpactive=args.lpactive,
                lpcut=args.lpcut,
                lpcut_max=args.lpcut_max,
                lpwarm=args.lpwarm,
                lprcf=args.lprcf,
                lpcuts=args.lpcuts,
                branch=args.branch,
            )
            if out_path is not None:
                with out_path.open("a") as f:
                    f.write(json.dumps(res) + "\n")

            extras = []
            if args.wgain > 0:
                extras.append(f"wgain={args.wgain}(p={res.get('wgain_prunes')},d={res.get('wgain_dels')})")
            if eff_lpcut > 0:
                extras.append(f"lp={eff_lpcut}(c={res.get('lp_calls')},p={res.get('lp_prunes')})")
            if args.branch > 0:
                extras.append(f"branch={args.branch}")
            extra_str = (" " + " ".join(extras)) if extras else ""

            print(
                f"k={res['k']} p={res['p']} (prime={res['p_is_prime']}) chain=[{res['chain']}] "
                f"ell={res.get('ell')} wshift={int(wshift)} orderly={res['orderly']} "
                f"verdict={res['verdict']} (raw={res['status']}) "
                f"t={res.get('elapsed_ms')}ms nodes={res.get('cover_nodes')} "
                f"l1={res.get('l1_covers')} lifts={res.get('lifts')} "
                f"gcd={res.get('gcd')} few_ext={res.get('few_ext')} "
                f"surv={res.get('survivors')} tight_only={res.get('tight_only')} non_tight={res.get('non_tight')}"
                f"{extra_str}",
                flush=True,
            )


if __name__ == "__main__":
    main()
