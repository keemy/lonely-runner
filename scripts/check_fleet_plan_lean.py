#!/usr/bin/env python3
"""Pre-flight Lean guardrail: verify planned/live fleet prime sets directly against
StagedCellsN2Delta{18..21}.lonelyRunnerPosInt_N2_{17..20}_of_primeCert via `lake env lean`.

Zero floating-point trust: every prime list is checked with Lean's exact integer
`W17QuarticPrimeCert.check` (`checkPrimeCert`) and type-checked directly against the
actual endpoint theorem (including `pc.D`, `B_target`, `Nodup`, primality, and coprimality).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
import sqlite3
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Set, Tuple

sys.path.insert(0, str(Path(__file__).resolve().parent))
from optimize_tail_portfolio import cert_params

# Exact constants matching LonelyRunner/Sieve/StagedCellsN2Delta{18..21}_Base.lean
K_CONFIG: Dict[int, Dict[str, object]] = {
    18: {
        "n": 17,
        "D": 12252240,
        "B_num": 933,
        "B_den": 2,  # 466.50
        "B_float": 466.50,
        "module": "LonelyRunner.Sieve.StagedCellsN2Delta18",
        "ns": "LonelyRunner.StagedCellsN2Delta18",
        "thm": "lonelyRunnerPosInt_N2_17_of_primeCert",
        "caps": "GenumCapsN2.genumCaps17_n2",
        "local_cherries": [29, 31],
        "m_c": 467,
        "k_c": 0,
        "c_c": 0,
        "d_c": 1,
    },
    19: {
        "n": 18,
        "D": 232792560,
        "B_num": 5359,
        "B_den": 10,  # 535.90
        "B_float": 535.90,
        "module": "LonelyRunner.Sieve.StagedCellsN2Delta19",
        "ns": "LonelyRunner.StagedCellsN2Delta19",
        "thm": "lonelyRunnerPosInt_N2_18_of_primeCert",
        "caps": "GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729",
        "local_cherries": [31, 37],
        "m_c": 536,
        "k_c": 100,
        "c_c": 1,
        "d_c": 1000,
    },
    20: {
        "n": 19,
        "D": 232792560,
        "B_num": 61809,
        "B_den": 100,  # 618.09
        "B_float": 618.09,
        "module": "LonelyRunner.Sieve.StagedCellsN2Delta20",
        "ns": "LonelyRunner.StagedCellsN2Delta20",
        "thm": "lonelyRunnerPosInt_N2_19_of_primeCert",
        "caps": "GenumCapsN2_K20_R5_329.genumCaps19_n2_r5_329",
        "local_cherries": [37],
        "m_c": 619,
        "k_c": 910,
        "c_c": 1,
        "d_c": 1000,
    },
    21: {
        "n": 20,
        "D": 232792560,
        "B_num": 17722,
        "B_den": 25,  # 708.88
        "B_float": 708.88,
        "module": "LonelyRunner.Sieve.StagedCellsN2Delta21",
        "ns": "LonelyRunner.StagedCellsN2Delta21",
        "thm": "lonelyRunnerPosInt_N2_20_of_primeCert",
        "caps": "GenumCapsN2_K21_R5_199.genumCaps20_n2_r5_199",
        "local_cherries": [],
        "m_c": 709,
        "k_c": 120,
        "c_c": 1,
        "d_c": 1000,
    },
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


def prime_base_of_power(m: int) -> int | None:
    """If m = q^e (e >= 2, q prime), return q; else None."""
    if m < 4:
        return None
    d = 2
    while d * d <= m:
        if m % d == 0:
            tmp = m
            while tmp % d == 0:
                tmp //= d
            return d if tmp == 1 else None
        d += 1
    return None


def load_fleet_primes(
    db_path: Path, k: int, include_runs: Set[str]
) -> Tuple[List[int], List[int]]:
    """Return (clean_primes_gt_k, clean_pp_bases_coprime_to_D) from fleet.db."""
    cfg = K_CONFIG[k]
    n = int(cfg["n"])
    D = int(cfg["D"])
    con = sqlite3.connect(str(db_path))
    rows = con.execute(
        """
        SELECT run_id, p, COUNT(*),
               SUM(CASE WHEN status='done' THEN 1 ELSE 0 END),
               SUM(CASE WHEN COALESCE(non_tight,0)>0 THEN 1 ELSE 0 END),
               MAX(shard_total),
               COUNT(DISTINCT shard_idx),
               MIN(shard_idx),
               MAX(shard_idx)
        FROM tasks
        WHERE n = ?
        GROUP BY run_id, p
        """,
        (n,),
    ).fetchall()
    con.close()

    primes: Set[int] = set()
    pp_bases: Set[int] = set()
    for (
        run_id,
        p,
        tot,
        done,
        bad,
        max_shard_total,
        distinct_shards,
        min_shard,
        max_shard,
    ) in rows:
        if bad != 0:
            continue
        full_coverage = (
            max_shard_total is not None
            and max_shard_total > 0
            and done == tot
            and tot == max_shard_total
            and distinct_shards == max_shard_total
            and min_shard == 0
            and max_shard == max_shard_total - 1
        )
        if full_coverage or run_id in include_runs:
            if is_prime(p) and p > k and math.gcd(D, p) == 1:
                primes.add(p)
            else:
                q = prime_base_of_power(p)
                if q is not None and q > k and math.gcd(D, q) == 1:
                    pp_bases.add(q)
    return sorted(primes), sorted(pp_bases)


def pick_cert_params(D: int, primes: List[int], B_num: int, B_den: int) -> Tuple[int, int, int, int, int]:
    """Compute exact (m_c, k_c, c_c, d_c, modulus) matching LinearMetricW.checkPrimeCert."""
    prod = D
    for p in primes:
        prod *= p
    _, m_c, k_c, c_c, d_c = cert_params(Fraction(B_num, B_den))
    return (m_c, k_c, c_c, d_c, prod)


def emit_lean_check(k: int, primes: List[int]) -> str:
    cfg = K_CONFIG[k]
    n = int(cfg["n"])
    D = int(cfg["D"])
    B_num = int(cfg["B_num"])
    B_den = int(cfg["B_den"])
    m_c, k_c, c_c, d_c, modulus = pick_cert_params(D, primes, B_num, B_den)
    B_rat = f"({B_num} / {B_den})" if B_den != 1 else f"{B_num}"
    return f"""import {cfg['module']}

open LonelyRunner LonelyRunner.WeightedRounding LonelyRunner.QuarticColoopBridge {cfg['ns']}

def check_k{k}_primes : List ℕ := {primes}
def check_k{k}_cert : W17QuarticPrimeCert :=
  ⟨{D}, {B_rat}, check_k{k}_primes, {m_c}, {k_c}, {c_c}, {d_c}, {modulus}⟩

theorem check_k{k}_cert_ok : check_k{k}_cert.check = true := by native_decide

theorem check_k{k}_endpoint_ok
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hgen : GenumCaps.HasRelationCellCaps {n} {cfg['caps']})
    (hD : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v → {D} ∣ speedProd v)
    (hq : ∀ v : Fin {n} → ℕ, IsCounterexample v → IsPrimitive v →
      ∀ q ∈ check_k{k}_primes.toFinset, q ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / ({n} + 1)) :=
  {cfg['thm']} hprev hgen check_k{k}_cert rfl le_rfl check_k{k}_cert_ok hD hq
"""


def main() -> int:
    ap = argparse.ArgumentParser(description="Pre-flight Lean check of fleet.db prime sets.")
    ap.add_argument("--db", default="tools/fleet/fleet.db", help="Path to fleet.db")
    ap.add_argument("--k", type=int, required=True, choices=[18, 19, 20, 21])
    ap.add_argument("--include-runs", default="", help="Comma-separated active run_ids to include")
    ap.add_argument("--extra-primes", default="", help="Comma-separated extra primes to include")
    ap.add_argument("--no-local-cherries", action="store_true", help="Do not add locally closed cherries")
    args = ap.parse_args()

    cfg = K_CONFIG[args.k]
    inc = {r.strip() for r in args.include_runs.split(",") if r.strip()}
    extra = {int(x) for x in args.extra_primes.split(",") if x.strip()}
    db_primes, pp_bases = load_fleet_primes(Path(args.db), args.k, inc)
    local_ch = [] if args.no_local_cherries else list(cfg["local_cherries"])
    all_primes = sorted(set(db_primes) | set(pp_bases) | set(local_ch) | extra)

    D = int(cfg["D"])
    B_float = float(cfg["B_float"])
    log_val = math.log(D) + sum(math.log(p) for p in all_primes)
    margin = log_val - B_float

    print(
        f"k={args.k} (D={D}, B={B_float:.2f}): {len(all_primes)} primes "
        f"(fleet={len(db_primes)}, pp_bases={pp_bases}, local_cherries={local_ch}, extra={sorted(extra)})"
    )
    print(f"  log(D * prod) = {log_val:.6f}  margin = {margin:+.6f} nats")
    if margin <= 0:
        print(f"  FAIL (pre-check): short by {-margin:.6f} nats!")
        return 1

    lean_src = emit_lean_check(args.k, all_primes)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as tf:
        tf.write(lean_src)
        tmp_path = tf.name
    try:
        res = subprocess.run(
            ["lake", "env", "lean", tmp_path],
            capture_output=True,
            text=True,
            check=False,
        )
        if res.returncode == 0:
            print(f"  LEAN CHECK PASS ({cfg['module']}.{cfg['thm']})")
            return 0
        print(f"  LEAN CHECK FAIL (exit {res.returncode}):\n{res.stdout}\n{res.stderr}")
        return 1
    finally:
        Path(tmp_path).unlink(missing_ok=True)


if __name__ == "__main__":
    sys.exit(main())
