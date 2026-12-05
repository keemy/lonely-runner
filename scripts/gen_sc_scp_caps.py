#!/usr/bin/env python3
"""
Exact profile-level SC/SCP Gram-determinant cap generator for n = 17..20, r = 4..11.

Computes unconditional profile-level Gram-determinant caps matching Silver's
gbounds18.json benchmarks at n = 18:
  (4, 17..18) = 0, (5, 8..12) <= 4375, (6, 8) <= 30625,
  (6, 9..14) <= 60025, (7, 8) <= 214375, (7, 9..10) <= 823543,
  (7, 11..14) <= 1058841, ...
and extending to n = 17, 19, 20 across r = 4..11, a = r+1..n.

MIT Attribution: David H. Silver (github.com/silverdavi/lonely-runner, Zenodo 10.5281/zenodo.24822932).
"""

from __future__ import annotations

import argparse
import json
import math
import time
from typing import Dict, List, Optional, Tuple

# Proved rational lower bounds on rieszDelta(n) from RelationRank / RelationCaps:
RIESZ_DELTA_LO: Dict[int, Tuple[int, int]] = {
    17: (7581, 1000),
    18: (8956, 1000),
    19: (10431, 1000),
    20: (12008, 1000),
}


def gFull(r: int, a: int) -> int:
    """Hadamard upper bound on Gram determinant of r odd vectors in {-1,0,1}^a."""
    return (a - 1) ** r if a % 2 == 0 else a * ((a - 2) ** (r - 1))


def r6EigOk(j: int, prodAll: int, T: int, L: int) -> bool:
    if L > 1000:
        return False
    if j == 1:
        return True
    return L * ((1000 * j - L) ** (j - 1)) * prodAll <= T * (1000 ** j) * ((j - 1) ** (j - 1))


def r6EigL(j: int, prodAll: int, T: int) -> int:
    if j <= 1:
        return 1000
    lo, hi = 0, 1000
    for _ in range(11):
        if lo < hi:
            mid = (lo + hi + 1) // 2
            if r6EigOk(j, prodAll, T, mid):
                lo = mid
            else:
                hi = mid - 1
    return lo


def r6CountOddAux(s: List[int], L: int, rem: int, B: int, T: int, prodAll: int, par: bool) -> int:
    if not s:
        return 1 if par else 0
    si, rest = s[0], s[1:]
    acc = r6CountOddAux(rest, L, rem, B, T, prodAll, par)
    c = 1
    while True:
        term = L * si * c * c
        if term <= rem and c * c * T * si <= B * prodAll:
            acc += 2 * r6CountOddAux(rest, L, rem - term, B, T, prodAll, par ^ (c % 2 == 1))
            c += 1
        else:
            break
    return acc


def r6AbelSum(nOdd: int, dNum: int, dDen: int, M_vals: List[int]) -> int:
    """Integer-scaled Abel summation upper bound matching RelationRankTierB.r6AbelSum."""
    acc = 0
    for idx, w in enumerate(range(3, nOdd + 1, 2)):
        mw = M_vals[idx]
        if w < nOdd:
            acc += mw * (3 * dNum + (3 * w - 2) * dDen) * (2 ** (nOdd - w - 2))
        else:
            acc += mw * (dNum + w * dDen)
    return acc


def cum_k_bounds(a: int, s: List[int]) -> List[int]:
    """
    Universal coset + support capacity on the deduplicated odd set K_{<= w}:
      M_K(w) = min(2^jw, sum_{u<=w, ju>0} min(2^ju, 2 * C(a, u))).
    """
    nOdd = a if a % 2 == 1 else a - 1
    out: List[int] = []
    sup_acc = 0
    prev_ju = 0
    for w in range(3, nOdd + 1, 2):
        jw = sum(1 for x in s if x <= w)
        if jw == 0:
            out.append(0)
            continue
        if jw > prev_ju or True:
            # accumulate per weight u = w
            c_u = min(2 ** jw, 2 * math.comb(a, w))
            sup_acc += c_u
            prev_ju = jw
        out.append(min(2 ** jw, sup_acc))
    return out


def check_seq_scp(n: int, a: int, s: List[int], T: int, use_sc: bool = True) -> bool:
    """
    True iff greedy odd weight profile s on support size a is refuted by:
      1) prod(s) <= T, OR
      2) pure-K coset+support Riesz Abel bound (valid for all d >= 1), OR
      3) (if use_sc and p <= 4*T) Schur-complement eigenvalue count + Abel bound (d = 1).
    """
    p = 1
    for x in s:
        p *= x
    if p <= T:
        return True
    dn, dd = RIESZ_DELTA_LO[n]
    nOdd = a if a % 2 == 1 else a - 1
    rhs = dn * (2 ** nOdd)
    cu_list = cum_k_bounds(a, s)
    if r6AbelSum(nOdd, dn, dd, cu_list) <= rhs:
        return True
    if not use_sc or 4 * T < p:
        return False
    r = len(s)
    Ls = [0] + [r6EigL(j, p, T) for j in range(1, r + 1)]
    md1: List[int] = []
    for idx, w in enumerate(range(3, nOdd + 1, 2)):
        jw = sum(1 for x in s if x <= w)
        cu = cu_list[idx]
        if jw == 0:
            md1.append(0)
        else:
            L = Ls[jw]
            if L == 0:
                md1.append(cu)
            else:
                cnt = r6CountOddAux(s[:jw], L, 1000 * w, w, T, p, False)
                md1.append(min(cu, cnt))
    return r6AbelSum(nOdd, dn, dd, md1) <= rhs


def find_scp_cap(n: int, r: int, a: int, use_sc: bool = True) -> Tuple[int, int, int]:
    """
    Find (pure_K_cap, sc_scp_cap, leaves_checked) for (n, r, a).
    """
    nOdd = a if a % 2 == 1 else a - 1
    best_pure = 0
    survivors: List[Tuple[int, List[int]]] = []
    leaves = 0

    def dfs(rem: int, max_w: int, sum_sf: int, prod_sf: int, rev_s: List[int]) -> None:
        nonlocal best_pure, leaves
        if rem == 0:
            leaves += 1
            if sum_sf < a or prod_sf <= best_pure:
                return
            s = list(reversed(rev_s))
            if a % 2 == 1 and r >= 2 and s[-2] == a:
                return
            if not check_seq_scp(n, a, s, 0, use_sc=False):
                survivors.append((prod_sf, s))
                if prod_sf > best_pure:
                    best_pure = prod_sf
            return
        # Note: cannot prune on best_pure until we don't drop survivors needed for SC,
        # unless we only care about prod > best_pure // 4? Actually we only need to keep
        # survivors with prod_sf > best_pure? Wait: a smaller-product seq could fail SC at T!
        # So for pure_K we can prune by prod_sf * (max_w ** rem) <= best_pure ONLY if not use_sc,
        # or if use_sc we prune below T_lo when searching SC.
        if not use_sc and prod_sf * (max_w ** rem) <= best_pure:
            return
        if sum_sf + rem * max_w < a:
            return
        for w in range(max_w, 1, -2):
            dfs(rem - 1, w, sum_sf + w, prod_sf * w, rev_s + [w])

    if not use_sc:
        dfs(r, nOdd, 0, 1, [])
        return best_pure, best_pure, leaves

    # First find best_pure quickly with pruning
    def dfs_pure(rem: int, max_w: int, sum_sf: int, prod_sf: int, rev_s: List[int]) -> None:
        nonlocal best_pure, leaves
        if rem == 0:
            leaves += 1
            if sum_sf < a or prod_sf <= best_pure:
                return
            s = list(reversed(rev_s))
            if a % 2 == 1 and r >= 2 and s[-2] == a:
                return
            if not check_seq_scp(n, a, s, 0, use_sc=False):
                if prod_sf > best_pure:
                    best_pure = prod_sf
            return
        if prod_sf * (max_w ** rem) <= best_pure or sum_sf + rem * max_w < a:
            return
        for w in range(max_w, 1, -2):
            dfs_pure(rem - 1, w, sum_sf + w, prod_sf * w, rev_s + [w])

    dfs_pure(r, nOdd, 0, 1, [])
    if best_pure == 0:
        return 0, 0, leaves

    # Collect all sequences with prod > best_pure // 4? Wait: any T >= best_pure // 4 is possible,
    # Wait: could SC fail at T = best_pure - 1 on a sequence with prod in (T, 4*T]?
    # Test T = best_pure_prev down? Even simpler: collect all sequences NOT killed by pure_K with p > T_floor,
    # start T_floor = (best_pure + 3) // 4 - 1? No, check T = best_pure first (already true!),
    # then test canonical candidate T's in descending order among products <= best_pure!
    T_min_needed = (best_pure + 3) // 4
    cands_set = {best_pure}
    surv_ge: List[Tuple[int, List[int]]] = []

    def dfs_sc(rem: int, max_w: int, sum_sf: int, prod_sf: int, rev_s: List[int]) -> None:
        if rem == 0:
            if sum_sf < a or prod_sf < T_min_needed:
                return
            s = list(reversed(rev_s))
            if a % 2 == 1 and r >= 2 and s[-2] == a:
                return
            if not check_seq_scp(n, a, s, 0, use_sc=False):
                surv_ge.append((prod_sf, s))
                if prod_sf <= best_pure:
                    cands_set.add(prod_sf)
            return
        if prod_sf * (max_w ** rem) < T_min_needed or sum_sf + rem * max_w < a:
            return
        for w in range(max_w, 1, -2):
            dfs_sc(rem - 1, w, sum_sf + w, prod_sf * w, rev_s + [w])

    dfs_sc(r, nOdd, 0, 1, [])
    # Wait: a sequence with prod < T_min_needed can NEVER fail at T >= T_min_needed (since p <= T => skipped),
    # and any sequence with prod >= T_min_needed that fails at some T forces T_cap >= prod!
    # Wait: if ALL sequences in surv_ge with p > T are killed at T, then T is valid!
    cands = sorted(cands_set)
    # Binary search on cands (plus note: check monotonicity or just find largest T that fails + next valid):
    best_sc = best_pure
    # Test all cands from smallest to largest (there are usually <= 20 unique products in [T_min_needed, best_pure]):
    if len(cands) <= 40:
        for T in cands:
            if T * 4 < best_pure:
                continue
            if all(check_seq_scp(n, a, s, T, use_sc=True) for p, s in surv_ge if p > T):
                best_sc = T
                break
    else:
        lo, hi = 0, len(cands) - 1
        while lo < hi:
            mid = (lo + hi) // 2
            T = cands[mid]
            if T * 4 >= best_pure and all(check_seq_scp(n, a, s, T, use_sc=True) for p, s in surv_ge if p > T):
                hi = mid
            else:
                lo = mid + 1
        best_sc = cands[lo]
    return best_pure, best_sc, leaves


def emit_lean_table(table: Dict[int, Dict[int, Dict[int, Dict[str, int]]]]) -> str:
    """Emit Lean 4 computable lookup functions `scCapTable17..20` matching `RelationCaps.lean`."""
    lines: List[str] = []
    for n in [17, 18, 19, 20]:
        lines.append(f"def scCap{n} (r a : ℕ) : ℕ :=")
        lines.append("  match r with")
        for r in range(4, 12):
            entries = ", ".join(
                f"({a}, {table[n][r][a]['sc_scp']})" for a in range(r + 1, n + 1)
            )
            lines.append(f"  | {r} => lookupCap a [{entries}]")
        lines.append("  | _ => 0")
        lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Compute profile-level SC/SCP Gram-det caps for n=17..20, r=4..11.")
    parser.add_argument("--json", type=str, default="", help="Optional JSON output path.")
    parser.add_argument("--emit-lean", action="store_true", help="Print Lean lookup table snippets.")
    parser.add_argument("--no-sc", action="store_true", help="Compute pure-K caps only (skip r6CountOddAux).")
    args = parser.parse_args()

    t0 = time.time()
    table: Dict[int, Dict[int, Dict[int, Dict[str, int]]]] = {}
    for n in [17, 18, 19, 20]:
        table[n] = {}
        print(f"=== n = {n} (delta_lo = {RIESZ_DELTA_LO[n][0]}/{RIESZ_DELTA_LO[n][1]}) ===")
        for r in range(4, 12):
            table[n][r] = {}
            entries = []
            for a in range(r + 1, n + 1):
                pure_cap, sc_cap, vis = find_scp_cap(n, r, a, use_sc=(not args.no_sc))
                table[n][r][a] = {
                    "pure_K": pure_cap,
                    "sc_scp": sc_cap,
                    "gFull": gFull(r, a),
                    "leaves": vis,
                }
                entries.append(f"{a}:{sc_cap}")
            print(f"  r={r:2d}: " + " ".join(entries))
    print(f"Total elapsed: {time.time() - t0:.2f}s")

    if args.emit_lean:
        print("\n-- Lean 4 tables --")
        print(emit_lean_table(table))

    if args.json:
        with open(args.json, "w") as f:
            json.dump(table, f, indent=2)
        print(f"Wrote {args.json}")


if __name__ == "__main__":
    main()
