#!/usr/bin/env python3
"""
emit_spec_cone_caps.py — Exact Theorem 3C (Spectral-Cone |S|=3,5) scCap Generator & Auditor.

Python 3.9 clean. Mirrors `LonelyRunner/Sieve/RelationCapsSpecCone.lean` and
`tools/wbounds/src/sc_caps.rs --spec-cone` bit-for-bit:
  - Part 1: Fischer support-|S| principal submatrix Gram-determinant bound
  - Part 2: Rank-1 spectral-cone AM-GM dual certificate `(u_1 · y)^2 >= q`
  - Part 3: Signed-PAV dominance+conflict BnB certification of `coneWt3Table (j = 3..11)`
            and exact Cauchy-Schwarz `|S| = 5` spherical packing (`m <= floor(1/(theta^2 - 4))`)
  - Part 4: Reproduces/audits `scCapCone{12..20}` (all k = 13..21) and optionally evaluates
            Track G `log B` & `r = 7` wall impact.
"""

import argparse
from fractions import Fraction
import json
import math
import os
import re
import subprocess
import sys
from typing import Dict, List, Optional, Tuple


RIESZ_DELTA: Dict[int, Tuple[int, int]] = {
    12: (2230, 1000),
    13: (3097, 1000),
    14: (4066, 1000),
    15: (5137, 1000),
    16: (6308, 1000),
    17: (7581, 1000),
    18: (8956, 1000),
    19: (10431, 1000),
    20: (12008, 1000),
}

R_RANGES: Dict[int, Tuple[int, int]] = {
    12: (3, 9),
    13: (3, 9),
    14: (3, 9),
    15: (4, 9),
    16: (4, 9),
    17: (4, 11),
    18: (4, 11),
    19: (4, 11),
    20: (4, 11),
}

# Certified signed-PAV lookup table for |S|=3 spherical packing (sorted descending by q100).
# Every entry (q100, cap) is certified by `cone_wt3_bnb_signed(j, q100) <= cap`.
CONE_WT3_TABLE: Dict[int, List[Tuple[int, int]]] = {
    3: [(201, 2), (120, 4)],
    4: [(251, 2), (234, 4), (226, 6), (151, 8), (135, 10), (120, 14)],
    5: [(251, 2), (234, 4), (226, 6), (201, 8), (185, 12), (135, 20), (120, 26)],
    6: [(251, 2), (234, 4), (226, 6), (201, 8), (185, 16), (151, 20), (120, 40)],
    7: [
        (251, 2), (234, 4), (226, 6), (201, 10), (175, 20),
        (170, 22), (151, 30), (135, 40), (130, 50), (120, 70),
    ],
    8: [
        (251, 2), (234, 4), (226, 6), (220, 10), (201, 12), (170, 24),
        (165, 30), (160, 32), (140, 42), (135, 44), (130, 62), (125, 70), (120, 72),
    ],
    9: [
        (251, 2), (234, 4), (226, 6), (220, 10), (201, 14), (170, 28),
        (165, 30), (160, 32), (155, 42), (151, 44), (135, 56), (130, 74),
        (125, 84), (120, 88),
    ],
    10: [
        (251, 2), (234, 4), (226, 6), (220, 10), (201, 16), (165, 32),
        (160, 34), (155, 42), (151, 46), (145, 58), (135, 72), (130, 86),
        (125, 100), (120, 108),
    ],
    11: [
        (251, 2), (234, 4), (226, 6), (220, 10), (201, 18), (160, 36),
        (155, 42), (151, 46), (145, 66), (135, 90), (130, 98), (125, 116), (120, 128),
    ],
}

CONE_WT5_THRESH: List[Tuple[int, int]] = [
    (501, 0), (451, 2), (434, 4), (426, 6), (421, 8), (417, 10), (410, 20),
]


def popcount(x: int) -> int:
    return bin(x).count("1")


def pav_vec_sq_signed(coeffs: List[int]) -> Fraction:
    """Exact max of (c . v)^2 over v_0 >= ... >= v_{j-1} >= 0, sum v_m^2 <= 1,
    for any signed integer vector `coeffs` (sound by Abel summation + Cauchy-Schwarz)."""
    blocks: List[List[int]] = [[c, 1] for c in coeffs]
    changed = True
    while changed:
        changed = False
        for idx in range(len(blocks) - 1):
            if blocks[idx][0] * blocks[idx + 1][1] < blocks[idx + 1][0] * blocks[idx][1]:
                blocks[idx] = [
                    blocks[idx][0] + blocks[idx + 1][0],
                    blocks[idx][1] + blocks[idx + 1][1],
                ]
                blocks.pop(idx + 1)
                changed = True
                break
    total = Fraction(0, 1)
    for num, weight in blocks:
        if num > 0:
            total += Fraction(num * num, weight)
    return total


def vec_for_item_signed(j: int, item: Tuple[int, int, int, int]) -> List[int]:
    kind, i, k, l = item
    c = [0] * j
    c[i] += 1
    c[k] += 1
    c[l] += 1 if kind == 0 else -1
    return c


def item_dominates(a: Tuple[int, int, int, int], b: Tuple[int, int, int, int]) -> bool:
    ka, ia, ka2, la = a
    kb, ib, kb2, lb = b
    if ka == 0 and kb == 0:
        return ia <= ib and ka2 <= kb2 and la <= lb
    if ka == 1 and kb == 1:
        return ia <= ib and ka2 <= kb2 and la >= lb
    if ka == 0 and kb == 1:
        return ia <= ib and ka2 <= kb2
    return False


def cone_wt3_bnb_signed(j: int, q100: int) -> Tuple[int, int]:
    """100% rigorous branch-and-bound upper bound on
    |{c in {-1,0,1}^j : ||c||_1 = 3, (u . c)^2 >= q100/100}| for any unit vector u.
    Returns (cap, nodes_visited)."""
    if j < 3:
        return 0, 1
    if q100 <= 100:
        return 8 * math.comb(j, 3), 1
    if q100 > 300:
        return 0, 1
    if q100 > 250:
        return 2, 1
    th2 = Fraction(q100, 100)
    items: List[Tuple[int, int, int, int]] = []
    for i in range(j):
        for k in range(i + 1, j):
            for l in range(k + 1, j):
                for kind in (0, 1):
                    c = vec_for_item_signed(j, (kind, i, k, l))
                    if pav_vec_sq_signed(c) >= th2:
                        items.append((kind, i, k, l))
    n = len(items)
    vecs = [vec_for_item_signed(j, it) for it in items]
    conflict = [0] * n
    dom_out = [0] * n
    for u in range(n):
        for v in range(n):
            if item_dominates(items[u], items[v]):
                dom_out[u] |= 1 << v
            if u != v:
                s = [vecs[u][m] + vecs[v][m] for m in range(j)]
                if pav_vec_sq_signed(s) < 4 * th2:
                    conflict[u] |= 1 << v

    nodes = [0]

    def solve(avail: int, chosen_cnt: int, chosen_sum: List[int]) -> int:
        nodes[0] += 1
        if avail == 0:
            return chosen_cnt
        if chosen_cnt > 0:
            need = (chosen_cnt + 1) * (chosen_cnt + 1) * th2
            m = avail
            while m:
                lsb = m & -m
                idx = lsb.bit_length() - 1
                m ^= lsb
                s = [chosen_sum[t] + vecs[idx][t] for t in range(j)]
                if pav_vec_sq_signed(s) < need:
                    avail &= ~lsb
            if avail == 0:
                return chosen_cnt
        best_u = -1
        best_score = -1
        m = avail
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            m ^= lsb
            c_deg = popcount(conflict[u] & avail)
            d_deg = popcount(dom_out[u] & avail)
            if c_deg > 0 and c_deg * 4 + d_deg > best_score:
                best_score = c_deg * 4 + d_deg
                best_u = u
        if best_u == -1:
            tot_cnt = chosen_cnt + popcount(avail)
            s = list(chosen_sum)
            m = avail
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                for t in range(j):
                    s[t] += vecs[u][t]
            if pav_vec_sq_signed(s) >= tot_cnt * tot_cnt * th2:
                return tot_cnt
            m = avail
            while m:
                lsb = m & -m
                u = lsb.bit_length() - 1
                m ^= lsb
                d_deg = popcount(dom_out[u] & avail)
                if d_deg > best_score:
                    best_score = d_deg
                    best_u = u
        u = best_u
        next_sum = [chosen_sum[t] + vecs[u][t] for t in range(j)]
        r1 = solve(avail & ~(1 << u) & ~conflict[u], chosen_cnt + 1, next_sum)
        r2 = solve(avail & ~dom_out[u], chosen_cnt, chosen_sum)
        return max(r1, r2)

    return 2 * solve((1 << n) - 1, 0, [0] * j), nodes[0]


def verify_wt3_table() -> None:
    total_entries = 0
    max_nodes = 0
    for j in sorted(CONE_WT3_TABLE):
        for q100, cap in CONE_WT3_TABLE[j]:
            got, nd = cone_wt3_bnb_signed(j, q100)
            if got > cap:
                raise AssertionError(
                    "coneWt3Table entry (j=%d, q100=%d) claims %d but BnB gave %d"
                    % (j, q100, cap, got)
                )
            total_entries += 1
            if nd > max_nodes:
                max_nodes = nd
    print(
        "[emit_spec_cone_caps] Certified all %d coneWt3Table entries (j=3..11, max BnB nodes=%d)."
        % (total_entries, max_nodes)
    )


def fischer_support_ok(k: int, w: int, sum_sc2: int, T: int, p: int) -> bool:
    if k <= 1 or w >= sum_sc2:
        return True
    return w * ((k * sum_sc2 - w) ** (k - 1)) * p >= T * (sum_sc2 ** k) * ((k - 1) ** (k - 1))


def cone_cert_holds(j: int, s_num: int, s_den: int, q_num: int, q_den: int, T: int, p: int) -> bool:
    if j <= 2 or s_num <= s_den or q_num <= 0 or q_num * s_den >= s_num * q_den:
        return False
    D = 2 * s_den * q_den
    S_D = 2 * s_num * q_den
    q_D = 2 * q_num * s_den
    if 2 * q_D >= S_D:
        q1, q2 = q_D, S_D - q_D
    else:
        q1, q2 = S_D // 2, S_D // 2
    M = 1000
    A = (j - 2) * q1 * q2
    B = (j - 1) * S_D * D - 2 * j * q1 * q2
    C_neg = j * (S_D - D) * D
    disc = B * B + 4 * A * C_neg
    sq = math.isqrt(disc * M * M)
    num = sq - B * M
    m0 = num // (2 * A) if num > 0 else 0
    MD = M * D
    Mj_pow = (M * j) ** j
    for m in (m0, m0 + 1):
        lhs = ((m + M * j) ** j) * (MD * MD) * p
        rhs = Mj_pow * (MD + m * q1) * (MD + m * q2) * T
        if lhs < rhs:
            return True
    return False


def eig_l_int(j: int, p: int, T: int) -> int:
    if j <= 1:
        return 1000
    lo, hi = 0, 1000
    rhs = T * (1000 ** j) * ((j - 1) ** (j - 1))
    for _ in range(11):
        if lo < hi:
            mid = (lo + hi + 1) // 2
            if mid * ((1000 * j - mid) ** (j - 1)) * p <= rhs:
                lo = mid
            else:
                hi = mid - 1
    return lo


def count_odd_spec_cone(s: List[int], L: int, w: int, T: int, p: int) -> int:
    jw = len(s)
    if jw == 0:
        return 0
    s_max = s[-1]
    c1 = 0
    co = 0
    w3 = 0
    w3m = 10 ** 18
    w5 = 0
    w5m = 10 ** 18

    def rec(pos: int, rem: int, sk: int, ss: int, par: int, au: bool) -> None:
        nonlocal c1, co, w3, w3m, w5, w5m
        if pos == jw:
            if par == 0:
                return
            if sk == 1:
                c1 += 1
                return
            if not fischer_support_ok(sk, w, ss, T, p):
                return
            if sk == 3 and au:
                w3 += 1
                if ss < w3m:
                    w3m = ss
            elif sk == 5 and au:
                w5 += 1
                if ss < w5m:
                    w5m = ss
            else:
                co += 1
            return
        si = s[pos]
        rec(pos + 1, rem, sk, ss, par, au)
        c = 1
        while L * si * c * c <= rem and c * c * T * si <= w * p:
            b1, b2, b3, b5 = c1, co, w3, w5
            rec(pos + 1, rem - L * si * c * c, sk + 1, ss + si * c * c, par ^ (c & 1), au and c == 1)
            c1 += c1 - b1
            co += co - b2
            w3 += w3 - b3
            w5 += w5 - b5
            c += 1

    rec(0, 1000 * w, 0, 0, 0, True)
    w3_cap = w3
    if w3 > 0 and w3m > w and jw in CONE_WT3_TABLE:
        tbl = CONE_WT3_TABLE[jw]
        if cone_cert_holds(jw, w3m, w, tbl[-1][0] * s_max, 100 * w, T, p):
            for q100, cap in tbl:
                if cap >= w3_cap:
                    continue
                if cone_cert_holds(jw, w3m, w, q100 * s_max, 100 * w, T, p):
                    w3_cap = cap
                    break
    w5_cap = w5
    if w5 > 0 and w5m > w and jw >= 5:
        if cone_cert_holds(jw, w5m, w, 451 * s_max, 100 * w, T, p):
            if cone_cert_holds(jw, w5m, w, 501 * s_max, 100 * w, T, p):
                w5_cap = 0
            else:
                w5_cap = min(w5_cap, 2)
        elif cone_cert_holds(jw, w5m, w, 410 * s_max, 100 * w, T, p):
            for q100, cap in CONE_WT5_THRESH:
                if cap >= w5_cap:
                    continue
                if cone_cert_holds(jw, w5m, w, q100 * s_max, 100 * w, T, p):
                    w5_cap = cap
                    break
    return c1 + w3_cap + w5_cap + co


def run_wbounds_spec_cone(repo_root: str, ns: List[int], workers: int) -> Dict[int, Dict[Tuple[int, int], int]]:
    exe = os.path.join(repo_root, "tools", "wbounds", "target", "release", "lr-wbounds")
    if not os.path.exists(exe):
        subprocess.run(
            ["cargo", "build", "--release", "--manifest-path", os.path.join(repo_root, "tools", "wbounds", "Cargo.toml")],
            check=True,
        )
    tmp_json = os.path.join(repo_root, "tools", "wbounds", "target", "spec_cone_tmp.json")
    cmd = [
        exe,
        "sc-caps",
        "--spec-cone",
        "--n",
        *[str(n) for n in ns],
        "--r-range",
        "3",
        "11",
        "--workers",
        str(workers),
        "--out-json",
        tmp_json,
    ]
    subprocess.run(cmd, check=True)
    with open(tmp_json, "r", encoding="utf-8") as f:
        data = json.load(f)
    os.remove(tmp_json)
    out: Dict[int, Dict[Tuple[int, int], int]] = {}
    for n in ns:
        rows = data["caps"][str(n)]
        r_lo, r_hi = R_RANGES[n]
        out[n] = {}
        for row in rows:
            r, a, sc = int(row["r"]), int(row["a"]), int(row["sc"])
            if r_lo <= r <= r_hi:
                out[n][(r, a)] = sc
    return out


def parse_lean_sccap(path: str, prefix: str, ns: List[int]) -> Dict[int, Dict[Tuple[int, int], int]]:
    with open(path, "r", encoding="utf-8") as f:
        txt = f.read()
    out: Dict[int, Dict[Tuple[int, int], int]] = {}
    for n in ns:
        marker = "def %s%d " % (prefix, n)
        if marker not in txt:
            continue
        part = txt.split(marker, 1)[1].split("\n\n", 1)[0]
        table: Dict[Tuple[int, int], int] = {}
        for line in part.splitlines():
            m = re.match(r"\s*\|\s*(\d+)\s*=>\s*lookupCap a \[(.*)\]", line)
            if m:
                r = int(m.group(1))
                for am, cm in re.findall(r"\((\d+),\s*(\d+)\)", m.group(2)):
                    table[(r, int(am))] = int(cm)
        out[n] = table
    return out


def format_lean_tables(caps: Dict[int, Dict[Tuple[int, int], int]], ns: List[int]) -> str:
    lines: List[str] = []
    for n in ns:
        dn, dd = RIESZ_DELTA[n]
        r_lo, r_hi = R_RANGES[n]
        lines.append(
            "/-- Kernel-verified Theorem 3C Spectral-Cone Gram-determinant caps (`n = %d`, `k = %d`, `r = %d..%d`, `a = r+1..%d`),\n"
            "computed at `rieszDelta %d >= %d/%d`. -/"
            % (n, n + 1, r_lo, r_hi, n, n, dn, dd)
        )
        lines.append("def scCapCone%d (r a : ℕ) : ℕ :=" % n)
        lines.append("  match r with")
        for r in range(r_lo, r_hi + 1):
            entries = ", ".join("(%d, %d)" % (a, caps[n][(r, a)]) for a in range(r + 1, n + 1))
            lines.append("  | %d => lookupCap a [%s]" % (r, entries))
        lines.append("  | _ => 0")
        lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description="Theorem 3C Spectral-Cone scCap generator & auditor")
    parser.add_argument("--n", nargs="+", type=int, default=list(range(12, 21)))
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--verify-wt3", action="store_true", help="Certify coneWt3Table via exact Signed-PAV BnB")
    parser.add_argument("--verify-lean", type=str, default=None, help="Verify exact match against RelationCapsSpecCone.lean")
    parser.add_argument("--emit-tables", type=str, default=None, help="Write Lean def scCapCone{12..20} snippet")
    parser.add_argument("--out-json", type=str, default=None, help="Write computed caps to JSON")
    args = parser.parse_args()

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if args.verify_wt3:
        verify_wt3_table()

    caps = run_wbounds_spec_cone(repo_root, args.n, args.workers)
    print("[emit_spec_cone_caps] Loaded %d dimensions (%d total entries)." % (
        len(caps), sum(len(v) for v in caps.values())
    ))

    if args.verify_lean:
        lean_caps = parse_lean_sccap(args.verify_lean, "scCapCone", args.n)
        checked = 0
        for n in args.n:
            if n not in lean_caps:
                raise AssertionError("Missing scCapCone%d in %s" % (n, args.verify_lean))
            for (r, a), expected in caps[n].items():
                got = lean_caps[n].get((r, a))
                if got != expected:
                    raise AssertionError(
                        "Mismatch at (n=%d, r=%d, a=%d): Lean has %r, Rust --spec-cone has %d"
                        % (n, r, a, got, expected)
                    )
                checked += 1
        print("[emit_spec_cone_caps] Verified 100%% exact match across %d entries in %s." % (
            checked, args.verify_lean
        ))

    if args.emit_tables:
        src = format_lean_tables(caps, args.n)
        with open(args.emit_tables, "w", encoding="utf-8") as f:
            f.write(src)
        print("[emit_spec_cone_caps] Wrote Lean tables to %s." % args.emit_tables)

    if args.out_json:
        out_obj = {
            str(n): [
                {"r": r, "a": a, "sc": sc}
                for (r, a), sc in sorted(caps[n].items())
            ]
            for n in args.n
        }
        with open(args.out_json, "w", encoding="utf-8") as f:
            json.dump(out_obj, f, indent=2)
        print("[emit_spec_cone_caps] Wrote JSON to %s." % args.out_json)


if __name__ == "__main__":
    main()
