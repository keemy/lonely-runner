#!/usr/bin/env python3
"""Concrete-Q Tight-Orbit & BadAllS_0 Pure-Kernel Lean 4 Certificate Emitter.

Implements Breakthrough #1 (`ideas/BREAKTHROUGH_RESEARCH_MATH.md` §C):
  1. Concrete-Q `TightMaskTree` & pure-`Nat` `ConcreteMaskTree` builders matching
     `LonelyRunner/Sieve/CompositeTightConcreteQ.lean` (`checkConcreteBoxQ`,
     `checkTightMaskTreeConcreteQ`, `checkConcreteMaskTree`,
     `checkZero0MaskTreeConcreteQ`, `checkZero0ConcreteMaskTree`).
  2. Theorem 1B `BadAllS_0` `x d(d-1)`-normalized `TightMaskTree` family builder
     (`checkNormMaskTreesBadAllS0`) and static `Trie8` RUP emitter
     (`checkBadAllS0StaticOrig`).
  3. Exact `(1 + Q * a)` 2-branch concrete-Q static `Trie8` RUP emitter
     (`checkConcreteStaticOrigZero0` + `checkConcreteStaticOrigBranchB`) for `d = 5`.
  4. Full `k = 20` prime schedule (`p in [23, 743]`, 124 moduli, 100% with `v_2(L) <= 3`),
     `u19Base` (`Q = 307`), and `k = 21` (`d = 3` at `Q = 328`, `BadAllS_0` at `Q = 2200`).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Sequence, Tuple, Union

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))
import search_tight_q0 as sq0  # noqa: E402

DEFAULT_RUP_BIN = (
    "/Users/negative/.gemini/antigravity/brain/"
    "558663a3-23bf-4a0b-b9d4-b2bbbfbd06fd/scratch/cdcl_rup"
)
DEFAULT_SAT_BIN = sq0.DEFAULT_SAT_BIN
U19_BASE = list(sq0.U19_BASE)


def popcount(x: int) -> int:
    return bin(x).count("1")


def primes_in(lo: int, hi: int) -> List[int]:
    out: List[int] = []
    for n in range(max(2, lo), hi + 1):
        if all(n % d != 0 for d in range(2, int(n ** 0.5) + 1)):
            out.append(n)
    return out


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1 if n > 0 else 99


def concrete_cand_k(Q: int, d: int, a_num: int, a_den: int, s: int) -> int:
    """Exact match to Lean `concreteCandK Q d aNum aDen s`."""
    lhs = a_num * d * Q
    rhs = a_den * s
    if lhs < rhs:
        return 0
    return (lhs - rhs) // (a_den * d) + 1


def check_concrete_box_exact(
    K: int, base: Sequence[int], Q: int, d: int,
    a_num: int, a_den: int, b_num: int, b_den: int, s: int, k: int
) -> bool:
    """Exact Python mirror of Lean `checkConcreteBoxQBase`."""
    if not (Q > 0 and d > 0 and a_den > 0 and b_den > 0):
        return False
    T = s + k * d
    if not (a_num * d * Q < a_den * T and T * b_den < b_num * d * Q):
        return False
    N = K + 1
    for i in range(K):
        bi = base[i]
        if bi <= 0:
            return False
        ci = N * bi
        ai = (ci * a_num) // a_den
        if ci * b_num > (ai + 1) * b_den:
            return False
    return True


def check_alls0_box_exact(
    K: int, base: Sequence[int], Q: int, d: int,
    a_num: int, a_den: int, b_num: int, b_den: int
) -> bool:
    """Exact Python mirror of Lean `checkAllS0BoxQBase`."""
    if not (Q > 0 and d > 0 and a_den > 0 and b_den > 0):
        return False
    for s0 in range(d):
        k = concrete_cand_k(Q, d, a_num, a_den, s0)
        T = s0 + k * d
        if not (a_num * d * Q < a_den * T and T * b_den < b_num * d * Q):
            return False
    N = K + 1
    for i in range(K):
        bi = base[i]
        if bi <= 0:
            return False
        ci = N * bi
        ai = (ci * a_num) // a_den
        if ci * b_num > (ai + 1) * b_den:
            return False
    return True


# ---------------------------------------------------------------------------
# 1. Concrete-Q & BadAllS_0 Mask Tree Structures and Builders
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class DiagLeaf:
    j: int

    def size(self) -> int:
        return 1

    def to_tight_lean(self, indent: int = 0) -> str:
        return f".diag {self.j}"

    def to_concrete_lean(self) -> str:
        return f".diag {self.j}"

    def to_indexed_lean(self, entry_idx: Dict[Tuple[int, int, int, int, int], int]) -> str:
        return f".diag {self.j}"


@dataclass(frozen=True)
class WitnessLeaf:
    a_num: int
    a_den: int
    b_num: int
    b_den: int
    s: int
    k: int

    def size(self) -> int:
        return 1

    def to_tight_lean(self, indent: int = 0) -> str:
        return (
            f".witness (mkRat {self.a_num} {self.a_den}) "
            f"(mkRat {self.b_num} {self.b_den}) {self.s}"
        )

    def to_concrete_lean(self) -> str:
        return (
            f".witness {self.a_num} {self.a_den} "
            f"{self.b_num} {self.b_den} {self.s} {self.k}"
        )

    def to_indexed_lean(self, entry_idx: Dict[Tuple[int, int, int, int, int], int]) -> str:
        idx = entry_idx[(self.a_num, self.a_den, self.b_num, self.b_den, self.s)]
        return f".witness {idx} {self.k}"


@dataclass(frozen=True)
class SplitMaskBranch:
    coord: int
    mask: int
    in_mask: "MaskNode"
    out_mask: "MaskNode"

    def size(self) -> int:
        return 1 + self.in_mask.size() + self.out_mask.size()

    def to_tight_lean(self, indent: int = 0) -> str:
        pad = " " * (indent + 2)
        s_in = self.in_mask.to_tight_lean(indent + 2)
        s_out = self.out_mask.to_tight_lean(indent + 2)
        return f".splitMask {self.coord} {self.mask}\n{pad}({s_in})\n{pad}({s_out})"

    def to_concrete_lean(self) -> str:
        return (
            f".splitMask {self.coord} {self.mask} "
            f"({self.in_mask.to_concrete_lean()}) "
            f"({self.out_mask.to_concrete_lean()})"
        )

    def to_indexed_lean(self, entry_idx: Dict[Tuple[int, int, int, int, int], int]) -> str:
        return (
            f".splitMask {self.coord} {self.mask} "
            f"({self.in_mask.to_indexed_lean(entry_idx)}) "
            f"({self.out_mask.to_indexed_lean(entry_idx)})"
        )


MaskNode = Union[DiagLeaf, WitnessLeaf, SplitMaskBranch]


@dataclass(frozen=True)
class ConcreteRule:
    a_num: int
    a_den: int
    b_num: int
    b_den: int
    s: int
    k: int
    good_masks: Tuple[int, ...]
    fail_counts: Tuple[int, ...]
    total_uncond: int


def make_concrete_rules(
    K: int, base: Sequence[int], d: int, Q: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    alls0: bool = False,
) -> List[ConcreteRule]:
    N = K + 1
    M = N // d
    full = (1 << d) - 1
    best: Dict[Tuple[int, ...], ConcreteRule] = {}
    for a, b, _, A in ivs:
        an, ad = a.numerator, a.denominator
        bn, bd = b.numerator, b.denominator
        if alls0:
            if not all(
                (an * d * Q < ad * (s0 + concrete_cand_k(Q, d, an, ad, s0) * d)
                 and (s0 + concrete_cand_k(Q, d, an, ad, s0) * d) * bd < bn * d * Q)
                for s0 in range(d)
            ):
                continue
        for s in range(1, d):
            k = concrete_cand_k(Q, d, an, ad, s)
            T = s + k * d
            if not (an * d * Q < ad * T and T * bd < bn * d * Q):
                continue
            good: List[int] = []
            fc: List[int] = []
            ok = True
            uncond = 0
            for i in range(K):
                mask = 0
                for mi in range(d):
                    rem = (A[i] + s * M * mi) % N
                    if rem != 0 and rem != K:
                        mask |= 1 << mi
                if mask == 0:
                    ok = False
                    break
                good.append(mask)
                fc.append(d - popcount(mask))
                if mask == full:
                    uncond += 1
            if not ok:
                continue
            key = tuple(good)
            if key not in best:
                best[key] = ConcreteRule(an, ad, bn, bd, s, k, key, tuple(fc), uncond)
    rules = list(best.values())
    rules.sort(key=lambda r: (-r.total_uncond, sum(r.fail_counts)))
    return rules


def build_mask_tree_from_rules(
    K: int, base: Sequence[int], d: int,
    rules: Sequence[ConcreteRule],
    init_allowed: Sequence[int],
    node_limit: int = 25000,
) -> Tuple[Optional[MaskNode], int]:
    start = tuple(init_allowed)
    compat_init = [
        r for r in rules if all((start[i] & r.good_masks[i]) != 0 for i in range(K))
    ]
    diags = [tuple(1 << ((j * base[i]) % d) for i in range(K)) for j in range(d)]
    nodes = [0]

    def rec(allowed: Tuple[int, ...], compat: List[ConcreteRule]) -> Optional[MaskNode]:
        nodes[0] += 1
        if nodes[0] > node_limit:
            return None
        if any(a == 0 for a in allowed):
            return DiagLeaf(0)
        for j, dt in enumerate(diags):
            if all((allowed[i] & ~dt[i]) == 0 for i in range(K)):
                return DiagLeaf(j)
        for r in compat:
            if all((allowed[i] & ~r.good_masks[i]) == 0 for i in range(K)):
                return WitnessLeaf(r.a_num, r.a_den, r.b_num, r.b_den, r.s, r.k)
        if not compat:
            return None
        best_r = min(
            compat,
            key=lambda r: (
                sum(1 for i in range(K) if (allowed[i] & ~r.good_masks[i]) != 0),
                sum(popcount(allowed[i] & ~r.good_masks[i]) for i in range(K)),
            ),
        )
        fail_coords = [i for i in range(K) if (allowed[i] & ~best_r.good_masks[i]) != 0]
        if not fail_coords:
            return None
        c = min(
            fail_coords,
            key=lambda i: (
                popcount(allowed[i] & ~best_r.good_masks[i]),
                -popcount(allowed[i] & best_r.good_masks[i]),
            ),
        )
        m_good = allowed[c] & best_r.good_masks[c]
        m_bad = allowed[c] & ~best_r.good_masks[c]
        a1 = list(allowed)
        a1[c] = m_good
        left = rec(tuple(a1), [r for r in compat if (m_good & r.good_masks[c]) != 0])
        if left is None:
            return None
        a2 = list(allowed)
        a2[c] = m_bad
        right = rec(tuple(a2), [r for r in compat if (m_bad & r.good_masks[c]) != 0])
        if right is None:
            return None
        return SplitMaskBranch(c, m_good, left, right)

    tr = rec(start, compat_init)
    return tr, nodes[0]


def verify_mask_tree_exact(
    tree: MaskNode, K: int, base: Sequence[int], d: int, Q: int,
    init_allowed: Sequence[int], alls0: bool = False
) -> bool:
    N = K + 1
    M = N // d

    def rec(node: MaskNode, allowed: List[int]) -> bool:
        if isinstance(node, DiagLeaf):
            if not (0 <= node.j < d):
                return False
            for i in range(K):
                exp = 1 << ((node.j * base[i]) % d)
                if allowed[i] != 0 and allowed[i] != exp:
                    return False
            return True
        if isinstance(node, WitnessLeaf):
            if alls0:
                if not check_alls0_box_exact(K, base, Q, d, node.a_num, node.a_den, node.b_num, node.b_den):
                    return False
            else:
                if not check_concrete_box_exact(
                    K, base, Q, d, node.a_num, node.a_den, node.b_num, node.b_den, node.s, node.k
                ):
                    return False
            for i in range(K):
                ai = (N * base[i] * node.a_num) // node.a_den
                for mi in range(d):
                    if (allowed[i] >> mi) & 1:
                        rem = (ai + node.s * M * mi) % N
                        if rem == 0 or rem == K:
                            return False
            return True
        if isinstance(node, SplitMaskBranch):
            c = node.coord
            old = allowed[c]
            a1 = list(allowed)
            a1[c] = old & node.mask
            if not rec(node.in_mask, a1):
                return False
            a2 = list(allowed)
            a2[c] = old ^ (old & node.mask)
            return rec(node.out_mask, a2)
        return False

    return rec(tree, list(init_allowed))


# ---------------------------------------------------------------------------
# 2. Static Trie8 + RUP Proof Emitter (Concrete-Q 2-Branch & BadAllS_0)
# ---------------------------------------------------------------------------

def build_onehot_dimacs(K: int, d: int) -> List[List[int]]:
    cls: List[List[int]] = []
    for i in range(K):
        cls.append([i * d + v + 1 for v in range(d)])
    for i in range(K):
        for a in range(d):
            for b in range(a + 1, d):
                cls.append([-(i * d + a + 1), -(i * d + b + 1)])
    return cls


def build_struct_zero0_dimacs(K: int, d: int) -> List[List[int]]:
    """Exact match to Lean `structClausesZero0 K d`."""
    cls = build_onehot_dimacs(K, d)
    cls.append([1])
    cls.append([-(i * d + 1) for i in range(1, K)])
    return cls


def build_struct_branch_b_dimacs(K: int, base: Sequence[int], d: int, Q: int) -> Tuple[int, List[List[int]]]:
    """Exact match to Lean `structClausesBranchB K base d qInv`."""
    q_inv = pow(Q, -1, d)
    assert (Q * q_inv) % d == 1
    y0 = [((d - base[i] % d) * q_inv) % d for i in range(K)]
    y1 = [((1 + d - base[i] % d) * q_inv) % d for i in range(K)]
    cls = build_onehot_dimacs(K, d)
    cls.append([0 * d + y0[0] + 1])
    cls.append([-(i * d + y0[i] + 1) for i in range(1, K)])
    for i in range(1, K):
        pref = [-(j * d + y0[j] + 1) for j in range(1, i)]
        for v in range(d):
            if v != y0[i] and v != y1[i]:
                cls.append(pref + [-(i * d + v + 1)])
    return q_inv, cls


def build_struct_norm_dimacs(K: int, d: int) -> List[List[int]]:
    """Exact match to Lean `CompositeTightRUP.structClauses K d`."""
    cls = build_onehot_dimacs(K, d)
    cls.append([1])
    cls.append([-(i * d + 1) for i in range(1, K)])
    for i in range(1, K):
        pref = [-(j * d + 1) for j in range(1, i)]
        for v in range(2, d):
            cls.append(pref + [-(i * d + v + 1)])
    return cls


def dimacs_to_lean_lits(cl: Sequence[int]) -> List[int]:
    out: List[int] = []
    for x in cl:
        if x > 0:
            out.append(2 * (x - 1))
        else:
            out.append(2 * (-x - 1) + 1)
    return out


def build_concrete_box_list(
    K: int, base: Sequence[int], d: int, Q: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    alls0: bool = False,
) -> Tuple[List[Tuple[int, int, int, int, int, int]], List[List[int]]]:
    """Return `(box_tuples, dimacs_clauses)` matching Lean `concreteBoxClauseOf`/`boxNatClauseOf`."""
    N = K + 1
    M = N // d
    boxes: List[Tuple[int, int, int, int, int, int]] = []
    clauses: List[List[int]] = []
    seen = set()
    for a, b, _, A in ivs:
        an, ad = a.numerator, a.denominator
        bn, bd = b.numerator, b.denominator
        if alls0:
            if not check_alls0_box_exact(K, base, Q, d, an, ad, bn, bd):
                continue
        for s in range(1, d):
            k = concrete_cand_k(Q, d, an, ad, s)
            if not alls0:
                T = s + k * d
                if not (an * d * Q < ad * T and T * bd < bn * d * Q):
                    continue
            bl: List[int] = []
            ab = False
            for i in range(K):
                bads = [v for v in range(d) if (A[i] + s * M * v) % N in (0, K)]
                if len(bads) == d:
                    ab = True
                    break
                for v in bads:
                    bl.append(i * d + v + 1)
            if ab:
                continue
            key = tuple(bl)
            if key not in seen:
                seen.add(key)
                boxes.append((an, ad, bn, bd, s, k))
                clauses.append(bl)
    return boxes, clauses


def run_cdcl_rup_trimmed(
    rup_bin: str, nvars: int, struct_cls: Sequence[Sequence[int]],
    box_tuples: Sequence[Tuple[int, int, int, int, int, int]],
    box_cls: Sequence[Sequence[int]],
    seeds: Sequence[int] = (1,),
    timeout_s: float = 30.0,
) -> Tuple[List[Tuple[int, int, int, int, int, int]], List[List[int]], List[List[int]]]:
    """Run `cdcl_rup` across seeds and return the smallest `(used_boxes, all_db_clauses, hints_list)`."""
    all_cls = list(struct_cls) + list(box_cls)
    best_res = None
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "in.cnf")
        with open(cnf_p, "w") as f:
            f.write(f"p cnf {nvars} {len(all_cls)}\n")
            for cl in all_cls:
                f.write(" ".join(map(str, cl)) + " 0\n")
        for seed in seeds:
            rup_p = os.path.join(td, f"out_{seed}.rup")
            proc = subprocess.run(
                [rup_bin, cnf_p, rup_p, str(len(struct_cls)), str(seed)],
                capture_output=True, text=True, timeout=timeout_s,
            )
            if proc.returncode != 20:
                continue
            used_idxs: List[int] = []
            step_clauses: List[List[int]] = []
            step_hints: List[List[int]] = []
            with open(rup_p) as f:
                for line in f:
                    line = line.strip()
                    if line.startswith("USED_BOXES"):
                        parts = line.split()[1:]
                        used_idxs = [int(x) for x in parts]
                    elif line.startswith("STEP"):
                        lhs, rhs = line[4:].split("|")
                        cl_lits = [int(x) for x in lhs.split()]
                        hints = [int(x) for x in rhs.split()]
                        step_clauses.append(cl_lits)
                        step_hints.append(hints)
            if best_res is None or len(step_hints) < len(best_res[2]):
                used_boxes = [box_tuples[idx] for idx in used_idxs]
                db_clauses = (
                    [dimacs_to_lean_lits(cl) for cl in struct_cls]
                    + [dimacs_to_lean_lits(box_cls[idx]) for idx in used_idxs]
                    + step_clauses
                )
                best_res = (used_boxes, db_clauses, step_hints)
    if best_res is None:
        raise RuntimeError("cdcl_rup failed to produce UNSAT proof")
    return best_res


def build_trie8_dict(clauses: Sequence[List[int]]) -> dict:
    """Build nested dict matching `Trie8.get` indexing (0 -> root, k > 0 -> child k%8 at k//8)."""
    root: dict = {"v": None, "c": [None] * 8}
    for idx, cl in enumerate(clauses):
        node = root
        k = idx
        while k > 0:
            rem = k % 8
            k //= 8
            if node["c"][rem] is None:
                node["c"][rem] = {"v": None, "c": [None] * 8}
            node = node["c"][rem]
        node["v"] = cl
    return root


def format_trie8_expr(node: Optional[dict]) -> str:
    if node is None:
        return ".empty"
    v_str = "none" if node["v"] is None else f"(some [{','.join(map(str, node['v']))}])"
    kids = " ".join(
        ".empty" if ch is None else f"({format_trie8_expr(ch)})"
        for ch in node["c"]
    )
    return f".node {v_str} {kids}"


def emit_trie8_defs(prefix: str, clauses: Sequence[List[int]]) -> Tuple[List[str], str]:
    """Emit split `Trie8` definitions (2 levels deep = up to 64 sub-tries) to keep Lean elaboration O(1)."""
    root = build_trie8_dict(clauses)
    lines: List[str] = []
    n = len(clauses)
    if n <= 4000:
        # 1-level split (8 children)
        child_names = []
        for i in range(8):
            ch = root["c"][i]
            if ch is None:
                child_names.append(".empty")
            else:
                nm = f"{prefix}_t{i}"
                lines.append(f"private def {nm} : Trie8 RUPClause := {format_trie8_expr(ch)}")
                child_names.append(nm)
        v_str = "none" if root["v"] is None else f"(some [{','.join(map(str, root['v']))}])"
        lines.append(
            f"private def {prefix} : Trie8 RUPClause := .node {v_str} " + " ".join(child_names)
        )
    else:
        # 2-level split (up to 64 sub-tries)
        lvl1_names = []
        for i in range(8):
            ch1 = root["c"][i]
            if ch1 is None:
                lvl1_names.append(".empty")
                continue
            lvl2_names = []
            for j in range(8):
                ch2 = ch1["c"][j]
                if ch2 is None:
                    lvl2_names.append(".empty")
                else:
                    nm = f"{prefix}_t{i}_{j}"
                    lines.append(f"private def {nm} : Trie8 RUPClause := {format_trie8_expr(ch2)}")
                    lvl2_names.append(nm)
            v1 = "none" if ch1["v"] is None else f"(some [{','.join(map(str, ch1['v']))}])"
            nm1 = f"{prefix}_t{i}"
            lines.append(f"private def {nm1} : Trie8 RUPClause := .node {v1} " + " ".join(lvl2_names))
            lvl1_names.append(nm1)
        v0 = "none" if root["v"] is None else f"(some [{','.join(map(str, root['v']))}])"
        lines.append(
            f"private def {prefix} : Trie8 RUPClause := .node {v0} " + " ".join(lvl1_names)
        )
    return lines, prefix


def emit_rup_branch_lean(
    prefix: str,
    db_clauses: Sequence[List[int]],
    used_boxes: Sequence[Tuple[int, int, int, int, int, int]],
    step_hints: Sequence[List[int]],
    n_struct: int,
    box_type: str = "ConcreteBox",
    chunk_size: int = 2500,
) -> Tuple[List[str], int, int, int, List[Tuple[str, int, int]]]:
    """Emit `db`, `boxes`, chunked `hints` + `steps_cK` valid theorems for one static `Trie8` RUP proof."""
    lines: List[str] = []
    db_lines, db_name = emit_trie8_defs(f"db_{prefix}", db_clauses)
    lines.extend(db_lines)
    if box_type == "ConcreteBox":
        box_strs = [f"⟨{a},{ad},{b},{bd},{s},{k}⟩" for (a, ad, b, bd, s, k) in used_boxes]
        lines.append(f"private def boxes_{prefix} : List ConcreteBox := [" + ", ".join(box_strs) + "]")
    else:
        box_strs = [f"({a},{ad},{b},{bd},{s})" for (a, ad, b, bd, s, _k) in used_boxes]
        lines.append(f"private def boxes_{prefix} : List BoxNat := [" + ", ".join(box_strs) + "]")

    n_orig = n_struct + len(used_boxes)
    n_total = len(db_clauses)
    empty_id = n_total - 1
    assert db_clauses[empty_id] == [], f"Last clause not empty for {prefix}!"

    chunks_meta: List[Tuple[str, int, int]] = []
    cur = n_orig
    c_idx = 0
    for pos in range(0, len(step_hints), chunk_size):
        sub = step_hints[pos : pos + chunk_size]
        h_name = f"hints_{prefix}_c{c_idx}"
        # Sub-chunk hint lists into blocks of 80 so Lean elaborator never hits maxRecDepth
        if len(sub) <= 80:
            inner = ",\n  ".join("[" + ",".join(map(str, h)) + "]" for h in sub)
            lines.append(f"private def {h_name} : List (List ℕ) := [\n  {inner}\n]")
        else:
            sub_names = []
            for s_idx, sp in enumerate(range(0, len(sub), 80)):
                ssub = sub[sp : sp + 80]
                snm = f"{h_name}_s{s_idx}"
                inner = ",".join("[" + ",".join(map(str, h)) + "]" for h in ssub)
                lines.append(f"private def {snm} : List (List ℕ) := [{inner}]")
                sub_names.append(snm)
            lines.append(f"private def {h_name} : List (List ℕ) := [{', '.join(sub_names)}].flatten")
        thm_name = f"steps_{prefix}_c{c_idx}_valid"
        lines.append(
            f"private theorem {thm_name} : checkRUPRange {db_name} {cur} {h_name} = true := by decide +kernel"
        )
        chunks_meta.append((h_name, cur, cur + len(sub)))
        cur += len(sub)
        c_idx += 1
    assert cur == n_total
    return lines, n_orig, n_total, empty_id, chunks_meta


# ---------------------------------------------------------------------------
# 3. Full k = 20 Concrete-Q Prime Schedule (p in [23, 743], 124 moduli)
# ---------------------------------------------------------------------------

def compute_k20_schedule(
    ivs20: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    sat_bin: str = DEFAULT_SAT_BIN,
) -> List[Tuple[int, int, int]]:
    """Compute minimal `(p, L, Q = L*p)` with `v_2(L) <= 3` closing both `d = 4` and `d = 5`
    for EVERY prime `p in [23, 743]` (124 primes: 58 floor + p=331 + 65 top primes)."""
    base20 = list(range(1, 20))

    def closes_both(Q: int) -> bool:
        for d in (4, 5):
            K, N, M = 19, 20, 20 // d
            cl = build_onehot_dimacs(K, d)
            for j in range(d):
                cl.append([-(i * d + ((j * base20[i]) % d) + 1) for i in range(K)])
            _, bcls = build_concrete_box_list(K, base20, d, Q, ivs20, alls0=False)
            cl.extend(bcls)
            st, _, _ = sq0.run_cdcl(sat_bin, K * d, cl, K, d, timeout_s=8.0)
            if st != "UNSAT":
                return False
        return True

    L_order = [1, 2, 4, 8, 6, 12, 24]
    ps = primes_in(23, 743)

    def find_one(p: int) -> Tuple[int, int, int]:
        for L in L_order:
            if L * p < 254:
                continue
            if closes_both(L * p):
                return (p, L, L * p)
        raise RuntimeError(f"No concrete-Q closure found for p={p}")

    with ThreadPoolExecutor(max_workers=8) as ex:
        sched = list(ex.map(find_one, ps))
    return sched


# ---------------------------------------------------------------------------
# 4. Lean Module Generators
# ---------------------------------------------------------------------------

def emit_flagship_section(rup_bin: str) -> str:
    """Generate §7 flagship concrete pure-kernel closures to append to CompositeTightConcreteQ.lean."""
    ivs20 = sq0.get_intervals_base(19, list(range(1, 20)))
    ivs20_u19 = sq0.get_intervals_base(19, U19_BASE)
    ivs21 = sq0.get_intervals_base(20, list(range(1, 21)))
    base20 = list(range(1, 20))
    base21 = list(range(1, 21))

    out: List[str] = []
    out.append("/-! ### §7  Flagship Concrete-`Q` & `BadAllS₀` Pure-Kernel Closures -/")
    out.append("")
    out.append("/-- Helper advancing `DBPrefixValid` across one verified `checkRUPRange` chunk. -/")
    out.append("theorem checkRUPRange_step {K d : ℕ} {m₀ : Fin K → Fin d} {db : Trie8 RUPClause}")
    out.append("    {cur next : ℕ} (steps : List (List ℕ))")
    out.append("    (hprev : DBPrefixValid m₀ db cur)")
    out.append("    (hchk : checkRUPRange db cur steps = true)")
    out.append("    (hlen : cur + steps.length = next) :")
    out.append("    DBPrefixValid m₀ db next :=")
    out.append("  hlen ▸ checkRUPRange_sound steps cur hprev hchk")
    out.append("")

    # 7.1 k = 21, d = 3, Q = 328 = 8 * 41 (7.05x drop from 2311) — TightMaskTree
    print("Building k=21 d=3 Q=328 ConcreteMaskTree...", flush=True)
    r21_3 = make_concrete_rules(20, base21, 3, 328, ivs21, alls0=False)
    tr21_3, n21_3 = build_mask_tree_from_rules(20, base21, 3, r21_3, [7] * 20, node_limit=10000)
    assert tr21_3 is not None and verify_mask_tree_exact(tr21_3, 20, base21, 3, 328, [7] * 20)
    print(f"  k=21 d=3 Q=328: {n21_3} nodes verified!", flush=True)
    out.append(f"/-- Concrete-`Q` binary mask tree for `k = 21, d = 3, Q = 328 = 8 · 41` ({n21_3} nodes, `7.05×` below `2311`). -/")
    out.append(f"def maskTree_20_3_328 : ConcreteMaskTree 20 := {tr21_3.to_concrete_lean()}")
    out.append("")
    out.append("/-- Pure-kernel `k = 21, d = 3` closure at concrete `Q = 328 = 8 · 41` (`7.05×` drop from `2311`). -/")
    out.append("theorem diagLift_20_3_328 {m : Fin 20 → ℤ} (hm : WitnessFreeLift 20 328 3 m) :")
    out.append("    DiagLift 20 3 m :=")
    out.append("  diagLift_of_checkConcreteMaskTree (by decide : 3 ∣ 21) (by decide)")
    out.append("    (by decide +kernel : checkConcreteMaskTree 20 3 328 maskTree_20_3_328 = true) hm")
    out.append("")
    out.append("/-- Parametric `k = 21` closure at concrete `Q = 328` given a `d = 7` closure at `Q = 328`. -/")
    out.append("theorem hypTightH_20_328_of_d7")
    out.append("    (hd7 : ∀ m : Fin 20 → ℤ, WitnessFreeLift 20 328 7 m → DiagLift 20 7 m) :")
    out.append("    HypTightH 20 328 :=")
    out.append("  hypTightH_20_of_d3_d7 (fun _ hm => diagLift_20_3_328 hm) hd7")
    out.append("")

    # 7.2 Theorem 1B (BadAllS0): k = 21, d = 3, Q = 2200 (< 2311) — norm TightMaskTree family (491 nodes!)
    print("Building k=21 d=3 Q=2200 BadAllS0 norm TightMaskTree...", flush=True)
    r21_3_s0 = make_concrete_rules(20, base21, 3, 2200, ivs21, alls0=True)
    trees_s0: List[MaskNode] = []
    tot_s0 = 0
    for idx in range(19):
        r = idx + 1
        init = [1 if i < r else (2 if i == r else 7) for i in range(20)]
        tr, nd = build_mask_tree_from_rules(20, base21, 3, r21_3_s0, init, node_limit=5000)
        assert tr is not None and verify_mask_tree_exact(tr, 20, base21, 3, 2200, init, alls0=True)
        trees_s0.append(tr)
        tot_s0 += nd
    print(f"  k=21 d=3 Q=2200 BadAllS0: {tot_s0} norm nodes verified!", flush=True)
    out.append(f"/-- Theorem 1B `×6`-normalized `TightMaskTree` family for `k = 21, d = 3, Q = 2200` under `BadAllS₀` ({tot_s0} nodes, strictly below asymptotic `Q₀ = 2311`). -/")
    out.append("def normMaskTrees_20_3_2200_badAllS0 : Fin 19 → TightMaskTree 20")
    for idx, tr in enumerate(trees_s0):
        out.append(f"  | ⟨{idx}, _⟩ => {tr.to_tight_lean(4)}")
    out.append("  | ⟨_ + 19, h⟩ => absurd h (by omega)")
    out.append("")
    out.append("/-- Pure-kernel instantiation of Theorem 1B (`diagLift_of_badAllS0_norm`) at `k = 21, d = 3, Q = 2200`. -/")
    out.append("theorem diagLift_20_3_2200_badAllS0 {m : Fin 20 → ℤ} (hm : WitnessFreeLift 20 2200 3 m) :")
    out.append("    DiagLift 20 3 m :=")
    out.append("  diagLift_of_badAllS0_norm (by decide) (by decide : Nat.Prime 3) (by decide : 3 ∣ 21) (by decide)")
    out.append("    (by decide +kernel : checkNormMaskTreesBadAllS0 20 3 2200 normMaskTrees_20_3_2200_badAllS0 = true) hm")
    out.append("")

    # 7.3 k = 21, d = 7 concrete & BadAllS0 verification boxes (Q = 250 kills 1-sparse e_6, Q = 2200 BadAllS0!)
    # Find an explicit concrete box at Q = 250 killing 1-sparse e_6 (m_6 = 1, m_i = 0 for i != 6)
    e6_box_250 = None
    for a, b, _, A in ivs21:
        an, ad, bn, bd = a.numerator, a.denominator, b.numerator, b.denominator
        for s in range(1, 7):
            k = concrete_cand_k(250, 7, an, ad, s)
            if check_concrete_box_exact(20, base21, 250, 7, an, ad, bn, bd, s, k):
                # Check if m = e_6 avoids {0, 20} at every coordinate!
                if all(((A[i] + (s * 3 if i == 6 else 0)) % 21) not in (0, 20) for i in range(20)):
                    e6_box_250 = (an, ad, bn, bd, s, k)
                    break
        if e6_box_250 is not None:
            break
    assert e6_box_250 is not None
    # Also find an explicit BadAllS0 box at Q = 2200 killing e_6 (note Q=2200 < 2311!)
    e6_s0_2200 = None
    for a, b, _, A in ivs21:
        an, ad, bn, bd = a.numerator, a.denominator, b.numerator, b.denominator
        if check_alls0_box_exact(20, base21, 2200, 7, an, ad, bn, bd):
            for s in range(1, 7):
                if all(((A[i] + (s * 3 if i == 6 else 0)) % 21) not in (0, 20) for i in range(20)):
                    e6_s0_2200 = (an, ad, bn, bd, s)
                    break
        if e6_s0_2200 is not None:
            break
    assert e6_s0_2200 is not None
    out.append(f"/-- Concrete-`Q` box killing the asymptotic `Q₀ = 2310` obstruction `e₆` for `k = 21, d = 7` already at `Q = 250`. -/")
    out.append(f"def e6KillBox_20_7_250 : ConcreteBox := ⟨{e6_box_250[0]}, {e6_box_250[1]}, {e6_box_250[2]}, {e6_box_250[3]}, {e6_box_250[4]}, {e6_box_250[5]}⟩")
    out.append("")
    out.append("/-- Pure-kernel proof that the 1-sparse obstruction `e₆` is NOT witness-free for `k = 21, d = 7` at `Q = 250`. -/")
    out.append("theorem not_witnessFreeLift_20_7_250_e6 :")
    out.append("    ¬ WitnessFreeLift 20 250 7 (fun i => if i.1 = 6 then 1 else 0) := by")
    out.append("  intro hm")
    out.append("  have hbox : checkConcreteBoxQ 20 250 7 e6KillBox_20_7_250 = true := by decide +kernel")
    out.append("  obtain ⟨i, hi⟩ := concreteBoxQ_hit (by decide : 7 ∣ 21) hm hbox")
    out.append("  clear hm hbox")
    out.append("  fin_cases i <;> revert hi <;> decide +kernel")
    out.append("")
    out.append(f"/-- `BadAllS₀` (`S_2200^*`) box killing `e₆` for `k = 21, d = 7` at `Q = 2200 < 2311`. -/")
    out.append(f"def e6KillBox_20_7_2200_badAllS0 : BoxNat := ({e6_s0_2200[0]}, {e6_s0_2200[1]}, {e6_s0_2200[2]}, {e6_s0_2200[3]}, {e6_s0_2200[4]})")
    out.append("")
    out.append("/-- Pure-kernel verification that `e6KillBox_20_7_2200_badAllS0` lies in `S_2200^*` and refutes `e₆` under `BadAllS₀`. -/")
    out.append("theorem not_badAllS0_20_7_2200_e6 :")
    out.append("    ¬ BadAllS0 20 2200 7 (fun i => if i.1 = 6 then 1 else 0) := by")
    out.append("  intro hm")
    out.append("  have hbox : checkAllS0BoxQ 20 2200 7 e6KillBox_20_7_2200_badAllS0 = true := by decide +kernel")
    out.append("  obtain ⟨i, hi⟩ := badAllS0BoxQBase_hit hm hbox")
    out.append("  dsimp only [e6KillBox_20_7_2200_badAllS0] at hi")
    out.append("  clear hm hbox")
    out.append("  fin_cases i <;> revert hi <;> decide +kernel")
    out.append("")

    # 7.4 Theorem 1B (BadAllS0) with non-coprime gcd(Q, d) = 5: k = 20, d = 5, Q = 1850 (< 1901!)
    print("Building k=20 d=5 Q=1850 BadAllS0 static RUP (non-coprime 5 | 1850!)...", flush=True)
    sc_norm = build_struct_norm_dimacs(19, 5)
    bt_1850, bc_1850 = build_concrete_box_list(19, base20, 5, 1850, ivs20, alls0=True)
    ub_1850, db_1850, hints_1850 = run_cdcl_rup_trimmed(
        rup_bin, 95, sc_norm, bt_1850, bc_1850, seeds=(1, 2, 3)
    )
    print(f"  k=20 d=5 Q=1850 BadAllS0: used={len(ub_1850)} steps={len(hints_1850)}", flush=True)
    r_lines, nOrig, nTot, empId, cmeta = emit_rup_branch_lean(
        "K19_d5_1850_s0", db_1850, ub_1850, hints_1850, len(sc_norm), box_type="BoxNat", chunk_size=2500
    )
    out.extend(r_lines)
    out.append("private theorem orig_K19_d5_1850_s0_valid :")
    out.append("    checkBadAllS0StaticOrig 19 (stdBase 19) 5 1850 db_K19_d5_1850_s0 boxes_K19_d5_1850_s0 = true := by")
    out.append("  decide +kernel")
    out.append("")
    out.append("/-- Pure-kernel Theorem 1B (`BadAllS₀`) closure for `k = 20, d = 5` at **non-coprime** `Q = 1850`")
    out.append("(`5 ∣ 1850`, strictly below asymptotic `Q₀ = 1901`, zero Case-2 split). -/")
    out.append("theorem diagLift_19_5_1850_badAllS0 {m : Fin 19 → ℤ} (hm : WitnessFreeLift 19 1850 5 m) :")
    out.append("    DiagLift 19 5 m :=")
    out.append(f"  diagLift_of_badAllS0_staticRUP (nOrig := {nOrig}) (nTotal := {nTot}) (emptyId := {empId})")
    out.append("    (by decide) (by decide : Nat.Prime 5) (by decide : 5 ∣ 20)")
    out.append("    orig_K19_d5_1850_s0_valid (by decide +kernel)")
    out.append("    (fun m₀ h => by")
    for idx_c, (hnm, _c0, c1) in enumerate(cmeta):
        out.append(f"      have h := checkRUPRange_step (next := {c1}) {hnm} h steps_K19_d5_1850_s0_c{idx_c}_valid (by decide +kernel)")
    out.append("      exact h)")
    out.append("    (by decide) (by decide +kernel) hm")
    out.append("")

    # 7.5 k = 20 u19Base at Q = 307 (6.78x drop from 2081): d = 4 TightMaskTree + d = 5 2-Branch RUP!
    print("Building k=20 u19Base d=4 Q=307 TightMaskTree...", flush=True)
    r_u19_4 = make_concrete_rules(19, U19_BASE, 4, 307, ivs20_u19, alls0=False)
    tr_u19_4, n_u19_4 = build_mask_tree_from_rules(19, U19_BASE, 4, r_u19_4, [15] * 19, node_limit=10000)
    assert tr_u19_4 is not None and verify_mask_tree_exact(tr_u19_4, 19, U19_BASE, 4, 307, [15] * 19)
    print(f"  u19Base d=4 Q=307: {n_u19_4} nodes verified!", flush=True)
    out.append(f"/-- Concrete-`Q` `TightMaskTree` for `k = 20, u19Base, d = 4, Q = 307` ({n_u19_4} nodes, `6.78×` below `2081`). -/")
    out.append(f"def maskTree_u19_4_307 : TightMaskTree 19 :=\n  {tr_u19_4.to_tight_lean(2)}")
    out.append("")
    out.append("/-- Pure-kernel `u19Base, d = 4` closure at concrete `Q = 307` via `checkTightMaskTreeConcreteQBase`. -/")
    out.append("theorem diagLift_u19_4_307 {m : Fin 19 → ℤ} (hm : WitnessFreeLiftBase 19 307 4 u19Base m) :")
    out.append("    DiagLiftBase 19 4 u19Base m :=")
    out.append("  diagLiftBase_of_checkTightMaskTreeConcreteQBase (by decide : 4 ∣ 20) (by decide)")
    out.append("    (by decide +kernel : checkTightMaskTreeConcreteQBase 19 u19Base 4 307 maskTree_u19_4_307 = true) hm")
    out.append("")

    out.append("/-- Parametric `u19Base` closure at `Q = 307` (`6.78×` below `2081`) given a `d = 5` closure. -/")
    out.append("theorem hypTightH_u19_307_of_d5")
    out.append("    (hd5 : ∀ m : Fin 19 → ℤ, WitnessFreeLiftBase 19 307 5 u19Base m → DiagLiftBase 19 5 u19Base m) :")
    out.append("    HypTightHBase 19 307 u19Base :=")
    out.append("  hypTightH_u19_of_d4_d5 (fun _ hm => diagLift_u19_4_307 hm) hd5")
    out.append("")

    # Full u19Base closure at Q = 743 (d = 4 TightMaskTree + d = 5 2-Branch RUP, 1,546 steps -> fast < 5s build!)
    print("Building k=20 u19Base d=4 & d=5 Q=743 (full HypTightHBase + HasLR)...", flush=True)
    r_u19_4_743 = make_concrete_rules(19, U19_BASE, 4, 743, ivs20_u19, alls0=False)
    tr_u19_4_743, n_u19_4_743 = build_mask_tree_from_rules(19, U19_BASE, 4, r_u19_4_743, [15] * 19, node_limit=10000)
    assert tr_u19_4_743 is not None and verify_mask_tree_exact(tr_u19_4_743, 19, U19_BASE, 4, 743, [15] * 19)
    print(f"  u19Base d=4 Q=743: {n_u19_4_743} nodes verified!", flush=True)
    out.append(f"/-- Concrete-`Q` `TightMaskTree` for `k = 20, u19Base, d = 4, Q = 743` ({n_u19_4_743} nodes, `2.80×` below `2081`). -/")
    out.append(f"def maskTree_u19_4_743 : ConcreteMaskTree 19 := {tr_u19_4_743.to_concrete_lean()}")
    out.append("")
    out.append("/-- Pure-kernel `u19Base, d = 4` closure at concrete `Q = 743`. -/")
    out.append("theorem diagLift_u19_4_743 {m : Fin 19 → ℤ} (hm : WitnessFreeLiftBase 19 743 4 u19Base m) :")
    out.append("    DiagLiftBase 19 4 u19Base m :=")
    out.append("  diagLiftBase_of_checkConcreteMaskTreeBase (by decide : 4 ∣ 20) (by decide)")
    out.append("    (by decide +kernel : checkConcreteMaskTreeBase 19 u19Base 4 743 maskTree_u19_4_743 = true) hm")
    out.append("")

    scA = build_struct_zero0_dimacs(19, 5)
    qinv_743, scB = build_struct_branch_b_dimacs(19, U19_BASE, 5, 743)
    bt_u19_5, bc_u19_5 = build_concrete_box_list(19, U19_BASE, 5, 743, ivs20_u19, alls0=False)
    ubA, dbA, hintsA = run_cdcl_rup_trimmed(rup_bin, 95, scA, bt_u19_5, bc_u19_5, seeds=(1, 2, 3, 4, 5))
    ubB, dbB, hintsB = run_cdcl_rup_trimmed(rup_bin, 95, scB, bt_u19_5, bc_u19_5, seeds=(1, 2, 3, 4, 5))
    print(f"  u19Base d=5 Q=743: BranchA steps={len(hintsA)} | BranchB steps={len(hintsB)}", flush=True)
    lA, nOA, nTA, empA, cmA = emit_rup_branch_lean("u19_d5_743_A", dbA, ubA, hintsA, len(scA), chunk_size=2500)
    lB, nOB, nTB, empB, cmB = emit_rup_branch_lean("u19_d5_743_B", dbB, ubB, hintsB, len(scB), chunk_size=2500)
    out.extend(lA)
    out.append("private theorem orig_u19_d5_743_A_valid :")
    out.append("    checkConcreteStaticOrigZero0 19 u19Base 5 743 db_u19_d5_743_A boxes_u19_d5_743_A = true := by")
    out.append("  decide +kernel")
    out.extend(lB)
    out.append("private theorem orig_u19_d5_743_B_valid :")
    out.append(f"    checkConcreteStaticOrigBranchB 19 u19Base 5 743 {qinv_743} db_u19_d5_743_B boxes_u19_d5_743_B = true := by")
    out.append("  decide +kernel")
    out.append("")
    out.append("/-- Pure-kernel `u19Base, d = 5` closure at concrete `Q = 743` (`2.80×` drop from `2081`). -/")
    out.append("theorem diagLift_u19_5_743 {m : Fin 19 → ℤ} (hm : WitnessFreeLiftBase 19 743 5 u19Base m) :")
    out.append("    DiagLiftBase 19 5 u19Base m :=")
    out.append(f"  diagLiftBase_of_concreteStaticRUP_branches (qInv := {qinv_743})")
    out.append(f"    (nOrigA := {nOA}) (nTotalA := {nTA}) (emptyIdA := {empA})")
    out.append(f"    (nOrigB := {nOB}) (nTotalB := {nTB}) (emptyIdB := {empB})")
    out.append("    (by decide) (by decide : Nat.Prime 5) (by decide : 5 ∣ 20) (by decide) (by decide)")
    out.append("    (by decide : Nat.Coprime (u19Base ⟨0, by decide⟩) 5)")
    out.append("    orig_u19_d5_743_A_valid (by decide +kernel)")
    out.append("    (fun m₀ h => by")
    for idx_c, (hnm, _c0, c1) in enumerate(cmA):
        out.append(f"      have h := checkRUPRange_step (next := {c1}) {hnm} h steps_u19_d5_743_A_c{idx_c}_valid (by decide +kernel)")
    out.append("      exact h)")
    out.append("    (by decide) (by decide +kernel)")
    out.append("    orig_u19_d5_743_B_valid (by decide +kernel)")
    out.append("    (fun m₀ h => by")
    for idx_c, (hnm, _c0, c1) in enumerate(cmB):
        out.append(f"      have h := checkRUPRange_step (next := {c1}) {hnm} h steps_u19_d5_743_B_c{idx_c}_valid (by decide +kernel)")
    out.append("      exact h)")
    out.append("    (by decide) (by decide +kernel) hm")
    out.append("")
    out.append("/-- Full unconditional `k = 20` tight-variant `u19Base` closure at concrete `Q = 743` (`2.80×` drop from `2081`). -/")
    out.append("theorem hypTightH_u19_743 : HypTightHBase 19 743 u19Base :=")
    out.append("  hypTightH_u19_of_d4_d5 (fun _ hm => diagLift_u19_4_743 hm) (fun _ hm => diagLift_u19_5_743 hm)")
    out.append("")
    out.append("/-- Every primitive `u19Base`-tight lift modulo `Q = 743` satisfies `HasLR v`. -/")
    out.append("theorem hasLR_u19Lift_743 {v : Fin 19 → ℕ} (hgcd : speedGcd v = 1)")
    out.append("    (hlift : IsTightLiftBase 19 743 u19Base (fun i => (v i : ℤ))) : HasLR v :=")
    out.append("  hasLR_u19Lift_of_H hypTightH_u19_743 hgcd hlift")
    out.append("")

    return "\n".join(out)


def emit_k20_certs_file(
    rup_bin: str,
    d5_moduli: Sequence[int],
    out_path: Path,
) -> Dict[str, object]:
    """Emit `LonelyRunner/Sieve/ConcreteQCertsK20.lean` containing:
      1. ALL 124 `k = 20` `d = 4` concrete-Q `ConcreteMaskTree` closures covering EVERY prime `p in [23, 743]`
         (`65/65` consecutive top primes `[337, 743]` at `L = 1`, `p = 331` at `L = 2`,
         and ALL `58/58` floor primes `[23, 317]` with `v_2(L) <= 3`!), plus `TightMaskTree` for `Q = 254`.
      2. Full `d = 5` concrete-Q 2-branch static `Trie8` RUP closures (yielding full `HypTightH 19 Q` &
         `HasLR v`) for `d5_moduli`.
    """
    ivs20 = sq0.get_intervals_base(19, list(range(1, 20)))
    base20 = list(range(1, 20))
    t0 = time.time()
    print("Computing exact k=20 concrete-Q floor + top schedule for p in [23, 743]...", flush=True)
    sched = compute_k20_schedule(ivs20)
    print(f"  Schedule computed for {len(sched)} primes in {time.time() - t0:.2f}s", flush=True)

    # Unique moduli preserving sorted order of Q
    unique_qs = sorted({Q for (_p, _L, Q) in sched})
    assert 254 in unique_qs
    print(f"Building d=4 ConcreteMaskTree for all {len(unique_qs)} unique moduli...", flush=True)

    def build_d4_one(Q: int) -> Tuple[int, bool, MaskNode, int]:
        use_z0 = (Q % 2 == 0)
        rules = make_concrete_rules(19, base20, 4, Q, ivs20, alls0=False)
        init = [1 if (use_z0 and i == 0) else 15 for i in range(19)]
        tr, nd = build_mask_tree_from_rules(19, base20, 4, rules, init, node_limit=15000)
        assert tr is not None and verify_mask_tree_exact(tr, 19, base20, 4, Q, init, alls0=False)
        return (Q, use_z0, tr, nd)

    t1 = time.time()
    with ThreadPoolExecutor(max_workers=8) as ex:
        d4_results = list(ex.map(build_d4_one, unique_qs))
    tot_d4_nodes = sum(x[3] for x in d4_results)
    print(f"  Built & verified {len(d4_results)} d=4 trees ({tot_d4_nodes} total nodes) in {time.time() - t1:.2f}s", flush=True)

    lines: List[str] = []
    lines.append("module")
    lines.append("")
    lines.append("public import LonelyRunner.Sieve.CompositeTightConcreteQ")
    lines.append("")
    lines.append("@[expose] public section")
    lines.append("")
    lines.append("/-!")
    lines.append("# Concrete-`Q` Pure-Kernel `k = 20` Tight-Orbit Certificates (`ConcreteQCertsK20`)")
    lines.append("")
    lines.append("Materializes pure-kernel (`by decide +kernel`, zero `sorry`, zero `native_decide`,")
    lines.append("strictly `[propext, Classical.choice, Quot.sound]`) concrete-`Q` closures for `k = 20`:")
    lines.append(f"* **All {len(d4_results)} distinct moduli covering every prime `p ∈ [23, 743]` (`100%` with `v₂(L) ≤ 3`):**")
    lines.append("  * `Q = 254 = 2 · 127` (`7.48×` drop from asymptotic `Q₀ = 1901`),")
    lines.append("  * `65/65` consecutive top primes `p ∈ [337, 743]` at `L = 1` (including `64/64` consecutive block),")
    lines.append("  * `p = 331` at `L = 2` (`Q = 662`),")
    lines.append("  * `58/58` floor primes `p ∈ [23, 317]` at minimal `L·p` with `v₂(L) ≤ 3`, escaping the `L ≥ 16` dyadic wall.")
    lines.append(f"* **Full `HypTightH 19 Q` & `HasLR` closures (`d = 4` + `d = 5`):** `Q ∈ {list(d5_moduli)}`.")
    lines.append("-/")
    lines.append("")
    lines.append("namespace LonelyRunner.CompositeTight")
    lines.append("")

    # 1. Explicit TightMaskTree for Q = 254 using checkZero0MaskTreeConcreteQ (demonstrates TightMaskTree directly)
    tr_254 = next(tr for (Q, _z0, tr, _nd) in d4_results if Q == 254)
    lines.append(f"/-- Concrete-`Q` `×4`-normalized `TightMaskTree` for `k = 20, d = 4, Q = 254 = 2 · 127` ({tr_254.size()} nodes, `7.48×` below `1901`). -/")
    lines.append(f"def zero0MaskTree_19_4_254 : TightMaskTree 19 :=\n  {tr_254.to_tight_lean(2)}")
    lines.append("")
    lines.append("/-- Pure-kernel `k = 20, d = 4` closure at `Q = 254 = 2 · 127` via `checkZero0MaskTreeConcreteQ`. -/")
    lines.append("theorem diagLift_19_4_254 {m : Fin 19 → ℤ} (hm : WitnessFreeLift 19 254 4 m) :")
    lines.append("    DiagLift 19 4 m :=")
    lines.append("  diagLift_of_checkZero0MaskTreeConcreteQ_d4_even (by decide) (by decide : 4 ∣ 20)")
    out_254_even = "(by decide) (by decide : 2 ∣ 254)"
    lines.append(f"    {out_254_even}")
    lines.append("    (by decide +kernel : checkZero0MaskTreeConcreteQ 19 4 254 zero0MaskTree_19_4_254 = true) hm")
    lines.append("")

    # 2. Build shared IndexedBoxEntry Trie8 for all distinct (interval, s) pairs across all 124 d=4 trees
    def collect_keys(node: MaskNode, out_set: set) -> None:
        if isinstance(node, WitnessLeaf):
            out_set.add((node.a_num, node.a_den, node.b_num, node.b_den, node.s))
        elif isinstance(node, SplitMaskBranch):
            collect_keys(node.in_mask, out_set)
            collect_keys(node.out_mask, out_set)

    key_set: set = set()
    for (_Q, _z0, tr, _nd) in d4_results:
        collect_keys(tr, key_set)
    unique_keys = sorted(key_set)
    entry_idx = {k: idx for idx, k in enumerate(unique_keys)}

    def compute_hit_mask(an: int, ad: int, s: int) -> int:
        mask = 0
        for i in range(19):
            ci = 20 * (i + 1)
            Ai = (ci * an) // ad
            step = s * 5
            for r in range(4):
                rem = (Ai + step * r) % 20
                if rem == 0 or rem == 19:
                    mask |= 1 << (i * 4 + r)
        return mask

    entries_list = [
        (an, ad, bn, bd, s, compute_hit_mask(an, ad, s))
        for (an, ad, bn, bd, s) in unique_keys
    ]
    print(f"  Deduplicated {len(entries_list)} distinct (interval, s) IndexedBoxEntry items", flush=True)

    # Build Trie8 of IndexedBoxEntry
    def build_entry_trie(items):
        root = {"v": None, "c": [None] * 8}
        for idx, e in enumerate(items):
            cur = root
            k = idx
            while k != 0:
                r = k & 7
                if cur["c"][r] is None:
                    cur["c"][r] = {"v": None, "c": [None] * 8}
                cur = cur["c"][r]
                k >>= 3
            cur["v"] = e
        return root

    def fmt_entry(e) -> str:
        return f"⟨{e[0]},{e[1]},{e[2]},{e[3]},{e[4]},{e[5]}⟩"

    def fmt_entry_trie(node) -> str:
        if node is None:
            return ".empty"
        v_str = "none" if node["v"] is None else f"(some {fmt_entry(node['v'])})"
        kids = " ".join(".empty" if ch is None else f"({fmt_entry_trie(ch)})" for ch in node["c"])
        return f".node {v_str} {kids}"

    eroot = build_entry_trie(entries_list)
    child_names = []
    child_valids = []
    for i in range(8):
        ch = eroot["c"][i]
        if ch is None:
            child_names.append(".empty")
        else:
            nm = f"k20D4BoxTrie_t{i}"
            lines.append(f"private def {nm} : Trie8 IndexedBoxEntry := {fmt_entry_trie(ch)}")
            lines.append(
                f"private theorem {nm}_valid : checkIndexedBoxTrie 19 (stdBase 19) 4 {nm} = true := by decide +kernel"
            )
            child_names.append(nm)
            child_valids.append(f"{nm}_valid")
    v0_str = "none" if eroot["v"] is None else f"(some {fmt_entry(eroot['v'])})"
    lines.append(f"private def k20D4BoxTrie : Trie8 IndexedBoxEntry := .node {v0_str} " + " ".join(child_names))
    lines.append("private theorem k20D4BoxTrie_valid : checkIndexedBoxTrie 19 (stdBase 19) 4 k20D4BoxTrie = true := by")
    lines.append("  unfold k20D4BoxTrie checkIndexedBoxTrie")
    lines.append(f"  simp only [{', '.join(child_valids)}, Bool.and_true]")
    lines.append("  decide +kernel")
    lines.append("")

    # 2b. All 124 d=4 IndexedMaskTree certs chunked into batches of 16 for fast elaboration & kernel checking
    lines.append("/-- Checker for one `(Q, useZero0, tree)` entry in the `k = 20, d = 4` indexed concrete-`Q` table. -/")
    lines.append("def checkK20D4Entry (tbl : Trie8 IndexedBoxEntry) (e : ℕ × Bool × IndexedMaskTree) : Bool :=")
    lines.append("  let (Q, useZ0, t) := e")
    lines.append("  Nat.blt 0 Q &&")
    lines.append("  if useZ0 then (Q % 2 == 0) && checkZero0IndexedMaskTree 19 4 Q tbl t")
    lines.append("  else checkIndexedMaskTree 19 4 Q tbl t")
    lines.append("")
    lines.append("/-- Soundness of a single `checkK20D4Entry` entry: yields `DiagLift 19 4 m`. -/")
    lines.append("theorem diagLift_19_4_of_k20D4Entry {tbl : Trie8 IndexedBoxEntry}")
    lines.append("    (htbl : checkIndexedBoxTrie 19 (stdBase 19) 4 tbl = true)")
    lines.append("    {e : ℕ × Bool × IndexedMaskTree} (he : checkK20D4Entry tbl e = true)")
    lines.append("    {m : Fin 19 → ℤ} (hm : WitnessFreeLift 19 e.1 4 m) :")
    lines.append("    DiagLift 19 4 m := by")
    lines.append("  rcases e with ⟨Q, useZ0, t⟩")
    lines.append("  unfold checkK20D4Entry at he")
    lines.append("  cases useZ0")
    lines.append("  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at he")
    lines.append("    exact diagLift_of_checkIndexedMaskTree (by decide : 4 ∣ 20) he.1 htbl he.2 hm")
    lines.append("  · simp only [↓reduceIte, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at he")
    lines.append("    exact diagLift_of_checkZero0IndexedMaskTree_d4_even (by decide) (by decide : 4 ∣ 20)")
    lines.append("      he.1 (Nat.dvd_of_mod_eq_zero he.2.1) htbl he.2.2 hm")
    lines.append("")

    batch_size = 16
    batch_names: List[str] = []
    batch_valids: List[str] = []
    for b_idx, start in enumerate(range(0, len(d4_results), batch_size)):
        sub = d4_results[start : start + batch_size]
        bname = f"k20D4Certs_b{b_idx}"
        vname = f"k20D4Certs_b{b_idx}_valid"
        batch_names.append(bname)
        batch_valids.append(vname)
        entries_code = []
        for (Q, use_z0, tr, _nd) in sub:
            b_lit = "true" if use_z0 else "false"
            entries_code.append(f"  ({Q}, {b_lit}, {tr.to_indexed_lean(entry_idx)})")
        lines.append(f"private def {bname} : List (ℕ × Bool × IndexedMaskTree) := [")
        lines.append(",\n".join(entries_code))
        lines.append("]")
        lines.append(f"private theorem {vname} : {bname}.all (checkK20D4Entry k20D4BoxTrie) = true := by decide +kernel")
        lines.append("")

    lines.append("/-- Complete table of all `k = 20, d = 4` concrete-`Q` `IndexedMaskTree` certificates")
    lines.append(f"covering all {len(d4_results)} distinct moduli (`124/124` primes `p ∈ [23, 743]`, `100%` with `v₂(L) ≤ 3`). -/")
    lines.append("private def k20ConcreteD4Certs : List (ℕ × Bool × IndexedMaskTree) :=")
    lines.append(f"  [{', '.join(batch_names)}].flatten")
    lines.append("")
    lines.append("/-- All `k = 20` concrete-`Q` moduli certified for `d = 4` in `k20ConcreteD4Certs`. -/")
    lines.append(f"def k20ConcreteD4Moduli : List ℕ := [{', '.join(str(q) for q in unique_qs)}]")
    lines.append("")
    lines.append("/-- Every entry in `k20ConcreteD4Certs` passes pure-kernel `checkK20D4Entry`. -/")
    lines.append("private theorem k20ConcreteD4Certs_valid : k20ConcreteD4Certs.all (checkK20D4Entry k20D4BoxTrie) = true := by")
    lines.append("  unfold k20ConcreteD4Certs")
    lines.append("  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]")
    lines.append("  refine ⟨" + ", ".join(batch_valids) + "⟩")
    lines.append("")
    lines.append("private theorem k20ConcreteD4Moduli_eq : k20ConcreteD4Certs.map Prod.fst = k20ConcreteD4Moduli := rfl")
    lines.append("")
    lines.append("/-- **Unified `k = 20, d = 4` Concrete-`Q` Theorem:** for EVERY modulus `Q ∈ k20ConcreteD4Moduli`")
    lines.append("(all `65/65` top primes `p ∈ [337, 743]` at `L = 1`, `p = 331` at `L = 2`, and all `58/58` floor")
    lines.append("primes `p ∈ [23, 317]` at minimal `L·p` with `v₂(L) ≤ 3`), every witness-free `d = 4` lift is diagonal. -/")
    lines.append("theorem diagLift_19_4_of_mem_concreteModuli {Q : ℕ} (hQ : Q ∈ k20ConcreteD4Moduli)")
    lines.append("    {m : Fin 19 → ℤ} (hm : WitnessFreeLift 19 Q 4 m) : DiagLift 19 4 m := by")
    lines.append("  rw [← k20ConcreteD4Moduli_eq, List.mem_map] at hQ")
    lines.append("  obtain ⟨e, he_mem, rfl⟩ := hQ")
    lines.append("  have hok : checkK20D4Entry k20D4BoxTrie e = true := List.all_eq_true.mp k20ConcreteD4Certs_valid e he_mem")
    lines.append("  exact diagLift_19_4_of_k20D4Entry k20D4BoxTrie_valid hok hm")
    lines.append("")

    # 3. Full d = 5 concrete-Q static Trie8 RUP closures for d5_moduli (giving FULL HypTightH 19 Q & HasLR!)
    d5_stats = []
    for Q in d5_moduli:
        assert Q % 5 != 0, f"Expected 5 ∤ Q for 2-branch d=5 emitter, got Q={Q}"
        print(f"Building k=20 std d=5 Q={Q} 2-Branch RUP...", flush=True)
        scA = build_struct_zero0_dimacs(19, 5)
        qinv, scB = build_struct_branch_b_dimacs(19, base20, 5, Q)
        bt, bc = build_concrete_box_list(19, base20, 5, Q, ivs20, alls0=False)
        ubA, dbA, hintsA = run_cdcl_rup_trimmed(rup_bin, 95, scA, bt, bc, seeds=(1, 2, 3))
        ubB, dbB, hintsB = run_cdcl_rup_trimmed(rup_bin, 95, scB, bt, bc, seeds=(1, 2, 3))
        print(f"  Q={Q}: BranchA steps={len(hintsA)} (used={len(ubA)}) | BranchB steps={len(hintsB)} (used={len(ubB)})", flush=True)
        d5_stats.append((Q, len(ubA), len(hintsA), len(ubB), len(hintsB)))
        pfxA = f"K19_d5_{Q}_A"
        pfxB = f"K19_d5_{Q}_B"
        lA, nOA, nTA, empA, cmA = emit_rup_branch_lean(pfxA, dbA, ubA, hintsA, len(scA), chunk_size=2500)
        lB, nOB, nTB, empB, cmB = emit_rup_branch_lean(pfxB, dbB, ubB, hintsB, len(scB), chunk_size=2500)
        lines.extend(lA)
        lines.append(f"private theorem orig_{pfxA}_valid :")
        lines.append(f"    checkConcreteStaticOrigZero0 19 (stdBase 19) 5 {Q} db_{pfxA} boxes_{pfxA} = true := by")
        lines.append("  decide +kernel")
        lines.extend(lB)
        lines.append(f"private theorem orig_{pfxB}_valid :")
        lines.append(f"    checkConcreteStaticOrigBranchB 19 (stdBase 19) 5 {Q} {qinv} db_{pfxB} boxes_{pfxB} = true := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append(f"/-- Pure-kernel `k = 20, d = 5` closure at concrete `Q = {Q}` (2-branch exact `(1 + Q a)` RUP). -/")
        lines.append(f"theorem diagLift_19_5_{Q} {{m : Fin 19 → ℤ}} (hm : WitnessFreeLift 19 {Q} 5 m) :")
        lines.append("    DiagLift 19 5 m :=")
        lines.append(f"  diagLift_of_concreteStaticRUP_branches (qInv := {qinv})")
        lines.append(f"    (nOrigA := {nOA}) (nTotalA := {nTA}) (emptyIdA := {empA})")
        lines.append(f"    (nOrigB := {nOB}) (nTotalB := {nTB}) (emptyIdB := {empB})")
        lines.append(f"    (by decide) (by decide : Nat.Prime 5) (by decide : 5 ∣ 20) (by decide) (by decide)")
        lines.append(f"    orig_{pfxA}_valid (by decide +kernel)")
        lines.append("    (fun m₀ h => by")
        for idx_c, (hnm, _c0, c1) in enumerate(cmA):
            lines.append(f"      have h := checkRUPRange_step (next := {c1}) {hnm} h steps_{pfxA}_c{idx_c}_valid (by decide +kernel)")
        lines.append("      exact h)")
        lines.append("    (by decide) (by decide +kernel)")
        lines.append(f"    orig_{pfxB}_valid (by decide +kernel)")
        lines.append("    (fun m₀ h => by")
        for idx_c, (hnm, _c0, c1) in enumerate(cmB):
            lines.append(f"      have h := checkRUPRange_step (next := {c1}) {hnm} h steps_{pfxB}_c{idx_c}_valid (by decide +kernel)")
        lines.append("      exact h)")
        lines.append("    (by decide) (by decide +kernel) hm")
        lines.append("")
        lines.append(f"/-- Full unconditional `k = 20` tight-orbit theorem `HypTightH 19 {Q}` (concrete `Q = {Q}`, pure kernel). -/")
        lines.append(f"theorem hypTightH_19_{Q} : HypTightH 19 {Q} :=")
        lines.append(f"  hypTightH_19_of_d4_d5")
        if Q == 254:
            lines.append("    (fun _ hm => diagLift_19_4_254 hm)")
        else:
            lines.append(f"    (fun _ hm => diagLift_19_4_of_mem_concreteModuli (by decide : {Q} ∈ k20ConcreteD4Moduli) hm)")
        lines.append(f"    (fun _ hm => diagLift_19_5_{Q} hm)")
        lines.append("")
        lines.append(f"/-- Every primitive tight lift of `k = 20` modulo `Q = {Q}` satisfies `HasLR v`. -/")
        lines.append(f"theorem hasLR_tightLift19_{Q} {{v : Fin 19 → ℕ}} (hgcd : speedGcd v = 1)")
        lines.append(f"    (hlift : IsTightLift 19 {Q} (fun i => (v i : ℤ))) : HasLR v :=")
        lines.append(f"  tight_lift_hasLR_of_H_nat hypTightH_19_{Q} hgcd hlift")
        lines.append("")

    lines.append("end LonelyRunner.CompositeTight")
    lines.append("")
    out_path.write_text("\n".join(lines))
    print(f"Wrote {out_path} ({out_path.stat().st_size:,} bytes)", flush=True)
    return {
        "schedule": sched,
        "unique_moduli": len(unique_qs),
        "total_d4_nodes": tot_d4_nodes,
        "d5_stats": d5_stats,
    }


def clause_lits_to_bitmask(lits: Sequence[int]) -> int:
    m = 0
    for l in lits:
        m |= 1 << l
    return m


def format_bit_trie8_expr(node: Optional[dict]) -> str:
    if node is None:
        return ".empty"
    v_str = "none" if node["v"] is None else f"(some {hex(node['v'])})"
    kids = " ".join(
        ".empty" if ch is None else f"({format_bit_trie8_expr(ch)})"
        for ch in node["c"]
    )
    return f".node {v_str} {kids}"


def emit_bit_trie8_defs(prefix: str, masks: Sequence[int]) -> Tuple[List[str], str]:
    root = build_trie8_dict(masks)  # type: ignore[arg-type]
    lines: List[str] = []
    n = len(masks)
    if n <= 4000:
        child_names = []
        for i in range(8):
            ch = root["c"][i]
            if ch is None:
                child_names.append(".empty")
            else:
                nm = f"{prefix}_t{i}"
                lines.append(f"private noncomputable def {nm} : Trie8 ℕ := {format_bit_trie8_expr(ch)}")
                child_names.append(nm)
        v_str = "none" if root["v"] is None else f"(some {hex(root['v'])})"
        lines.append(
            f"private noncomputable def {prefix} : Trie8 ℕ := .node {v_str} " + " ".join(child_names)
        )
    else:
        lvl1_names = []
        for i in range(8):
            ch1 = root["c"][i]
            if ch1 is None:
                lvl1_names.append(".empty")
                continue
            lvl2_names = []
            for j in range(8):
                ch2 = ch1["c"][j]
                if ch2 is None:
                    lvl2_names.append(".empty")
                else:
                    nm = f"{prefix}_t{i}_{j}"
                    lines.append(f"private noncomputable def {nm} : Trie8 ℕ := {format_bit_trie8_expr(ch2)}")
                    lvl2_names.append(nm)
            v1 = "none" if ch1["v"] is None else f"(some {hex(ch1['v'])})"
            nm1 = f"{prefix}_t{i}"
            lines.append(f"private noncomputable def {nm1} : Trie8 ℕ := .node {v1} " + " ".join(lvl2_names))
            lvl1_names.append(nm1)
        v0 = "none" if root["v"] is None else f"(some {hex(root['v'])})"
        lines.append(
            f"private noncomputable def {prefix} : Trie8 ℕ := .node {v0} " + " ".join(lvl1_names)
        )
    return lines, prefix


def emit_bit_rup_branch_lean(
    prefix: str,
    db_clauses: Sequence[List[int]],
    used_boxes: Sequence[Tuple[int, int, int, int, int, int]],
    step_hints: Sequence[List[int]],
    n_struct: int,
    box_entry_idx: Dict[Tuple[int, int, int, int, int], int],
    chunk_size: int = 2500,
) -> Tuple[List[str], int, int, int, List[Tuple[str, int, int]]]:
    lines: List[str] = []
    db_masks = [clause_lits_to_bitmask(cl) for cl in db_clauses]
    db_lines, db_name = emit_bit_trie8_defs(f"db_{prefix}", db_masks)
    lines.extend(db_lines)
    box_refs = [
        f"({box_entry_idx[(a, ad, b, bd, s)]},{k})"
        for (a, ad, b, bd, s, k) in used_boxes
    ]
    lines.append(f"private noncomputable def boxes_{prefix} : List (ℕ × ℕ) := [" + ",".join(box_refs) + "]")

    n_orig = n_struct + len(used_boxes)
    n_total = len(db_masks)
    empty_id = n_total - 1
    assert db_masks[empty_id] == 0, f"Last bit-clause not empty for {prefix}!"

    chunks_meta: List[Tuple[str, int, int]] = []
    cur = n_orig
    c_idx = 0
    for pos in range(0, len(step_hints), chunk_size):
        sub = step_hints[pos : pos + chunk_size]
        h_name = f"hints_{prefix}_c{c_idx}"
        if len(sub) <= 80:
            inner = ",".join("[" + ",".join(map(str, h)) + "]" for h in sub)
            lines.append(f"private noncomputable def {h_name} : List (List ℕ) := [{inner}]")
        else:
            sub_names = []
            for s_idx, sp in enumerate(range(0, len(sub), 80)):
                ssub = sub[sp : sp + 80]
                snm = f"{h_name}_s{s_idx}"
                inner = ",".join("[" + ",".join(map(str, h)) + "]" for h in ssub)
                lines.append(f"private noncomputable def {snm} : List (List ℕ) := [{inner}]")
                sub_names.append(snm)
            lines.append(f"private noncomputable def {h_name} : List (List ℕ) := [{', '.join(sub_names)}].flatten")
        thm_name = f"steps_{prefix}_c{c_idx}_valid"
        lines.append(
            f"private theorem {thm_name} : checkBitRUPRange {db_name} {cur} {h_name} = true := by decide +kernel"
        )
        chunks_meta.append((h_name, cur, cur + len(sub)))
        cur += len(sub)
        c_idx += 1
    assert cur == n_total
    return lines, n_orig, n_total, empty_id, chunks_meta


def emit_k20_d5_file(
    rup_bin: str,
    d5_moduli: Sequence[int],
    out_path: Path,
    seeds: Sequence[int] = tuple(range(1, 13)),
    include_k21_2011_e6: bool = True,
) -> Dict[str, object]:
    """Update §3 of `LonelyRunner/Sieve/ConcreteQCertsK20D5.lean` with bit-packed `BitRUP`
    + shared `IndexedD5Box` pure-kernel `d = 5` & full `HasLR` closures for every modulus
    in `d5_moduli`, plus the exact global-minimum `k = 21, d = 7` `BadAllS_0` `e_6` refutation
    at `Q = 2011 < 2200`."""
    ivs20 = sq0.get_intervals_base(19, list(range(1, 20)))
    base20 = list(range(1, 20))
    sched = compute_k20_schedule(ivs20)
    k20_d4_moduli = sorted({Q for (_p, _L, Q) in sched})
    k20_d4_set = set(k20_d4_moduli)

    moduli = list(dict.fromkeys(d5_moduli))
    for Q in moduli:
        assert Q % 5 != 0, f"Expected 5 ∤ Q for 2-branch d=5 emitter, got Q={Q}"
        assert Q != 696, "Q=696 is already materialized in ConcreteQCertsK20.lean"

    extra_d4 = [Q for Q in moduli if Q not in k20_d4_set]
    scA = build_struct_zero0_dimacs(19, 5)

    def build_one(Q: int):
        t_q = time.time()
        d4_tr = None
        d4_z0 = (Q % 2 == 0)
        d4_nodes = 0
        if Q not in k20_d4_set:
            r4 = make_concrete_rules(19, base20, 4, Q, ivs20, alls0=False)
            init4 = [1 if (d4_z0 and i == 0) else 15 for i in range(19)]
            d4_tr, d4_nodes = build_mask_tree_from_rules(19, base20, 4, r4, init4, node_limit=15000)
            assert d4_tr is not None and verify_mask_tree_exact(d4_tr, 19, base20, 4, Q, init4, alls0=False)
        qinv, scB = build_struct_branch_b_dimacs(19, base20, 5, Q)
        bt, bc = build_concrete_box_list(19, base20, 5, Q, ivs20, alls0=False)
        ubA, dbA, hintsA = run_cdcl_rup_trimmed(rup_bin, 95, scA, bt, bc, seeds=seeds, timeout_s=30.0)
        ubB, dbB, hintsB = run_cdcl_rup_trimmed(rup_bin, 95, scB, bt, bc, seeds=seeds, timeout_s=30.0)
        return (Q, qinv, d4_tr, d4_z0, d4_nodes, len(scA), len(scB), ubA, dbA, hintsA, ubB, dbB, hintsB, time.time() - t_q)

    t0 = time.time()
    print(f"Building {len(moduli)} k=20 d=5 BitRUP certs (seeds={list(seeds)})...", flush=True)
    with ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(build_one, moduli))
    tot_steps = sum(len(r[9]) + len(r[12]) for r in results)
    print(f"Built {len(results)} d=5 certs ({tot_steps:,} total RUP steps) in {time.time() - t0:.2f}s", flush=True)

    # Deduplicate all (aNum, aDen, bNum, bDen, s) boxes across all moduli into one shared Trie8 IndexedD5Box
    box_key_set = set()
    for r in results:
        for (a, ad, b, bd, s, _k) in r[7]:
            box_key_set.add((a, ad, b, bd, s))
        for (a, ad, b, bd, s, _k) in r[10]:
            box_key_set.add((a, ad, b, bd, s))
    unique_box_keys = sorted(box_key_set)
    box_entry_idx = {k: idx for idx, k in enumerate(unique_box_keys)}

    def compute_d5_clause_mask(an: int, ad: int, s: int) -> int:
        mask = 0
        for i in range(19):
            ci = 20 * (i + 1)
            Ai = (ci * an) // ad
            step = s * 4
            for r in range(5):
                rem = (Ai + step * r) % 20
                if rem == 0 or rem == 19:
                    mask |= 1 << (2 * (i * 5 + r))
        return mask

    box_entries = [
        (an, ad, bn, bd, s, compute_d5_clause_mask(an, ad, s))
        for (an, ad, bn, bd, s) in unique_box_keys
    ]
    print(f"  Deduplicated {len(box_entries)} distinct d=5 IndexedD5Box entries", flush=True)

    def build_d5_entry_trie(items):
        root = {"v": None, "c": [None] * 8}
        for idx, e in enumerate(items):
            cur = root
            k = idx
            while k != 0:
                rem = k & 7
                if cur["c"][rem] is None:
                    cur["c"][rem] = {"v": None, "c": [None] * 8}
                cur = cur["c"][rem]
                k >>= 3
            cur["v"] = e
        return root

    def fmt_d5_entry(e) -> str:
        return f"⟨{e[0]},{e[1]},{e[2]},{e[3]},{e[4]},{hex(e[5])}⟩"

    def fmt_d5_trie(node) -> str:
        if node is None:
            return ".empty"
        v_str = "none" if node["v"] is None else f"(some {fmt_d5_entry(node['v'])})"
        kids = " ".join(".empty" if ch is None else f"({fmt_d5_trie(ch)})" for ch in node["c"])
        return f".node {v_str} {kids}"

    lines: List[str] = []
    lines.append("/-! ### §3  Generated Concrete-`Q` `k = 20, d = 5` & Full `HasLR` Certificates -/")
    lines.append("")

    # Shared IndexedD5Box trie
    eroot = build_d5_entry_trie(box_entries)
    child_names = []
    child_valids = []
    for i in range(8):
        ch = eroot["c"][i]
        if ch is None:
            child_names.append(".empty")
        else:
            nm = f"k20D5BoxTrie_t{i}"
            lines.append(f"private noncomputable def {nm} : Trie8 IndexedD5Box := {fmt_d5_trie(ch)}")
            lines.append(
                f"private theorem {nm}_valid : checkIndexedD5BoxTrie 19 (stdBase 19) 5 {nm} = true := by decide +kernel"
            )
            child_names.append(nm)
            child_valids.append(f"{nm}_valid")
    v0_str = "none" if eroot["v"] is None else f"(some {fmt_d5_entry(eroot['v'])})"
    lines.append(f"private noncomputable def k20D5BoxTrie : Trie8 IndexedD5Box := .node {v0_str} " + " ".join(child_names))
    lines.append("private theorem k20D5BoxTrie_valid : checkIndexedD5BoxTrie 19 (stdBase 19) 5 k20D5BoxTrie = true := by")
    lines.append("  unfold k20D5BoxTrie checkIndexedD5BoxTrie")
    lines.append(f"  simp only [{', '.join(child_valids)}, Bool.and_true]")
    lines.append("  decide +kernel")
    lines.append("")

    # Precomputed literal structural bit-clause lists (verified ONCE instead of recomputing per modulus)
    scA_masks = [clause_lits_to_bitmask(dimacs_to_lean_lits(cl)) for cl in scA]
    lines.append(f"private noncomputable def structBitA_19_5_lit : List ℕ := [{','.join(hex(m) for m in scA_masks)}]")
    lines.append("private theorem structBitA_19_5_eq : (structClausesZero0 19 5).map bitClauseOfList = structBitA_19_5_lit := by decide +kernel")
    lines.append(f"private theorem structBitA_19_5_len : {len(scA)} = (structClausesZero0 19 5).length := by decide +kernel")
    used_qinvs = sorted({r[1] for r in results})
    for qi in used_qinvs:
        # Find any Q with this qInv to build matching scB
        q_rep = next(r[0] for r in results if r[1] == qi)
        _, scB_rep = build_struct_branch_b_dimacs(19, base20, 5, q_rep)
        scB_masks = [clause_lits_to_bitmask(dimacs_to_lean_lits(cl)) for cl in scB_rep]
        lines.append(f"private noncomputable def structBitB_19_5_q{qi}_lit : List ℕ := [{','.join(hex(m) for m in scB_masks)}]")
        lines.append(
            f"private theorem structBitB_19_5_q{qi}_eq : (structClausesBranchB 19 (stdBase 19) 5 {qi}).map bitClauseOfList = structBitB_19_5_q{qi}_lit := by decide +kernel"
        )
        lines.append(
            f"private theorem structBitB_19_5_q{qi}_len : {len(scB_rep)} = (structClausesBranchB 19 (stdBase 19) 5 {qi}).length := by decide +kernel"
        )
    lines.append("")

    d5_stats = []
    for (Q, qinv, d4_tr, d4_z0, d4_nodes, n_scA, n_scB, ubA, dbA, hintsA, ubB, dbB, hintsB, dt) in results:
        print(f"  Q={Q:4d}: d4_extra={d4_nodes:3d} | A={len(hintsA):5d} ({len(ubA):3d}b) B={len(hintsB):5d} ({len(ubB):3d}b) tot={len(hintsA)+len(hintsB):5d} ({dt:.2f}s)", flush=True)
        d5_stats.append({
            "Q": Q, "d4_extra_nodes": d4_nodes,
            "boxesA": len(ubA), "stepsA": len(hintsA),
            "boxesB": len(ubB), "stepsB": len(hintsB),
            "total_steps": len(hintsA) + len(hintsB),
        })
        if d4_tr is not None:
            tname = f"maskTree_19_4_{Q}"
            lines.append(f"/-- Concrete-`Q` `d = 4` `ConcreteMaskTree` for `k = 20, Q = {Q}` ({d4_nodes} nodes). -/")
            lines.append(f"private noncomputable def {tname} : ConcreteMaskTree 19 := {d4_tr.to_concrete_lean()}")
            lines.append("")
            lines.append(f"/-- Pure-kernel `k = 20, d = 4` closure at pure-dyadic concrete `Q = {Q}`. -/")
            lines.append(f"theorem diagLift_19_4_{Q} {{m : Fin 19 → ℤ}} (hm : WitnessFreeLift 19 {Q} 4 m) :")
            lines.append("    DiagLift 19 4 m :=")
            if d4_z0:
                lines.append("  diagLift_of_checkZero0ConcreteMaskTree_d4_even (by decide) (by decide : 4 ∣ 20)")
                lines.append(f"    (by decide) (by decide : 2 ∣ {Q})")
                lines.append(f"    (by decide +kernel : checkZero0ConcreteMaskTree 19 4 {Q} {tname} = true) hm")
            else:
                lines.append("  diagLift_of_checkConcreteMaskTree (by decide : 4 ∣ 20) (by decide)")
                lines.append(f"    (by decide +kernel : checkConcreteMaskTree 19 4 {Q} {tname} = true) hm")
            lines.append("")

        pfxA = f"K19_d5_{Q}_A"
        pfxB = f"K19_d5_{Q}_B"
        lA, nOA, nTA, empA, cmA = emit_bit_rup_branch_lean(pfxA, dbA, ubA, hintsA, n_scA, box_entry_idx, chunk_size=2500)
        lB, nOB, nTB, empB, cmB = emit_bit_rup_branch_lean(pfxB, dbB, ubB, hintsB, n_scB, box_entry_idx, chunk_size=2500)
        lines.extend(lA)
        lines.append(f"private theorem struct_{pfxA}_valid : checkBitStructMatch db_{pfxA} 0 structBitA_19_5_lit = true := by decide +kernel")
        lines.append(f"private theorem boxes_{pfxA}_valid : checkBitBoxesMatch 5 {Q} k20D5BoxTrie db_{pfxA} {n_scA} boxes_{pfxA} = true := by decide +kernel")
        lines.extend(lB)
        lines.append(f"private theorem struct_{pfxB}_valid : checkBitStructMatch db_{pfxB} 0 structBitB_19_5_q{qinv}_lit = true := by decide +kernel")
        lines.append(f"private theorem boxes_{pfxB}_valid : checkBitBoxesMatch 5 {Q} k20D5BoxTrie db_{pfxB} {n_scB} boxes_{pfxB} = true := by decide +kernel")
        lines.append("")
        lines.append(f"/-- Pure-kernel `k = 20, d = 5` closure at concrete `Q = {Q}` (2-branch `BitRUP`, `{len(hintsA)}+{len(hintsB)}` steps). -/")
        lines.append(f"theorem diagLift_19_5_{Q} {{m : Fin 19 → ℤ}} (hm : WitnessFreeLift 19 {Q} 5 m) :")
        lines.append("    DiagLift 19 5 m :=")
        lines.append(f"  diagLift_of_bitRUP_branches (qInv := {qinv})")
        lines.append(f"    (nStructA := {n_scA}) (nOrigA := {nOA}) (nTotalA := {nTA}) (emptyIdA := {empA})")
        lines.append(f"    (nStructB := {n_scB}) (nOrigB := {nOB}) (nTotalB := {nTB}) (emptyIdB := {empB})")
        lines.append("    (by decide) (by decide : Nat.Prime 5) (by decide : 5 ∣ 20) (by decide) (by decide)")
        lines.append("    k20D5BoxTrie_valid")
        lines.append(f"    (structBitA_19_5_eq.symm ▸ struct_{pfxA}_valid) structBitA_19_5_len boxes_{pfxA}_valid (by decide +kernel)")
        lines.append("    (fun m₀ h => by")
        for idx_c, (hnm, _c0, c1) in enumerate(cmA):
            lines.append(f"      have h := checkBitRUPRange_step (next := {c1}) {hnm} h steps_{pfxA}_c{idx_c}_valid (by decide +kernel)")
        lines.append("      exact h)")
        lines.append("    (by decide) (by decide +kernel)")
        lines.append(f"    (by decide) (structBitB_19_5_q{qinv}_eq.symm ▸ struct_{pfxB}_valid) structBitB_19_5_q{qinv}_len boxes_{pfxB}_valid (by decide +kernel)")
        lines.append("    (fun m₀ h => by")
        for idx_c, (hnm, _c0, c1) in enumerate(cmB):
            lines.append(f"      have h := checkBitRUPRange_step (next := {c1}) {hnm} h steps_{pfxB}_c{idx_c}_valid (by decide +kernel)")
        lines.append("      exact h)")
        lines.append("    (by decide) (by decide +kernel) hm")
        lines.append("")
        lines.append(f"/-- Full unconditional `k = 20` tight-orbit theorem `HypTightH 19 {Q}` (concrete `Q = {Q}`, pure kernel). -/")
        lines.append(f"theorem hypTightH_19_{Q} : HypTightH 19 {Q} :=")
        lines.append("  hypTightH_19_of_d4_d5")
        if Q == 254:
            lines.append("    (fun _ hm => diagLift_19_4_254 hm)")
        elif d4_tr is not None:
            lines.append(f"    (fun _ hm => diagLift_19_4_{Q} hm)")
        else:
            lines.append(f"    (fun _ hm => diagLift_19_4_of_mem_concreteModuli (by decide : {Q} ∈ k20ConcreteD4Moduli) hm)")
        lines.append(f"    (fun _ hm => diagLift_19_5_{Q} hm)")
        lines.append("")
        lines.append(f"/-- Every primitive tight lift of `k = 20` modulo `Q = {Q}` satisfies `HasLR v`. -/")
        lines.append(f"theorem hasLR_tightLift19_{Q} {{v : Fin 19 → ℕ}} (hgcd : speedGcd v = 1)")
        lines.append(f"    (hlift : IsTightLift 19 {Q} (fun i => (v i : ℤ))) : HasLR v :=")
        lines.append(f"  tight_lift_hasLR_of_H_nat hypTightH_19_{Q} hgcd hlift")
        lines.append("")

    all_full_qs = sorted(moduli + [696])
    lines.append("/-- All `k = 20` concrete-`Q` moduli with full pure-kernel `HypTightH 19 Q` & `HasLR` closures")
    lines.append("(combining `ConcreteQCertsK20` and `ConcreteQCertsK20D5`). -/")
    lines.append(f"def k20ConcreteFullModuli : List ℕ := [{', '.join(str(q) for q in all_full_qs)}]")
    lines.append("")
    lines.append("/-- **Unified `k = 20` Full Concrete-`Q` Closure:** for every `Q ∈ k20ConcreteFullModuli`,")
    lines.append("both `d = 4` and `d = 5` hold unconditionally, yielding `HypTightH 19 Q`. -/")
    lines.append("theorem hypTightH_19_of_mem_fullModuli {Q : ℕ} (hQ : Q ∈ k20ConcreteFullModuli) :")
    lines.append("    HypTightH 19 Q := by")
    lines.append("  simp only [k20ConcreteFullModuli, List.mem_cons, List.not_mem_nil, or_false] at hQ")
    pat = " | ".join(["rfl"] * len(all_full_qs))
    lines.append(f"  rcases hQ with {pat}")
    for Q in all_full_qs:
        lines.append(f"  · exact hypTightH_19_{Q}")
    lines.append("")
    lines.append("/-- **Unified `k = 20` Divisibility-Lifted `HasLR` Closure:** if any certified concrete modulus")
    lines.append("`Q₁ ∈ k20ConcreteFullModuli` divides `Q₂`, every primitive tight lift mod `Q₂` satisfies `HasLR`. -/")
    lines.append("theorem hasLR_tightLift19_of_dvd_mem_fullModuli {Q₁ Q₂ : ℕ}")
    lines.append("    (hQ₁ : Q₁ ∈ k20ConcreteFullModuli) (hdvd : Q₁ ∣ Q₂)")
    lines.append("    {v : Fin 19 → ℕ} (hgcd : speedGcd v = 1)")
    lines.append("    (hlift : IsTightLift 19 Q₂ (fun i => (v i : ℤ))) : HasLR v :=")
    lines.append("  hasLR_tightLift_of_dvd hdvd (hypTightH_19_of_mem_fullModuli hQ₁) hgcd hlift")
    lines.append("")

    if include_k21_2011_e6:
        ivs21 = sq0.get_intervals_base(20, list(range(1, 21)))
        base21 = list(range(1, 21))
        e6_2011 = None
        for a, b, _, A in ivs21:
            an, ad, bn, bd = a.numerator, a.denominator, b.numerator, b.denominator
            if check_alls0_box_exact(20, base21, 2011, 7, an, ad, bn, bd):
                for s in range(1, 7):
                    if all(((A[i] + (s * 3 if i == 6 else 0)) % 21) not in (0, 20) for i in range(20)):
                        e6_2011 = (an, ad, bn, bd, s)
                        break
            if e6_2011 is not None:
                break
        assert e6_2011 is not None
        lines.append("/-- `BadAllS₀` (`S_2011^*`) box killing `e₆` for `k = 21, d = 7` at exact global minimum `Q = 2011 < 2200 < 2311`. -/")
        lines.append(f"def e6KillBox_20_7_2011_badAllS0 : BoxNat := ({e6_2011[0]}, {e6_2011[1]}, {e6_2011[2]}, {e6_2011[3]}, {e6_2011[4]})")
        lines.append("")
        lines.append("/-- Pure-kernel proof that `Q = 2011` (prime, `3.55×` below old `7141` and `300` below `2311`)")
        lines.append("refutes the 1-sparse `e₆` obstruction under `BadAllS₀` (`k = 21, d = 7`). -/")
        lines.append("theorem not_badAllS0_20_7_2011_e6 :")
        lines.append("    ¬ BadAllS0 20 2011 7 (fun i => if i.1 = 6 then 1 else 0) := by")
        lines.append("  intro hm")
        lines.append("  have hbox : checkAllS0BoxQ 20 2011 7 e6KillBox_20_7_2011_badAllS0 = true := by decide +kernel")
        lines.append("  obtain ⟨i, hi⟩ := badAllS0BoxQBase_hit hm hbox")
        lines.append("  dsimp only [e6KillBox_20_7_2011_badAllS0] at hi")
        lines.append("  clear hm hbox")
        lines.append("  fin_cases i <;> revert hi <;> decide +kernel")
        lines.append("")

    lines.append("end LonelyRunner.CompositeTight")
    lines.append("")

    # Replace §3 cleanly in ConcreteQCertsK20D5.lean while preserving §1-§2 BitRUP engine
    txt = out_path.read_text()
    marker = "/-! ### §3  Generated Concrete-`Q` `k = 20, d = 5` & Full `HasLR` Certificates -/"
    assert marker in txt, f"Missing §3 marker in {out_path}"
    new_txt = txt[: txt.index(marker)].rstrip() + "\n\n" + "\n".join(lines)
    out_path.write_text(new_txt)
    print(f"Wrote {out_path} ({out_path.stat().st_size:,} bytes)", flush=True)
    return {
        "moduli": moduli,
        "extra_d4_moduli": extra_d4,
        "dedup_boxes": len(box_entries),
        "total_steps": tot_steps,
        "d5_stats": d5_stats,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Emit concrete-Q & BadAllS_0 pure-kernel Lean 4 certs.")
    parser.add_argument("--rup-bin", default=DEFAULT_RUP_BIN, help="Path to cdcl_rup binary")
    parser.add_argument("--emit-flagships", action="store_true", help="Append §7 flagship certs to CompositeTightConcreteQ.lean")
    parser.add_argument("--emit-k20-certs", action="store_true", help="Generate LonelyRunner/Sieve/ConcreteQCertsK20.lean")
    parser.add_argument("--emit-k20-d5", action="store_true", help="Generate LonelyRunner/Sieve/ConcreteQCertsK20D5.lean")
    parser.add_argument(
        "--d5-moduli", nargs="*", type=int,
        default=[696],
        help="Concrete Q moduli for full d=5 2-branch RUP closures in ConcreteQCertsK20.lean",
    )
    parser.add_argument(
        "--k20-d5-moduli", nargs="*", type=int,
        default=[568, 604, 622, 743],
        help="Concrete Q moduli for ConcreteQCertsK20D5.lean",
    )
    parser.add_argument("--dump-json", default=None, help="Optional JSON path to save schedule & stats")
    args = parser.parse_args()

    meta: Dict[str, object] = {}
    if args.emit_flagships:
        core_path = REPO_ROOT / "LonelyRunner" / "Sieve" / "CompositeTightConcreteQ.lean"
        txt = core_path.read_text()
        marker = "/-! ### §7  Flagship Concrete-`Q` & `BadAllS₀` Pure-Kernel Closures -/"
        if marker in txt:
            txt = txt[: txt.index(marker)].rstrip() + "\n\nend LonelyRunner.CompositeTight\n"
        end_tok = "end LonelyRunner.CompositeTight"
        idx = txt.rindex(end_tok)
        sec7 = emit_flagship_section(args.rup_bin)
        new_txt = txt[:idx].rstrip() + "\n\n" + sec7 + "\n" + end_tok + "\n"
        core_path.write_text(new_txt)
        print(f"Updated {core_path} with §7 flagship certs ({core_path.stat().st_size:,} bytes)", flush=True)

    if args.emit_k20_certs:
        k20_path = REPO_ROOT / "LonelyRunner" / "Sieve" / "ConcreteQCertsK20.lean"
        meta = emit_k20_certs_file(args.rup_bin, args.d5_moduli, k20_path)

    if args.emit_k20_d5:
        d5_path = REPO_ROOT / "LonelyRunner" / "Sieve" / "ConcreteQCertsK20D5.lean"
        meta = emit_k20_d5_file(args.rup_bin, args.k20_d5_moduli, d5_path)

    if args.dump_json and meta:
        Path(args.dump_json).write_text(json.dumps(meta, indent=2))
        print(f"Saved stats to {args.dump_json}", flush=True)


if __name__ == "__main__":
    main()
