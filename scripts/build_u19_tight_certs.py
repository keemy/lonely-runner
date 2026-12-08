#!/usr/bin/env python3
"""Generate and benchmark minimal TightCertTree / TightMaskTree / step-lift certificates
for an arbitrary base vector `base : Fin K -> N`, specialized to
`u19Base = [1..17, 19, 36]` (`K = 19, N = 20`) and standard `(1..19)`.

Matches the executable Lean checkers in `LonelyRunner/Sieve/CompositeTightBase.lean`
and `LonelyRunner/Sieve/CompositeTightOrbit.lean`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
import time
from typing import Dict, List, Optional, Sequence, Tuple, Union


U19_BASE: List[int] = list(range(1, 18)) + [19, 36]
STD19_BASE: List[int] = list(range(1, 20))


def popcount(x: int) -> int:
    return bin(x).count("1")


@dataclass(frozen=True)
class DiagNode:
    j: int

    def size(self) -> int:
        return 1

    def to_lean(self, indent: int = 0) -> str:
        return f".diag {self.j}"


@dataclass(frozen=True)
class WitnessNode:
    alpha: Fraction
    beta: Fraction
    s: int

    def size(self) -> int:
        return 1

    def to_lean(self, indent: int = 0) -> str:
        a = f"(mkRat {self.alpha.numerator} {self.alpha.denominator})"
        b = f"(mkRat {self.beta.numerator} {self.beta.denominator})"
        return f".witness {a} {b} {self.s}"


@dataclass(frozen=True)
class SplitNode:
    coord: int
    branches: Tuple["TightTree", ...]

    def size(self) -> int:
        return 1 + sum(b.size() for b in self.branches)

    def to_lean(self, indent: int = 0) -> str:
        pad = " " * (indent + 2)
        lines = [f".split {self.coord} ["]
        for idx, br in enumerate(self.branches):
            comma = "," if idx + 1 < len(self.branches) else ""
            sub = br.to_lean(indent + 4)
            lines.append(f"{pad}  {sub}{comma}")
        lines.append(f"{pad}]")
        return "\n".join(lines)


@dataclass(frozen=True)
class SplitMaskNode:
    coord: int
    mask: int
    in_mask: "TightTree"
    out_mask: "TightTree"

    def size(self) -> int:
        return 1 + self.in_mask.size() + self.out_mask.size()

    def to_lean(self, indent: int = 0) -> str:
        pad = " " * (indent + 2)
        s_in = self.in_mask.to_lean(indent + 2)
        s_out = self.out_mask.to_lean(indent + 2)
        return (
            f".splitMask {self.coord} {self.mask}\n"
            f"{pad}({s_in})\n"
            f"{pad}({s_out})"
        )


TightTree = Union[DiagNode, WitnessNode, SplitNode, SplitMaskNode]


def get_intervals_base(K: int, base: Sequence[int]) -> List[Tuple[Fraction, Fraction, int, List[int]]]:
    """Return all maximal breakpoint-free intervals `(alpha, beta, min_Q0, A)` in `[0, 1]`."""
    assert len(base) == K
    N = K + 1
    bps = {Fraction(0), Fraction(1)}
    for b_i in base:
        ci = N * b_i
        for k in range(1, ci):
            bps.add(Fraction(k, ci))
    sorted_bps = sorted(bps)
    ivs: List[Tuple[Fraction, Fraction, int, List[int]]] = []
    for idx in range(len(sorted_bps) - 1):
        a = sorted_bps[idx]
        b = sorted_bps[idx + 1]
        A = [int(a * N * b_i) for b_i in base]
        q_req = int(1 // (b - a)) + 1
        ivs.append((a, b, q_req, A))
    return ivs


@dataclass(frozen=True)
class IntervalRule:
    alpha: Fraction
    beta: Fraction
    q_req: int
    s: int
    good_masks: Tuple[int, ...]
    fail_counts: Tuple[int, ...]
    total_uncond: int


def make_rules_base(
    K: int,
    base: Sequence[int],
    d_prev: int,
    p: int,
    j0: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    include_s0: bool = False,
) -> List[IntervalRule]:
    N = K + 1
    d = d_prev * p
    M = N // d
    assert N % d == 0, f"{d} does not divide N={N}"
    s_start = 0 if include_s0 else 1
    best_by_key: Dict[Tuple[int, ...], IntervalRule] = {}
    full = (1 << p) - 1

    for a, b, q_req, A in ivs:
        if q_req > Q0:
            continue
        for s in range(s_start, d):
            good: List[int] = []
            fc: List[int] = []
            ok = True
            uncond = 0
            for i in range(K):
                b_i = base[i]
                mask = 0
                for ki in range(p):
                    mi = (j0 * b_i + d_prev * ki) % d
                    rem = (A[i] + s * M * mi) % N
                    if rem != 0 and rem != K:
                        mask |= 1 << ki
                if mask == 0:
                    ok = False
                    break
                good.append(mask)
                fc.append(p - popcount(mask))
                if mask == full:
                    uncond += 1
            if not ok:
                continue
            key = tuple(good)
            prev = best_by_key.get(key)
            if prev is None or q_req < prev.q_req:
                best_by_key[key] = IntervalRule(
                    alpha=a,
                    beta=b,
                    q_req=q_req,
                    s=s,
                    good_masks=key,
                    fail_counts=tuple(fc),
                    total_uncond=uncond,
                )
    rules = list(best_by_key.values())
    rules.sort(key=lambda r: (-r.total_uncond, sum(r.fail_counts), r.q_req))
    return rules


def check_interval_witness_exact_base(
    K: int, base: Sequence[int], d_prev: int, p: int, j0: int, Q0: int,
    allowed_masks: Sequence[int], alpha: Fraction, beta: Fraction, s: int
) -> bool:
    if Q0 <= 0 or alpha < 0:
        return False
    a_num, a_den = alpha.numerator, alpha.denominator
    b_num, b_den = beta.numerator, beta.denominator
    if a_den * b_den >= Q0 * (b_num * a_den - a_num * b_den):
        return False
    N = K + 1
    d = d_prev * p
    M = N // d
    for i in range(K):
        b_i = base[i]
        ci = N * b_i
        ai = (ci * a_num) // a_den
        if ci * b_num > (ai + 1) * b_den:
            return False
        mask = allowed_masks[i]
        for ki in range(p):
            if (mask >> ki) & 1:
                mi = (j0 * b_i + d_prev * ki) % d
                rem = (ai + s * M * mi) % N
                if rem == 0 or rem == K:
                    return False
    return True


def verify_tree_base(
    tree: TightTree, K: int, base: Sequence[int], d_prev: int, p: int, j0: int, Q0: int,
    init_allowed: Optional[Sequence[int]] = None,
) -> bool:
    full = (1 << p) - 1
    start = list(init_allowed) if init_allowed is not None else [full] * K
    assert len(start) == K

    def rec(node: TightTree, allowed: List[int]) -> bool:
        if isinstance(node, DiagNode):
            if not (0 <= node.j < p):
                return False
            for i in range(K):
                expected = 1 << ((node.j * base[i]) % p)
                if allowed[i] != 0 and allowed[i] != expected:
                    return False
            return True
        if isinstance(node, WitnessNode):
            return check_interval_witness_exact_base(
                K, base, d_prev, p, j0, Q0, allowed, node.alpha, node.beta, node.s
            )
        if isinstance(node, SplitNode):
            if len(node.branches) != p:
                return False
            c = node.coord
            old = allowed[c]
            for idx, br in enumerate(node.branches):
                bit = 1 << idx
                if old & bit:
                    nxt = list(allowed)
                    nxt[c] = bit
                    if not rec(br, nxt):
                        return False
            return True
        if isinstance(node, SplitMaskNode):
            c = node.coord
            old = allowed[c]
            nxt_in = list(allowed)
            nxt_in[c] = old & node.mask
            if not rec(node.in_mask, nxt_in):
                return False
            nxt_out = list(allowed)
            nxt_out[c] = old ^ (old & node.mask)
            return rec(node.out_mask, nxt_out)
        return False

    return rec(tree, start)


def verify_zero0_mask_tree_base(
    tree: TightTree, K: int, base: Sequence[int], d: int, Q0: int
) -> bool:
    """Verify a `×d`-normalized `TightMaskTree` matching `checkZero0MaskTreeBase` (`m[0]=0`)."""
    full = (1 << d) - 1
    init = [1 if i == 0 else full for i in range(K)]
    return verify_tree_base(tree, K, base, 1, d, 0, Q0, init_allowed=init)


def verify_norm_mask_trees_base(
    trees: Sequence[TightTree], K: int, base: Sequence[int], d: int, Q0: int
) -> bool:
    """Verify a `d(d-1)`-normalized `TightMaskTree` family matching `checkNormMaskTreesBase`."""
    if len(trees) != K - 1:
        return False
    full = (1 << d) - 1
    for idx, t in enumerate(trees):
        r = idx + 1
        init = [1 if i < r else (2 if i == r else full) for i in range(K)]
        if not verify_tree_base(t, K, base, 1, d, 0, Q0, init_allowed=init):
            return False
    return True


def _eval_chunk_base(
    args: Tuple[int, int, int, Tuple[int, ...], int, int, List[Tuple[int, Tuple[int, ...]]]]
) -> Tuple[int, int]:
    start, end, K, base, d, Q0, rules = args
    diags = {tuple((j * base[i]) % d for i in range(K)) for j in range(d)}
    max_q = 0
    surv = 0
    for idx in range(start, end):
        m = []
        tmp = idx
        for _ in range(K):
            m.append(tmp % d)
            tmp //= d
        mt = tuple(m)
        if mt in diags:
            continue
        found = None
        for q_req, good in rules:
            if all((good[i] >> m[i]) & 1 for i in range(K)):
                found = q_req
                break
        if found is None or found > Q0:
            surv += 1
        if found is None:
            max_q = 10**9
        elif found > max_q:
            max_q = found
    return max_q, surv


def analyze_small_exhaustive_base(
    K: int, base: Sequence[int], d: int, Q0_check: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]]
) -> Tuple[int, int, int]:
    total = d ** K
    rules_all = make_rules_base(K, base, 1, d, 0, 10**9, ivs)
    rules_all.sort(key=lambda r: r.q_req)
    compact_rules = [(r.q_req, r.good_masks) for r in rules_all]
    workers = 4 if total >= 50000 else 1
    base_t = tuple(base)
    if workers == 1:
        max_q, surv = _eval_chunk_base((0, total, K, base_t, d, Q0_check, compact_rules))
    else:
        step = (total + workers - 1) // workers
        chunks = [
            (i * step, min(total, (i + 1) * step), K, base_t, d, Q0_check, compact_rules)
            for i in range(workers)
            if i * step < total
        ]
        max_q = 0
        surv = 0
        with ProcessPoolExecutor(max_workers=4) as ex:
            for mq, sv in ex.map(_eval_chunk_base, chunks):
                max_q = max(max_q, mq)
                surv += sv
    return max_q, surv, total - len({tuple((j * base[i]) % d for i in range(K)) for j in range(d)})


def build_tight_cert_tree_base(
    K: int,
    base: Sequence[int],
    d_prev: int,
    p: int,
    j0: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    node_limit: int = 30000,
    mode: str = "committed",
) -> Tuple[Optional[TightTree], int, bool]:
    rules = make_rules_base(K, base, d_prev, p, j0, Q0, ivs)
    full = (1 << p) - 1
    diags = {tuple((j * base[i]) % p for i in range(K)): j for j in range(p)}
    nodes = [0]
    aborted = [False]

    def rec(known: Tuple[Optional[int], ...], compat: List[IntervalRule]) -> Optional[TightTree]:
        nodes[0] += 1
        if nodes[0] > node_limit:
            aborted[0] = True
            return None
        unknowns = [i for i in range(K) if known[i] is None]
        if not unknowns:
            kt = tuple(known)  # type: ignore[arg-type]
            if kt in diags:
                return DiagNode(diags[kt])
        for r in compat:
            if all(r.good_masks[i] == full for i in unknowns):
                return WitnessNode(r.alpha, r.beta, r.s)
        if not compat or not unknowns:
            return None

        if mode == "committed":
            best_r = min(
                compat,
                key=lambda r: (
                    sum(1 for i in unknowns if r.good_masks[i] != full),
                    sum(r.fail_counts[i] for i in unknowns),
                ),
            )
            fail_coords = [i for i in unknowns if best_r.good_masks[i] != full]
            if not fail_coords:
                return None
            c = max(
                fail_coords,
                key=lambda i: (
                    popcount(best_r.good_masks[i]),
                    sum(1 for r in compat if r.good_masks[i] != full),
                ),
            )
        else:
            scored = sorted(
                ((sum(1 for i in unknowns if r.good_masks[i] != full), idx, r)
                 for idx, r in enumerate(compat)),
                key=lambda x: x[0],
            )
            min_f = scored[0][0]
            cands = set()
            for fcnt, _, r in scored[:15]:
                if fcnt > min_f + 2:
                    break
                for i in unknowns:
                    if r.good_masks[i] != full:
                        cands.add(i)
            if not cands:
                cands = set(unknowns)
            best_sc = (-1, -1)
            c = unknowns[0]
            for cand in cands:
                unk2 = [i for i in unknowns if i != cand]
                imm = 0
                tot = 0
                for v in range(p):
                    closed = False
                    bf = K + 1
                    for _, _, r in scored:
                        if (r.good_masks[cand] >> v) & 1:
                            f2 = sum(1 for i in unk2 if r.good_masks[i] != full)
                            if f2 == 0:
                                closed = True
                                break
                            if f2 < bf:
                                bf = f2
                    if closed:
                        imm += 1
                        tot += K
                    else:
                        tot += K - bf
                if (imm, tot) > best_sc:
                    best_sc = (imm, tot)
                    c = cand

        branches: List[TightTree] = []
        for v in range(p):
            k2 = list(known)
            k2[c] = v
            comp2 = [r for r in compat if (r.good_masks[c] >> v) & 1]
            sub = rec(tuple(k2), comp2)
            if sub is None:
                return None
            branches.append(sub)
        return SplitNode(c, tuple(branches))

    tree = rec((None,) * K, rules)
    return tree, nodes[0], aborted[0]


def build_tight_mask_tree_base(
    K: int,
    base: Sequence[int],
    d: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    node_limit: int = 30000,
    init_allowed: Optional[Sequence[int]] = None,
    rules: Optional[Sequence[IntervalRule]] = None,
) -> Tuple[Optional[TightTree], int, bool]:
    all_rules = list(rules) if rules is not None else make_rules_base(K, base, 1, d, 0, Q0, ivs)
    full = (1 << d) - 1
    start = tuple(init_allowed) if init_allowed is not None else (full,) * K
    assert len(start) == K
    compat_init = [
        r for r in all_rules if all((start[i] & r.good_masks[i]) != 0 for i in range(K))
    ]
    diags = [tuple(1 << ((j * base[i]) % d) for i in range(K)) for j in range(d)]
    nodes = [0]
    aborted = [False]

    def rec(allowed: Tuple[int, ...], compat: List[IntervalRule]) -> Optional[TightTree]:
        nodes[0] += 1
        if nodes[0] > node_limit:
            aborted[0] = True
            return None
        if any(a == 0 for a in allowed):
            return DiagNode(0)
        for j, dt in enumerate(diags):
            if all((allowed[i] & ~dt[i]) == 0 for i in range(K)):
                return DiagNode(j)
        for r in compat:
            if all((allowed[i] & ~r.good_masks[i]) == 0 for i in range(K)):
                return WitnessNode(r.alpha, r.beta, r.s)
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
        comp1 = [r for r in compat if (m_good & r.good_masks[c]) != 0]
        left = rec(tuple(a1), comp1)
        if left is None:
            return None

        a2 = list(allowed)
        a2[c] = m_bad
        comp2 = [r for r in compat if (m_bad & r.good_masks[c]) != 0]
        right = rec(tuple(a2), comp2)
        if right is None:
            return None

        return SplitMaskNode(c, m_good, left, right)

    tree = rec(start, compat_init)
    return tree, nodes[0], aborted[0]


def build_zero0_mask_tree_base(
    K: int,
    base: Sequence[int],
    d: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    node_limit: int = 30000,
) -> Tuple[Optional[TightTree], int, bool]:
    """Build a `×d`-normalized `TightMaskTree` (`m[0] = 0`, matching `checkZero0MaskTreeBase`)."""
    full = (1 << d) - 1
    init = [1 if i == 0 else full for i in range(K)]
    return build_tight_mask_tree_base(K, base, d, Q0, ivs, node_limit=node_limit, init_allowed=init)


def build_norm_mask_trees_base(
    K: int,
    base: Sequence[int],
    d: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    node_limit: int = 50000,
) -> Tuple[Optional[List[TightTree]], int, bool]:
    """Build a `d(d-1)`-normalized `TightMaskTree` family for prime `d` (`checkNormMaskTreesBase`)."""
    rules = make_rules_base(K, base, 1, d, 0, Q0, ivs)
    full = (1 << d) - 1
    trees: List[TightTree] = []
    tot_nodes = 0
    for idx in range(K - 1):
        r = idx + 1
        init = [1 if i < r else (2 if i == r else full) for i in range(K)]
        t, n, ab = build_tight_mask_tree_base(
            K, base, d, Q0, ivs, node_limit=node_limit, init_allowed=init, rules=rules
        )
        tot_nodes += n
        if t is None:
            return None, tot_nodes, ab
        trees.append(t)
    return trees, tot_nodes, False


def export_sym_cnf_base(
    K: int,
    base: Sequence[int],
    d: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    path: str,
    sym: bool = True,
) -> Tuple[int, int]:
    """Export one-hot DIMACS CNF matching `structClauses K d` + interval-box clauses for `base`."""
    rules = make_rules_base(K, base, 1, d, 0, Q0, ivs)

    def var(i: int, v: int) -> int:
        return i * d + v + 1

    clauses: List[List[int]] = []
    for i in range(K):
        clauses.append([var(i, v) for v in range(d)])
        for v1 in range(d):
            for v2 in range(v1 + 1, d):
                clauses.append([-var(i, v1), -var(i, v2)])
    if sym:
        clauses.append([var(0, 0)])
        clauses.append([-var(i, 0) for i in range(1, K)])
        for i in range(1, K):
            prefix = [-var(j, 0) for j in range(1, i)]
            for v in range(2, d):
                clauses.append(prefix + [-var(i, v)])
    else:
        for j in range(d):
            clauses.append([-var(i, (j * base[i]) % d) for i in range(K)])
    for r in rules:
        cl: List[int] = []
        for i in range(K):
            gm = r.good_masks[i]
            for v in range(d):
                if not ((gm >> v) & 1):
                    cl.append(var(i, v))
        clauses.append(cl)
    with open(path, "w") as f:
        f.write(f"p cnf {K * d} {len(clauses)}\n")
        for cl in clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")
    return len(rules), len(clauses)


def min_fail_probe_base(
    K: int, base: Sequence[int], d: int, Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]]
) -> Tuple[int, int]:
    rules = make_rules_base(K, base, 1, d, 0, Q0, ivs)
    if not rules:
        return K, 0
    full = (1 << d) - 1
    min_f = min(sum(1 for i in range(K) if r.good_masks[i] != full) for r in rules)
    return min_f, len(rules)


def find_min_q0_step(
    K: int,
    base: Sequence[int],
    d_prev: int,
    p: int,
    j0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    lo: int,
    hi: int,
    use_mask: bool = False,
    node_limit: int = 30000,
) -> Optional[int]:
    ans: Optional[int] = None
    while lo <= hi:
        mid = (lo + hi) // 2
        if use_mask:
            assert d_prev == 1 and j0 == 0
            t, _, _ = build_tight_mask_tree_base(K, base, p, mid, ivs, node_limit=node_limit)
        else:
            t, _, _ = build_tight_cert_tree_base(K, base, d_prev, p, j0, mid, ivs, node_limit=node_limit)
        if t is not None:
            ans = mid
            hi = mid - 1
        else:
            lo = mid + 1
    return ans


def run_u19_probe(emit_lean: bool = False) -> None:
    K = 19
    print("=== u19Base = (1..17, 19, 36) (K=19, N=20) Tight-Lift Certificate Probe ===")
    t0 = time.time()
    ivs_u = get_intervals_base(K, U19_BASE)
    print(f"Intervals for u19Base: {len(ivs_u)} (max q_req={max(x[2] for x in ivs_u)}) ({time.time()-t0:.2f}s)")

    # 1. d = 2 exact min Q0
    t0 = time.time()
    min_q2, _, nd2 = analyze_small_exhaustive_base(K, U19_BASE, 2, 0, ivs_u)
    t_d2, n_d2, _ = build_tight_cert_tree_base(K, U19_BASE, 1, 2, 0, min_q2, ivs_u)
    assert t_d2 is not None and verify_tree_base(t_d2, K, U19_BASE, 1, 2, 0, min_q2)
    print(f"u19Base d=2: exact min Q0={min_q2} (non-diag={nd2}), TightCertTree={n_d2} nodes ({time.time()-t0:.2f}s)")

    # 2. 2 -> 4 step trees
    t0 = time.time()
    step_min_q = []
    for j0 in range(2):
        mq = find_min_q0_step(K, U19_BASE, 2, 2, j0, ivs_u, 100, 10000, node_limit=30000)
        step_min_q.append(mq)
    q0_24 = max(min_q2, *(mq for mq in step_min_q if mq is not None))
    t_d2_q24, n_d2_q24, _ = build_tight_cert_tree_base(K, U19_BASE, 1, 2, 0, q0_24, ivs_u)
    assert t_d2_q24 is not None and verify_tree_base(t_d2_q24, K, U19_BASE, 1, 2, 0, q0_24)
    step_trees = []
    step_sizes = []
    for j0 in range(2):
        ts, ns, _ = build_tight_cert_tree_base(K, U19_BASE, 2, 2, j0, q0_24, ivs_u, node_limit=50000)
        assert ts is not None and verify_tree_base(ts, K, U19_BASE, 2, 2, j0, q0_24)
        step_trees.append(ts)
        step_sizes.append(ns)
    print(
        f"u19Base 2->4: step min Q0s={step_min_q}, combined Q0={q0_24}; "
        f"d=2 nodes={n_d2_q24}, step nodes={step_sizes} (total={n_d2_q24 + sum(step_sizes)}) ({time.time()-t0:.2f}s)"
    )

    # Also check d=4 mask tree (unreduced vs ×4 zero0-normalized)
    t0 = time.time()
    mq_mask4 = find_min_q0_step(K, U19_BASE, 1, 4, 0, ivs_u, 100, 10000, use_mask=True, node_limit=30000)
    if mq_mask4 is not None:
        tm4, nm4, _ = build_tight_mask_tree_base(K, U19_BASE, 4, mq_mask4, ivs_u, node_limit=30000)
        tz4, nz4, _ = build_zero0_mask_tree_base(K, U19_BASE, 4, mq_mask4, ivs_u, node_limit=30000)
        assert tz4 is not None and verify_zero0_mask_tree_base(tz4, K, U19_BASE, 4, mq_mask4)
        print(
            f"u19Base d=4 mask: min Q0={mq_mask4}, TightMaskTree={nm4} nodes, "
            f"zero0(x4)={nz4} nodes ({time.time()-t0:.2f}s)"
        )
    else:
        print(f"u19Base d=4 mask: failed up to Q0=10000 ({time.time()-t0:.2f}s)")

    # 3. d = 5 probe + d(d-1)=20x normalized TightMaskTree for u19Base and STD19_BASE
    for label, base in [("u19Base", U19_BASE), ("std19Base", STD19_BASE)]:
        t0 = time.time()
        ivs = ivs_u if label == "u19Base" else get_intervals_base(K, base)
        mf5, nr5 = min_fail_probe_base(K, base, 5, 10**9, ivs)
        t_c5, n_c5, ab_c5 = build_tight_cert_tree_base(K, base, 1, 5, 0, 10000, ivs, node_limit=10000)
        t_m5, n_m5, ab_m5 = build_tight_mask_tree_base(K, base, 5, 10000, ivs, node_limit=10000)
        ts_nm5, n_nm5, ab_nm5 = build_norm_mask_trees_base(K, base, 5, 10000, ivs, node_limit=50000)
        ok_nm5 = ts_nm5 is not None and verify_norm_mask_trees_base(ts_nm5, K, base, 5, 10000)
        print(
            f"{label} d=5 (Q0=10000): min_fail={mf5}/19 across {nr5} rules (5^{mf5}={5**mf5:,}); "
            f"unreduced cert={n_c5}(ab={ab_c5}), mask={n_m5}(ab={ab_m5}); "
            f"norm(x20) TightMaskTree: verified={ok_nm5} total_nodes={n_nm5} ({time.time()-t0:.2f}s)"
        )

    if emit_lean:
        print("\n--- LEAN DEFINITIONS ---")
        print(f"def certTree_u19_d2_{q0_24} : TightCertTree 19 :=")
        print(t_d2_q24.to_lean(0))
        for j0, ts in enumerate(step_trees):
            print(f"\ndef stepTree_u19_2_4_j{j0}_{q0_24} : TightCertTree 19 :=")
            print(ts.to_lean(0))


def main() -> None:
    parser = argparse.ArgumentParser(description="Build u19Base tight-lift certificates.")
    parser.add_argument("--emit-lean", action="store_true", help="Print Lean certificate defs.")
    args = parser.parse_args()
    run_u19_probe(emit_lean=args.emit_lean)


if __name__ == "__main__":
    main()
