#!/usr/bin/env python3
"""Generate and benchmark minimal TightCertTree / TightMaskTree / step-lift certificates.

Matches the executable Lean checkers in `LonelyRunner/Sieve/CompositeTightOrbit.lean`
(adapted from David H. Silver's MIT-licensed `github.com/silverdavi/lonely-runner`,
`Tight.lean` and `CertCheckers.lean` §1, Zenodo `10.5281/zenodo.24662550`).

Supports:
1. Exact minimal-Q0 threshold discovery for small `d^K` (`<= 10^6`) and interval-rule
   structural lower bounds (`min_fail`, `d^min_fail`) for large `d^K`.
2. Coordinate decision trees (`TightCertTree`: `.diag`, `.witness`, `.split`) via
   interval-model witness search `(alpha, beta, s)` over `[0, 1]`.
3. Binary mask-split trees (`TightMaskTree`: `.diag`, `.witness`, `.splitMask`),
   shrinking composite trees by 4x-100x (e.g., `K=19, d=4`: 24,133 -> 237 nodes).
4. Prime-power step-lift trees (`TightStepTree` for `d_prev -> d_prev * p`), bypassing
   the `3^17` wall at `K=17, d=9` (`3 -> 9` in ~3,100 total nodes).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from fractions import Fraction
import math
import time
from typing import Dict, List, Optional, Sequence, Tuple, Union


def popcount(x: int) -> int:
    return bin(x).count("1")


# ---------------------------------------------------------------------------
# Certificate tree representations (matching Lean types in CompositeTightOrbit)
# ---------------------------------------------------------------------------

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


# ---------------------------------------------------------------------------
# Breakpoint-free interval generation and rule tables
# ---------------------------------------------------------------------------

def get_intervals(K: int) -> List[Tuple[Fraction, Fraction, int, List[int]]]:
    """Return all maximal breakpoint-free intervals `(alpha, beta, min_Q0, A)` in `[0, 1]`."""
    N = K + 1
    bps = {Fraction(0), Fraction(1)}
    for i in range(K):
        ci = N * (i + 1)
        for k in range(1, ci):
            bps.add(Fraction(k, ci))
    sorted_bps = sorted(bps)
    ivs: List[Tuple[Fraction, Fraction, int, List[int]]] = []
    for idx in range(len(sorted_bps) - 1):
        a = sorted_bps[idx]
        b = sorted_bps[idx + 1]
        A = [int(a * N * (i + 1)) for i in range(K)]
        # 1 / Q0 < b - a  <=>  Q0 > 1 / (b - a)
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


def make_rules(
    K: int,
    d_prev: int,
    p: int,
    j0: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    include_s0: bool = False,
) -> List[IntervalRule]:
    """Build deduplicated `(alpha, beta, s)` witness rules for `d = d_prev * p`."""
    N = K + 1
    d = d_prev * p
    M = N // d
    assert N % d == 0, f"{d} does not divide N={N}"
    s_start = 0 if include_s0 else 1
    best_by_key: Dict[Tuple[int, ...], IntervalRule] = {}

    for a, b, q_req, A in ivs:
        if q_req > Q0:
            continue
        for s in range(s_start, d):
            good: List[int] = []
            fc: List[int] = []
            ok = True
            uncond = 0
            full = (1 << p) - 1
            for i in range(K):
                mask = 0
                for ki in range(p):
                    mi = (j0 * (i + 1) + d_prev * ki) % d
                    rem = (A[i] + s * M * mi) % N
                    if rem != 0 and rem != K:
                        mask |= 1 << ki
                if mask == 0:
                    ok = False
                    break
                good.append(mask)
                bad_cnt = p - popcount(mask)
                fc.append(bad_cnt)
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


# ---------------------------------------------------------------------------
# Exact Python verification matching Lean's integer arithmetic checker
# ---------------------------------------------------------------------------

def check_interval_witness_exact(
    K: int, d_prev: int, p: int, j0: int, Q0: int,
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
        ci = N * (i + 1)
        ai = (ci * a_num) // a_den
        if ci * b_num > (ai + 1) * b_den:
            return False
        mask = allowed_masks[i]
        for ki in range(p):
            if (mask >> ki) & 1:
                mi = (j0 * (i + 1) + d_prev * ki) % d
                rem = (ai + s * M * mi) % N
                if rem == 0 or rem == K:
                    return False
    return True


def verify_tree(
    tree: TightTree, K: int, d_prev: int, p: int, j0: int, Q0: int
) -> bool:
    """Verify any `TightCertTree`, `TightStepTree`, or `TightMaskTree`."""
    full = (1 << p) - 1

    def rec(node: TightTree, allowed: List[int]) -> bool:
        if isinstance(node, DiagNode):
            if not (0 <= node.j < p):
                return False
            for i in range(K):
                expected = 1 << ((node.j * (i + 1)) % p)
                if allowed[i] != 0 and allowed[i] != expected:
                    return False
            return True
        if isinstance(node, WitnessNode):
            return check_interval_witness_exact(
                K, d_prev, p, j0, Q0, allowed, node.alpha, node.beta, node.s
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

    return rec(tree, [full] * K)


# ---------------------------------------------------------------------------
# Exact Q0 & survivor evaluation for small d^K
# ---------------------------------------------------------------------------

def _eval_chunk(args: Tuple[int, int, int, int, int, List[Tuple[int, Tuple[int, ...]]]]) -> Tuple[int, int]:
    start, end, K, d, Q0, rules = args
    diags = {tuple((j * (i + 1)) % d for i in range(K)) for j in range(d)}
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


def analyze_small_exhaustive(
    K: int, d: int, Q0_check: int, ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]]
) -> Tuple[int, int, int]:
    """Return `(exact_min_Q0, survivors_at_Q0_check, total_non_diag)` for `d^K <= 10^6`."""
    total = d ** K
    rules_all = make_rules(K, 1, d, 0, 10**9, ivs)
    rules_all.sort(key=lambda r: r.q_req)
    compact_rules = [(r.q_req, r.good_masks) for r in rules_all]
    workers = 4 if total >= 50000 else 1
    if workers == 1:
        max_q, surv = _eval_chunk((0, total, K, d, Q0_check, compact_rules))
    else:
        step = (total + workers - 1) // workers
        chunks = [
            (i * step, min(total, (i + 1) * step), K, d, Q0_check, compact_rules)
            for i in range(workers)
            if i * step < total
        ]
        max_q = 0
        surv = 0
        with ProcessPoolExecutor(max_workers=4) as ex:
            for mq, sv in ex.map(_eval_chunk, chunks):
                max_q = max(max_q, mq)
                surv += sv
    return max_q, surv, total - d


# ---------------------------------------------------------------------------
# Decision tree builders (`TightCertTree` / `TightStepTree` & `TightMaskTree`)
# ---------------------------------------------------------------------------

def build_tight_cert_tree(
    K: int,
    d_prev: int,
    p: int,
    j0: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    node_limit: int = 30000,
    mode: str = "committed",
) -> Tuple[Optional[TightTree], int, bool]:
    """Build a `TightCertTree` (if `d_prev=1, j0=0`) or `TightStepTree` (`p`-ary branches)."""
    rules = make_rules(K, d_prev, p, j0, Q0, ivs)
    full = (1 << p) - 1
    diags = {tuple((j * (i + 1)) % p for i in range(K)): j for j in range(p)}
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
            # Lookahead across top rules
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


def build_tight_mask_tree(
    K: int,
    d: int,
    Q0: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    node_limit: int = 30000,
) -> Tuple[Optional[TightTree], int, bool]:
    """Build a binary `TightMaskTree` for `(K, d, Q0)`."""
    rules = make_rules(K, 1, d, 0, Q0, ivs)
    full = (1 << d) - 1
    diags = [tuple(1 << ((j * (i + 1)) % d) for i in range(K)) for j in range(d)]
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

    tree = rec((full,) * K, rules)
    return tree, nodes[0], aborted[0]


def min_fail_probe(
    K: int, d: int, Q0: int, ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]]
) -> Tuple[int, int]:
    """Return `(min_failing_coords, num_rules)` across all rules for `q_req <= Q0`."""
    rules = make_rules(K, 1, d, 0, Q0, ivs)
    if not rules:
        return K, 0
    full = (1 << d) - 1
    min_f = min(sum(1 for i in range(K) if r.good_masks[i] != full) for r in rules)
    return min_f, len(rules)


def find_min_q0_by_tree(
    K: int,
    d: int,
    ivs: Sequence[Tuple[Fraction, Fraction, int, List[int]]],
    lo: int,
    hi: int,
    use_mask: bool = False,
    node_limit: int = 15000,
) -> Optional[int]:
    """Binary search minimal `Q0` in `[lo, hi]` where tree builder closes."""
    ans: Optional[int] = None
    while lo <= hi:
        mid = (lo + hi) // 2
        if use_mask:
            t, _, _ = build_tight_mask_tree(K, d, mid, ivs, node_limit=node_limit)
        else:
            t, _, _ = build_tight_cert_tree(K, 1, d, 0, mid, ivs, node_limit=node_limit)
        if t is not None:
            ans = mid
            hi = mid - 1
        else:
            lo = mid + 1
    return ans


# ---------------------------------------------------------------------------
# Comprehensive benchmark & probe suite
# ---------------------------------------------------------------------------

def run_suite() -> None:
    print("=== Tight-Orbit Interval-Model Certificate Suite ===")

    # 1. k = 6 (K = 5, N = 6, d = 2, 3)
    print("\n[1] k = 6 (K = 5, N = 6, d = 2, 3)")
    ivs5 = get_intervals(5)
    for d in (2, 3):
        t0 = time.time()
        min_q0, _, total_nd = analyze_small_exhaustive(5, d, 0, ivs5)
        t_cert, n_cert, _ = build_tight_cert_tree(5, 1, d, 0, min_q0, ivs5)
        t_mask, n_mask, _ = build_tight_mask_tree(5, d, min_q0, ivs5)
        assert t_cert is not None and verify_tree(t_cert, 5, 1, d, 0, min_q0)
        assert t_mask is not None and verify_tree(t_mask, 5, 1, d, 0, min_q0)
        print(
            f"  K=5 d={d}: exact min Q0={min_q0} (non-diag={total_nd}), "
            f"TightCertTree={n_cert} nodes, TightMaskTree={n_mask} nodes "
            f"({time.time() - t0:.3f}s)"
        )

    # 2. k = 18 (K = 17, N = 18, d = 2, 3, 9)
    print("\n[2] k = 18 (K = 17, N = 18, d = 2 at Q0=336 & exact min Q0, d = 9 probe)")
    ivs17 = get_intervals(17)
    t0 = time.time()
    min_q17_2, surv336, nd17_2 = analyze_small_exhaustive(17, 2, 336, ivs17)
    t_cert_17_2, n_cert_17_2, _ = build_tight_cert_tree(17, 1, 2, 0, min_q17_2, ivs17)
    assert t_cert_17_2 is not None and verify_tree(t_cert_17_2, 17, 1, 2, 0, min_q17_2)
    t_cert_17_2_hi, n_cert_17_2_hi, _ = build_tight_cert_tree(17, 1, 2, 0, 2500, ivs17)
    assert t_cert_17_2_hi is not None and verify_tree(t_cert_17_2_hi, 17, 1, 2, 0, 2500)
    print(
        f"  K=17 d=2: at Q0=336 -> {surv336}/{nd17_2} non-diag survivors (36 intervals of len 1/306); "
        f"exact min Q0={min_q17_2}, TightCertTree={n_cert_17_2} nodes (at Q0=2500: {n_cert_17_2_hi} nodes) "
        f"({time.time() - t0:.2f}s)"
    )

    t0 = time.time()
    min_q17_3 = find_min_q0_by_tree(17, 3, ivs17, 1000, 3000, use_mask=False, node_limit=15000)
    t_cert_17_3, n_cert_17_3, _ = build_tight_cert_tree(17, 1, 3, 0, 2500, ivs17)
    assert t_cert_17_3 is not None and verify_tree(t_cert_17_3, 17, 1, 3, 0, 2500)
    print(
        f"  K=17 d=3: tree-verified min Q0={min_q17_3}, at Q0=2500 TightCertTree={n_cert_17_3} nodes "
        f"({time.time() - t0:.2f}s)"
    )

    t0 = time.time()
    mf9, nr9 = min_fail_probe(17, 9, 10**9, ivs17)
    _, n_raw9, ab9 = build_tight_cert_tree(17, 1, 9, 0, 2500, ivs17, node_limit=5000)
    step_counts = []
    for j0 in range(3):
        ts, ns, _ = build_tight_cert_tree(17, 3, 3, j0, 2500, ivs17)
        assert ts is not None and verify_tree(ts, 17, 3, 3, j0, 2500)
        step_counts.append(ns)
    print(
        f"  K=17 d=9 probe: raw TightCertTree min_fail={mf9}/17 across all {nr9} rules (s coprime to 3 "
        f"never pass unknown coords; {{0,3,6}}^17 forces >= 3^17 = {3**17:,} leaves; "
        f"5k-node probe aborted={ab9} at {n_raw9} nodes in {time.time() - t0:.2f}s); "
        f"2-stage 3->9 TightStepTree at Q0=2500 closes in {n_cert_17_3}+{sum(step_counts)}="
        f"{n_cert_17_3 + sum(step_counts)} nodes (branches {step_counts})!"
    )

    # 3. k = 20 (K = 19, N = 20, d = 2, 4, 5)
    print("\n[3] k = 20 (K = 19, N = 20, d = 2, 4, 5)")
    ivs19 = get_intervals(19)
    t0 = time.time()
    min_q19_2, _, nd19_2 = analyze_small_exhaustive(19, 2, 0, ivs19)
    t_cert_19_2, n_cert_19_2, _ = build_tight_cert_tree(19, 1, 2, 0, min_q19_2, ivs19)
    assert t_cert_19_2 is not None and verify_tree(t_cert_19_2, 19, 1, 2, 0, min_q19_2)
    print(
        f"  K=19 d=2: exact min Q0={min_q19_2} (non-diag={nd19_2}), TightCertTree={n_cert_19_2} nodes "
        f"({time.time() - t0:.2f}s)"
    )

    t0 = time.time()
    min_q19_4 = find_min_q0_by_tree(19, 4, ivs19, 1000, 3000, use_mask=True, node_limit=15000)
    t_mask_19_4, n_mask_19_4, _ = build_tight_mask_tree(19, 4, 2000, ivs19)
    assert t_mask_19_4 is not None and verify_tree(t_mask_19_4, 19, 1, 4, 0, 2000)
    step19_counts = []
    for j0 in range(2):
        ts, ns, _ = build_tight_cert_tree(19, 2, 2, j0, min_q19_2, ivs19)
        assert ts is not None and verify_tree(ts, 19, 2, 2, j0, min_q19_2)
        step19_counts.append(ns)
    print(
        f"  K=19 d=4: mask-tree min Q0={min_q19_4}, at Q0=2000 TightMaskTree={n_mask_19_4} nodes; "
        f"2->4 TightStepTree at Q0={min_q19_2} closes in {n_cert_19_2}+{sum(step19_counts)}="
        f"{n_cert_19_2 + sum(step19_counts)} nodes (branches {step19_counts}) ({time.time() - t0:.2f}s)"
    )

    t0 = time.time()
    mf5, nr5 = min_fail_probe(19, 5, 10**9, ivs19)
    _, n_mask5, ab5 = build_tight_mask_tree(19, 5, 3000, ivs19, node_limit=5000)
    print(
        f"  K=19 d=5 probe: min_fail={mf5}/19 across {nr5} rules (raw TightCertTree depth lb >= "
        f"5^{mf5} = {5**mf5:,} leaves); 5k-node mask probe at Q0=3000 aborted={ab5} "
        f"at {n_mask5} nodes ({time.time() - t0:.2f}s)"
    )

    # 4. k = 21 (K = 20, N = 21, d = 3, 7)
    print("\n[4] k = 21 (K = 20, N = 21, d = 3, 7)")
    ivs20 = get_intervals(20)
    t0 = time.time()
    min_q20_3 = find_min_q0_by_tree(20, 3, ivs20, 1500, 3500, use_mask=False, node_limit=15000)
    t_cert_20_3, n_cert_20_3, _ = build_tight_cert_tree(20, 1, 3, 0, 4000, ivs20)
    t_mask_20_3, n_mask_20_3, _ = build_tight_mask_tree(20, 3, 4000, ivs20)
    assert t_cert_20_3 is not None and verify_tree(t_cert_20_3, 20, 1, 3, 0, 4000)
    assert t_mask_20_3 is not None and verify_tree(t_mask_20_3, 20, 1, 3, 0, 4000)
    print(
        f"  K=20 d=3: min Q0={min_q20_3}, at Q0=4000 TightCertTree={n_cert_20_3} nodes, "
        f"TightMaskTree={n_mask_20_3} nodes ({time.time() - t0:.2f}s)"
    )

    t0 = time.time()
    mf7, nr7 = min_fail_probe(20, 7, 10**9, ivs20)
    _, n_mask7, ab7 = build_tight_mask_tree(20, 7, 5000, ivs20, node_limit=5000)
    print(
        f"  K=20 d=7 probe: min_fail={mf7}/20 across {nr7} rules (raw TightCertTree depth lb >= "
        f"7^{mf7} = {7**mf7:,} leaves); 5k-node mask probe at Q0=5000 aborted={ab7} "
        f"at {n_mask7} nodes ({time.time() - t0:.2f}s)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Build TightCertTree / TightMaskTree certificates.")
    parser.add_argument("--K", type=int, help="Number of moving runners K (modulus N = K + 1).")
    parser.add_argument("--d", type=int, help="Divisor d of K + 1 (or prime step p if --step-prev set).")
    parser.add_argument("--Q0", type=int, help="Minimum modulus threshold Q0.")
    parser.add_argument("--step-prev", type=int, default=1, help="Previous prime-power d_prev (default 1).")
    parser.add_argument("--j0", type=int, default=0, help="Diagonal branch j0 < step-prev (default 0).")
    parser.add_argument("--mask", action="store_true", help="Build TightMaskTree instead of TightCertTree.")
    parser.add_argument("--node-limit", type=int, default=30000, help="Node budget for tree builder.")
    parser.add_argument("--emit-lean", type=str, default=None, help="Emit Lean def with given name.")
    parser.add_argument("--min-q0", action="store_true", help="Search minimal Q0 for (K, d).")
    args = parser.parse_args()

    if args.K is None:
        run_suite()
        return

    assert args.d is not None, "--d is required when --K is specified"
    ivs = get_intervals(args.K)
    if args.min_q0:
        if args.step_prev == 1 and (args.d ** args.K) <= 600000:
            q0, surv, nd = analyze_small_exhaustive(args.K, args.d, args.Q0 or 0, ivs)
            print(f"K={args.K} d={args.d}: exact min Q0={q0} (surv at {args.Q0 or 0}: {surv}/{nd})")
        else:
            q0 = find_min_q0_by_tree(args.K, args.d, ivs, 100, 10000, use_mask=args.mask, node_limit=args.node_limit)
            print(f"K={args.K} d={args.d}: tree-search min Q0={q0}")
        if args.Q0 is None:
            return

    assert args.Q0 is not None, "--Q0 is required unless --min-q0 is used alone"
    t0 = time.time()
    if args.mask:
        assert args.step_prev == 1
        tree, nodes, ab = build_tight_mask_tree(args.K, args.d, args.Q0, ivs, node_limit=args.node_limit)
        p_check = args.d
    else:
        tree, nodes, ab = build_tight_cert_tree(
            args.K, args.step_prev, args.d, args.j0, args.Q0, ivs, node_limit=args.node_limit
        )
        p_check = args.d
    dt = time.time() - t0
    if tree is None:
        print(f"FAILED (aborted={ab}) after {nodes} nodes in {dt:.2f}s")
        return
    ok = verify_tree(tree, args.K, args.step_prev, p_check, args.j0, args.Q0)
    print(f"OK verified={ok} nodes={tree.size()} (visited={nodes}) in {dt:.3f}s")
    if args.emit_lean:
        ty = f"TightMaskTree {args.K}" if args.mask else f"TightCertTree {args.K}"
        print(f"def {args.emit_lean} : {ty} :=")
        print(tree.to_lean(0))


if __name__ == "__main__":
    main()
