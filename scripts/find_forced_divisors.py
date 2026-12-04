#!/usr/bin/env python3
"""Search and verify compact p-adic LiftTree certificates and forced-divisor obstructions.

Matches the executable checker `LonelyRunner.checkLiftTree` in
`LonelyRunner/Sieve/ForcedPrimePowers.lean` (adapted from David H. Silver's
MIT-licensed `github.com/silverdavi/lonely-runner`, `CertCheckers.lean` §2).

Also probes `q^e > n + 1` across `n = 16..20` (`k = 17..21`) and constructs
explicit modular obstruction witnesses showing why pure p-adic `LiftTree`s cannot
close `2^5, 3^3, 5^2` (and hence `2^7, 2^8, 2^9, 3^4, 3^5`) at `n = 16..20`
without additional structural arguments.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import math
import random
import time
from dataclasses import dataclass
from typing import Optional, Tuple, Union


@dataclass
class DvdLeaf:
    def size(self) -> int:
        return 1

    def to_lean(self, indent: int = 0) -> str:
        return ".dvd"


@dataclass
class WitnessLeaf:
    E: int
    T: int

    def size(self) -> int:
        return 1

    def to_lean(self, indent: int = 0) -> str:
        return f".witness {self.E} {self.T}"


@dataclass
class NonPrimLeaf:
    def size(self) -> int:
        return 1

    def to_lean(self, indent: int = 0) -> str:
        return ".nonPrim"


@dataclass
class WShiftLeaf:
    E: int

    def size(self) -> int:
        return 1

    def to_lean(self, indent: int = 0) -> str:
        return f".wshift {self.E}"


@dataclass
class BranchNode:
    coord: int
    children: list

    def size(self) -> int:
        return 1 + sum(c.size() for c in self.children)

    def to_lean(self, indent: int = 0) -> str:
        pad = " " * (indent + 2)
        lines = [f".branch {self.coord}"]
        for idx, ch in enumerate(self.children):
            prefix = "[" if idx == 0 else " "
            suffix = " ]" if idx == len(self.children) - 1 else ","
            sub = ch.to_lean(indent + 4)
            lines.append(f"{pad}{prefix} {sub}{suffix}")
        return "\n".join(lines)


LiftTree = Union[DvdLeaf, WitnessLeaf, NonPrimLeaf, WShiftLeaf, BranchNode]


def padic_val_mod(p: int, ei: int, wi: int, target: int) -> int:
    if ei == 0:
        return 0
    pe = p ** ei
    r = wi % pe
    if r == 0:
        return min(ei, target)
    c = 0
    while r % p == 0 and c < target:
        r //= p
        c += 1
    return c


def check_witness(n: int, p: int, E: int, T: int, e: tuple[int, ...], w: tuple[int, ...]) -> bool:
    if E <= 0 or T <= 0:
        return False
    M = p ** E
    for i in range(n):
        pe = p ** e[i]
        if e[i] >= E:
            rem = (T * (w[i] % M)) % M
            if (n + 1) * min(rem, M - rem) < M:
                return False
        else:
            cnt = p ** (E - e[i])
            base = w[i] % pe
            for j in range(cnt):
                rem = (T * (base + j * pe)) % M
                if (n + 1) * min(rem, M - rem) < M:
                    return False
    return True


def find_witness(n: int, p: int, e: tuple[int, ...], w: tuple[int, ...], max_E: int) -> Optional[Tuple[int, int]]:
    if any(ei == 0 for ei in e):
        return None
    for E in range(1, max_E + 1):
        M = p ** E
        for T in range(1, M // 2 + 1):
            if check_witness(n, p, E, T, e, w):
                return (E, T)
    return None


def single_wshift_cost(n: int, d: int, x: int) -> int:
    if x % d == 0:
        return 0
    g = math.gcd(x, d)
    return g * ((2 * (d // g) - 1) // (n + 1) + 1)


def check_wshift(n: int, p: int, E: int, e: tuple[int, ...], w: tuple[int, ...]) -> bool:
    d = p ** E
    if d < 2:
        return False
    has_div = any(e[i] >= E and w[i] % d == 0 for i in range(n))
    if not has_div:
        return False
    has_nondiv = any(e[i] >= 1 and (w[i] % (p ** min(e[i], E))) != 0 for i in range(n))
    if not has_nondiv:
        return False
    total = 0
    for i in range(n):
        if e[i] >= E:
            total += single_wshift_cost(n, d, w[i])
        else:
            pe = p ** e[i]
            base = w[i] % pe
            cnt = p ** (E - e[i])
            worst = max(single_wshift_cost(n, d, base + j * pe) for j in range(cnt))
            total += worst
        if total >= d:
            return False
    return total < d


def find_wshift(n: int, p: int, e: tuple[int, ...], w: tuple[int, ...], max_E: int) -> Optional[int]:
    max_e = max(e)
    for E in range(1, min(max_e, max_E) + 1):
        if check_wshift(n, p, E, e, w):
            return E
    return None


def search_lift_tree(
    n: int,
    p: int,
    target: int,
    max_nodes: int = 5000,
    max_E: int = 5,
    max_depth: int = 24,
    use_wshift: bool = True,
) -> Tuple[Optional[LiftTree], int]:
    """DFS solver building a compact LiftTree certifying `p^target | speedProd v`."""
    budget = [max_nodes]

    def dfs(e: tuple[int, ...], w: tuple[int, ...], depth: int) -> Optional[LiftTree]:
        if budget[0] <= 0:
            return None
        budget[0] -= 1

        # 1. Divisibility leaf
        val = sum(padic_val_mod(p, e[i], w[i], target) for i in range(n))
        if val >= target:
            return DvdLeaf()

        # 2. Non-primitive leaf (p | v_i for all i)
        if all(e[i] >= 1 and w[i] % p == 0 for i in range(n)):
            return NonPrimLeaf()

        # 3. Grid witness leaf
        wit = find_witness(n, p, e, w, max_E=max_E)
        if wit is not None:
            return WitnessLeaf(wit[0], wit[1])

        # 4. Weighted-shift leaf
        if use_wshift:
            ws = find_wshift(n, p, e, w, max_E=max_E)
            if ws is not None:
                return WShiftLeaf(ws)

        if depth >= max_depth:
            return None

        # Choose coordinate to lift:
        # First lift unconstrained coordinates (e[i] == 0) so grid witnesses can fire,
        # otherwise lift the lowest-precision zero-residue coordinate, or lowest-precision overall.
        unconstrained = [i for i in range(n) if e[i] == 0]
        if unconstrained:
            coord = unconstrained[0]
        else:
            zeros = [i for i in range(n) if w[i] % (p ** e[i]) == 0]
            if zeros:
                coord = min(zeros, key=lambda i: e[i])
            else:
                min_e = min(e)
                if min_e >= max_E:
                    return None
                coord = e.index(min_e)

        pe = p ** e[coord]
        base = w[coord] % pe
        children = []
        for j in range(p):
            ne = list(e)
            nw = list(w)
            nw[coord] = base + j * pe
            ne[coord] += 1
            sub = dfs(tuple(ne), tuple(nw), depth + 1)
            if sub is None:
                return None
            children.append(sub)
        return BranchNode(coord, children)

    tree = dfs((0,) * n, (0,) * n, 0)
    used = max_nodes - budget[0]
    return tree, used


def verify_tree_py(n: int, p: int, target: int, tree: LiftTree) -> bool:
    """Independent Python verification matching Lean's checkLiftTree."""
    def rec(e: tuple[int, ...], w: tuple[int, ...], t: LiftTree) -> bool:
        if isinstance(t, DvdLeaf):
            return sum(padic_val_mod(p, e[i], w[i], target) for i in range(n)) >= target
        if isinstance(t, NonPrimLeaf):
            return all(e[i] >= 1 and w[i] % p == 0 for i in range(n))
        if isinstance(t, WitnessLeaf):
            return check_witness(n, p, t.E, t.T, e, w)
        if isinstance(t, WShiftLeaf):
            return check_wshift(n, p, t.E, e, w)
        if isinstance(t, BranchNode):
            if len(t.children) != p or not (0 <= t.coord < n):
                return False
            pe = p ** e[t.coord]
            base = w[t.coord] % pe
            for j, ch in enumerate(t.children):
                ne = list(e)
                nw = list(w)
                nw[t.coord] = base + j * pe
                ne[t.coord] += 1
                if not rec(tuple(ne), tuple(nw), ch):
                    return False
            return True
        return False

    return rec((0,) * n, (0,) * n, tree)


def find_adversary(n: int, p: int, e_target: int, E_max: int, seed: int = 42) -> Optional[Tuple[list[int], int, int]]:
    """Find an explicit tuple (p^{e_target-1}, r_1, ..., r_{n-1}) mod p^{E_max}
    that has val_p = e_target - 1, gcd(r_i, p) = 1 for i >= 1, and ZERO grid
    witnesses at every modulus p^1, ..., p^{E_max}."""
    rng = random.Random(seed)
    v0 = p ** (e_target - 1)
    M_max = p ** E_max
    # Collect all good T across E = e_target..E_max (for E < e_target, v0 % p^E == 0 so 0 good T)
    good_pairs = []
    for E in range(e_target, E_max + 1):
        M = p ** E
        for T in range(1, M // 2 + 1):
            # v0 is fixed as p^{e_target-1} mod p^{E_max}
            rem0 = (T * v0) % M
            if (n + 1) * min(rem0, M - rem0) >= M:
                good_pairs.append((M, T))
    if not good_pairs:
        return ([v0] + [1] * (n - 1), 0, 0)

    cands = [x for x in range(1, M_max) if x % p != 0]
    masks = {}
    for x in cands:
        m = 0
        for idx, (M, T) in enumerate(good_pairs):
            rem = (T * x) % M
            if (n + 1) * min(rem, M - rem) < M:
                m |= (1 << idx)
        masks[x] = m

    tot = len(good_pairs)
    best_cov = 0
    for _ in range(40):
        cur = rng.sample(cands, n - 1)
        for _ in range(4000):
            cov = 0
            for x in cur:
                cov |= masks[x]
            bc = bin(cov).count("1")
            if bc > best_cov:
                best_cov = bc
            if bc == tot:
                tup = [v0] + cur
                # Verify independently
                for E in range(1, E_max + 1):
                    M = p ** E
                    for T in range(1, M):
                        if all((n + 1) * min((T * x) % M, M - (T * x) % M) >= M for x in tup):
                            raise AssertionError("Unexpected witness found")
                return tup, tot, tot
            idx = rng.randrange(n - 1)
            old = cur[idx]
            cur[idx] = rng.choice(cands)
            ncov = 0
            for x in cur:
                ncov |= masks[x]
            if bin(ncov).count("1") < bc:
                cur[idx] = old
    return None


def find_mixed_adversary(
    n: int,
    p: int,
    e_target: int,
    M: int,
    seed: int = 42,
    trials: int = 60,
    steps: int = 4000,
) -> Tuple[Optional[list[int]], int, int]:
    """Find an explicit primitive tuple (v_0, r_1, ..., r_{n-1}) mod M with
    val_p(v_0) = e_target - 1, gcd(v, M) = 1, p ∤ r_i for i >= 1, ZERO grid
    witnesses T in 1..M-1 (covering all divisors d | M), and ZERO WShift
    witnesses at any divisor d | M."""
    q_rem = M
    while q_rem % p == 0:
        q_rem //= p
    v0 = (p ** (e_target - 1)) * q_rem
    divs = [d for d in range(2, M + 1) if M % d == 0]
    cands = [x for x in range(1, M) if x % p != 0]

    def has_any_wshift(tup: list[int]) -> bool:
        for d in divs:
            if any(x % d == 0 for x in tup) and any(x % d != 0 for x in tup):
                if sum(single_wshift_cost(n, d, x) for x in tup) < d:
                    return True
        return False

    good_pairs = []
    for T in range(1, M // 2 + 1):
        rem0 = (T * v0) % M
        if (n + 1) * min(rem0, M - rem0) >= M:
            good_pairs.append(T)
    if not good_pairs:
        tup = [v0] + [1] * (n - 1)
        if not has_any_wshift(tup):
            return tup, 0, 0
        return None, 0, 0

    masks = {}
    for x in cands:
        m = 0
        for idx, T in enumerate(good_pairs):
            rem = (T * x) % M
            if (n + 1) * min(rem, M - rem) < M:
                m |= 1 << idx
        masks[x] = m

    tot = len(good_pairs)
    rng = random.Random(seed)
    best_cov = 0
    for _ in range(trials):
        cur = [1] + [rng.choice(cands) for _ in range(n - 2)]
        for _ in range(steps):
            cov = 0
            for x in cur:
                cov |= masks[x]
            bc = bin(cov).count("1")
            tup = [v0] + cur
            if bc > best_cov and not has_any_wshift(tup):
                best_cov = bc
            if bc == tot and not has_any_wshift(tup):
                for T in range(1, M):
                    if all((n + 1) * min((T * x) % M, M - (T * x) % M) >= M for x in tup):
                        raise AssertionError(f"Unexpected mixed witness T={T} mod {M}")
                if math.gcd(*tup, M) != 1:
                    raise AssertionError("Mixed adversary not primitive")
                return tup, tot, tot
            idx = rng.randrange(1, n - 1)
            old = cur[idx]
            cur[idx] = rng.choice(cands)
            ncov = 0
            for x in cur:
                ncov |= masks[x]
            nbc = bin(ncov).count("1")
            if nbc < bc or (nbc == tot and has_any_wshift([v0] + cur)):
                cur[idx] = old
    return None, best_cov, tot


def probe_mixed_obstructions() -> None:
    """Test mixed-modulus LiftTree obstructions (2^5@96/192, 3^3@54/108, 5^2@150) across n=6..20."""
    print("=== Mixed-modulus LiftTree obstructions (n = 6..20, k = 7..21) ===")
    cases = [
        ("2^5", 2, 5, 96),
        ("2^5", 2, 5, 192),
        ("3^3", 3, 3, 54),
        ("3^3", 3, 3, 108),
        ("5^2", 5, 2, 150),
    ]
    blocked_12_20 = True
    for label, p, e_t, M in cases:
        print(f"\n--- {label} (p^{e_t}={p**e_t}) @ M={M} ---")
        for n in range(6, 21):
            tup, cov, tot = find_mixed_adversary(n, p, e_t, M)
            if tup is not None:
                print(f"  n={n:2d} (k={n+1:2d}): BLOCKED ({cov}/{tot} good T) ex mod {M} = {tup[:6]}...")
            else:
                if n >= 12:
                    blocked_12_20 = False
                print(f"  n={n:2d} (k={n+1:2d}): WITNESS SURVIVES (best cov {cov}/{tot})")
    print(f"\nSummary: n=12..20 100% blocked across 2^5, 3^3, 5^2 mixed moduli: {blocked_12_20}")


def base_lcm(n: int) -> int:
    res = 1
    for j in range(2, n + 2):
        res = math.lcm(res, j)
    return res


def probe_task(args: Tuple[int, int, int, int, int]) -> Tuple[int, int, int, Optional[int], float]:
    n, p, a, max_nodes, max_E = args
    t0 = time.time()
    tree, _ = search_lift_tree(n, p, a, max_nodes=max_nodes, max_E=max_E)
    dt = time.time() - t0
    if tree is not None:
        assert verify_tree_py(n, p, a, tree)
        return (n, p, a, tree.size(), dt)
    return (n, p, a, None, dt)


def main() -> None:
    parser = argparse.ArgumentParser(description="Search LiftTree certificates and forced-divisor obstructions.")
    parser.add_argument("--workers", type=int, default=4, help="Max worker processes (<= 4)")
    parser.add_argument("--emit-lean", action="store_true", help="Print Lean definitions for verified compact trees")
    parser.add_argument("--mixed", action="store_true", help="Probe mixed-modulus LiftTree obstructions (Silver #3)")
    args = parser.parse_args()
    if args.mixed:
        probe_mixed_obstructions()
        return
    workers = min(max(1, args.workers), 4)

    print("=== 1. Forced-divisor benchmarks (k = 17..21, n = 16..20) ===")
    for n in range(16, 21):
        bl = base_lcm(n)
        # Silver-style targets: (2^7, 3^4) for n=16, (2^8, 3^4) for n=17, (2^8/2^9, 3^4/3^5) for n=18..20
        targets = [(7, 4, 1), (8, 4, 1)]
        if n >= 18:
            targets.append((9, 5, 2))
        print(f"k={n+1} (n={n}): baseLcm = {bl} (ln = {math.log(bl):.4f})")
        for a, b, c in targets:
            D = math.lcm(bl, (2 ** a) * (3 ** b) * (5 ** c))
            boost = math.log(D) - math.log(bl)
            print(f"  target 2^{a} * 3^{b} * 5^{c}: D = {D}, ln D = {math.log(D):.4f}, delta_ln = +{boost:.4f}")

    print("\n=== 2. Compact LiftTree search (bounded nodes <= 4000, workers <= 4) ===")
    jobs = [
        (2, 2, 1, 500, 4),
        (2, 3, 4, 1000, 5),
        (3, 2, 3, 1000, 5),   # 2^3 = 8 > 4 = n+1
        (4, 2, 2, 500, 4),
        (8, 2, 3, 1000, 5),
        (16, 2, 2, 1000, 4),
        (16, 2, 3, 3000, 5),
        (17, 2, 2, 1000, 4),
        (17, 2, 3, 3000, 5),
        (18, 2, 2, 1000, 4),
        (18, 2, 3, 3500, 5),
        (19, 2, 2, 1000, 4),
        (19, 2, 3, 4000, 5),
        (20, 2, 2, 1000, 4),
        (20, 2, 3, 4500, 5),
    ]
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for n, p, a, sz, dt in ex.map(probe_task, jobs):
            status = f"{sz} nodes" if sz is not None else "exceeded budget"
            print(f"  n={n:2d} (k={n+1:2d}), {p}^{a}: {status} ({dt:.2f}s)")

    print("\n=== 3. Obstruction witnesses for q^e > n + 1 at n = 16..20 ===")
    for n in range(16, 21):
        for p, e_t, E_max in [(2, 5, 8), (3, 3, 4), (5, 2, 3)]:
            adv = find_adversary(n, p, e_t, E_max)
            if adv is not None:
                tup, cov, tot = adv
                print(
                    f"  n={n} (k={n+1}), {p}^{e_t}={p**e_t}: blocked {cov}/{tot} good T up to M={p**E_max}; "
                    f"example v mod {p**E_max} = {tup[:6]}..."
                )
            else:
                print(f"  n={n} (k={n+1}), {p}^{e_t}: no adversary found up to M={p**E_max}")

    if args.emit_lean:
        print("\n=== Lean LiftTree snippets ===")
        for n, p, a, max_E in [(2, 2, 1, 3), (3, 2, 3, 4), (4, 2, 2, 3), (8, 2, 3, 4), (16, 2, 2, 3)]:
            tree, _ = search_lift_tree(n, p, a, max_nodes=4000, max_E=max_E)
            if tree is not None:
                print(f"-- n={n}, {p}^{a}, nodes={tree.size()}")
                print(f"def liftTree_n{n}_{p}_{a} : LiftTree {n} :=\n{tree.to_lean()}\n")


if __name__ == "__main__":
    main()
