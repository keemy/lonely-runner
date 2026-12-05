#!/usr/bin/env python3
"""Dyadic ladder analysis on floor survivor dumps (`ideas/floor/*.txt`).

Compares:
1. Survivor census (tight orbit, u* variant at k=20, dyadic ladders, |D_ell_wits|).
2. Exact Z_d bad-set union covering (d in {2, 4, 8, 16, 32}) vs Toner's S_d:
   - On dumped survivors themselves (D_d-witness counts, sum|B_i|, |union B_i|).
   - On random lifts (x2, x3, x5): how much exact Z_d union covering catches that S_d misses.
3. Exact branch-and-bound lift survival (x2, x3, x5 with W + few_except) on actual
   ladder vectors from k=20 (p in {101, 127, 151, 211}) and k=21 (p in {127, 211}).
"""
from __future__ import annotations

import math
import random
import time
from collections import Counter, defaultdict
from typing import Dict, List, Optional, Sequence, Tuple


U19_BASE = list(range(1, 18)) + [19, 36]


def val2(x: int) -> int:
    if x == 0:
        return 99
    return (x & -x).bit_length() - 1


def gap_holds(n: int, t: int, q: int, v: int) -> bool:
    r = (t * v) % q
    return (n + 1) * min(r, q - r) >= q


def few_except_max_e(n: int, d: int) -> int:
    factor = (2 * d - 1) // (n + 1) + 1
    return min(n - 1, (d - 1) // factor)


def w_cost(K: int, d: int, g: int) -> int:
    dg = d // g
    return g * ((2 * dg - 1) // K + 1)


def has_W(v: Sequence[int], n: int, ell: int) -> int:
    K = n + 1
    for d in range(2, ell + 1):
        if ell % d != 0:
            continue
        E = [x for x in v if x % d != 0]
        if len(E) == n:
            continue
        S = sum(w_cost(K, d, math.gcd(x, d)) for x in E)
        if S < d:
            return d
    return 0


def is_orbit_of_base(v: Sequence[int], p: int, base: Sequence[int]) -> bool:
    n = len(base)
    if len(v) != n:
        return False
    target = sorted(min(x % p, p - (x % p)) for x in base)
    r = [x % p for x in v]
    for s in range(1, p):
        scaled = sorted(min((s * x) % p, p - ((s * x) % p)) for x in r)
        if scaled == target:
            return True
    return False


def is_ladder(v: Sequence[int]) -> bool:
    v2s = sorted(min(99, val2(x)) for x in v)
    return v2s[:4] == [0, 0, 1, 2]


def exact_zd_cover_catches(v: Sequence[int], n: int, p: int, ell: int) -> int:
    q = ell * p
    for d in range(2, ell + 1):
        if ell % d != 0:
            continue
        m = q // d
        D = [x for x in v if x % d == 0]
        E = [x for x in v if x % d != 0]
        if not D:
            continue
        for a in range(m):
            if all(gap_holds(n, a, m, x) for x in D):
                un = set()
                for x in E:
                    for s in range(d):
                        if not gap_holds(n, a * d + s * m, q, x):
                            un.add(s)
                    if len(un) == d:
                        break
                if len(un) < d:
                    return d
    return 0


def load_dumps(paths: Sequence[str]) -> Dict[Tuple[int, int, int], List[List[int]]]:
    groups: Dict[Tuple[int, int, int], List[List[int]]] = defaultdict(list)
    for fn in paths:
        with open(fn) as f:
            for line in f:
                ps = line.split()
                if len(ps) != 4:
                    continue
                n, p, ell = int(ps[0]), int(ps[1]), int(ps[2])
                groups[(n, p, ell)].append([int(x) for x in ps[3].split(",")])
    return groups


def check_x2_lift(v: Sequence[int], n: int, p: int, ell: int, node_limit: int = 5000):
    q = ell * p
    q2 = 2 * q
    rules = {}
    for T in range(1, q2, 2):
        masks = []
        ok = True
        nf = 0
        for x in v:
            m = 0
            if gap_holds(n, T, q2, x):
                m |= 1
            if gap_holds(n, T, q2, x + q):
                m |= 2
            if m == 0:
                ok = False
                break
            if m != 3:
                nf += 1
            masks.append(m)
        if ok:
            k = tuple(masks)
            if k not in rules:
                rules[k] = (nf, k)
    rl = sorted(rules.values(), key=lambda x: x[0])
    nodes = [0]

    def dfs(allowed: Tuple[int, ...], compat: List[Tuple[int, Tuple[int, ...]]]):
        nodes[0] += 1
        if nodes[0] > node_limit:
            return None
        for _, gm in compat:
            if all((allowed[i] & ~gm[i]) == 0 for i in range(n)):
                return True
        if not compat:
            return allowed
        best_gm = compat[0][1]
        best_fc = n + 1
        for _, gm in compat[:120]:
            fc = sum(1 for i in range(n) if (allowed[i] & ~gm[i]) != 0)
            if fc < best_fc:
                best_fc = fc
                best_gm = gm
                if fc <= 1:
                    break
        c = next(i for i in range(n) if (allowed[i] & ~best_gm[i]) != 0)
        mg = allowed[c] & best_gm[c]
        mb = allowed[c] & ~best_gm[c]
        r = dfs(
            tuple(mb if i == c else allowed[i] for i in range(n)),
            [(nf, gm) for nf, gm in compat if (mb & gm[c]) != 0],
        )
        if r is not True:
            return r
        return dfs(
            tuple(mg if i == c else allowed[i] for i in range(n)),
            [(nf, gm) for nf, gm in compat if (mg & gm[c]) != 0],
        )

    return dfs((3,) * n, rl), nodes[0]


def build_crt_rules(v: Sequence[int], n: int, q: int, c: int):
    K = n + 1
    cq = c * q
    full = (1 << c) - 1
    rules = {}
    for r in range(q):
        for s in range(1, c):
            masks = []
            ok = True
            nf = 0
            for x in v:
                base = (r * x) % q
                m = 0
                for u in range(c):
                    num = (base * c + u * s * q) % cq
                    if K * min(num, cq - num) >= cq:
                        m |= 1 << u
                if m == 0:
                    ok = False
                    break
                if m != full:
                    nf += 1
                masks.append(m)
            if ok:
                k = tuple(masks)
                if k not in rules:
                    rules[k] = (nf, k)
    return sorted(rules.values(), key=lambda x: x[0])


def is_w_or_few_killed(v: Sequence[int], n: int, ell: int, c: int, allowed: Tuple[int, ...]) -> bool:
    K = n + 1
    if sum(1 for a in allowed if a != 1) <= few_except_max_e(n, c):
        return True
    divs2 = [d2 for d2 in range(1, ell + 1) if ell % d2 == 0]
    for d2 in divs2:
        d = c * d2
        if not any(v[i] % d2 == 0 and allowed[i] == 1 for i in range(n)):
            continue
        max_S = 0
        for i in range(n):
            g0 = math.gcd(v[i], d2)
            c0 = 0 if v[i] % d2 == 0 else w_cost(K, d, c * g0)
            c1 = w_cost(K, d, g0)
            if allowed[i] == 1:
                max_S += c0
            elif (allowed[i] & 1) == 0:
                max_S += c1
            else:
                max_S += max(c0, c1)
        if max_S < d:
            return True
    return False


def check_crt_lift_W(v: Sequence[int], n: int, p: int, ell: int, c: int, node_limit: int = 3000):
    q = ell * p
    rules = build_crt_rules(v, n, q, c)
    full = (1 << c) - 1
    nodes = [0]

    def dfs(allowed: Tuple[int, ...], compat: List[Tuple[int, Tuple[int, ...]]]):
        nodes[0] += 1
        if nodes[0] > node_limit:
            return None
        if is_w_or_few_killed(v, n, ell, c, allowed):
            return True
        for _, gm in compat:
            if all((allowed[i] & ~gm[i]) == 0 for i in range(n)):
                return True
        if not compat:
            return allowed
        best_gm = compat[0][1]
        best_score = (n + 1, 10**9)
        for _, gm in compat[:150]:
            fc = 0
            fb = 0
            for i in range(n):
                bad = allowed[i] & ~gm[i]
                if bad:
                    fc += 1
                    fb += bin(bad).count("1")
            if (fc, fb) < best_score:
                best_score = (fc, fb)
                best_gm = gm
                if fc <= 1:
                    break
        fail_coords = [i for i in range(n) if (allowed[i] & ~best_gm[i]) != 0]
        coord = min(
            fail_coords,
            key=lambda i: (
                bin(allowed[i] & ~best_gm[i]).count("1"),
                -bin(allowed[i] & best_gm[i]).count("1"),
            ),
        )
        m_good = allowed[coord] & best_gm[coord]
        m_bad = allowed[coord] & ~best_gm[coord]
        r = dfs(
            tuple(m_bad if i == coord else allowed[i] for i in range(n)),
            [(nf, gm) for nf, gm in compat if (m_bad & gm[coord]) != 0],
        )
        if r is not True:
            return r
        return dfs(
            tuple(m_good if i == coord else allowed[i] for i in range(n)),
            [(nf, gm) for nf, gm in compat if (m_good & gm[coord]) != 0],
        )

    return dfs((full,) * n, rules), nodes[0]


def main() -> None:
    files = [
        "ideas/floor/k20_l16.txt",
        "ideas/floor/k20_b.txt",
        "ideas/floor/k20_c.txt",
        "ideas/floor/k21_a.txt",
        "ideas/floor/k21_b.txt",
    ]
    groups = load_dumps(files)

    print("=== 1. Survivor Census & |D_ell_wits| ===")
    for (n, p, ell), vs in sorted(groups.items()):
        std_base = list(range(1, n + 1))
        tight_cnt = 0
        ustar_cnt = 0
        lad_cnt = 0
        dw_hist = Counter()
        # Deduplicate mod p for orbit check speed
        orbit_cache: Dict[Tuple[int, ...], Tuple[bool, bool]] = {}
        lads = []
        for v in vs:
            key = tuple(sorted(x % p for x in v))
            if key not in orbit_cache:
                is_t = is_orbit_of_base(v, p, std_base)
                is_u = (n == 19) and is_orbit_of_base(v, p, U19_BASE)
                orbit_cache[key] = (is_t, is_u)
            is_t, is_u = orbit_cache[key]
            if is_t:
                tight_cnt += 1
            elif is_u:
                ustar_cnt += 1
            if is_ladder(v):
                lad_cnt += 1
                lads.append(v)
        for v in lads[:200]:
            D = [x for x in v if x % ell == 0]
            w = sum(1 for a in range(p) if all(gap_holds(n, a, p, x) for x in D))
            dw_hist[w] += 1
        print(
            f"  (n={n}, p={p:3d}, ell={ell:2d}): total={len(vs):4d}, "
            f"tight={tight_cnt:2d}, u*={ustar_cnt:2d}, ladders={lad_cnt:4d}, "
            f"|D_ell_wits|(<=200)={dict(sorted(dw_hist.items()))}"
        )
        if ell in (32, 48) and lads:
            q16 = 16 * p
            projs16 = {tuple(sorted(x % q16 for x in v)) for v in lads}
            w16 = Counter()
            for m in projs16:
                d16 = [x for x in m if x % 16 == 0]
                w = sum(1 for a in range(p) if all(gap_holds(n, a, p, x) for x in d16))
                w16[w] += 1
            print(
                f"    -> mod-(16*p) ladder projections: {len(projs16)} distinct, "
                f"|D_16_wits|={dict(sorted(w16.items()))}"
            )

    print("\n=== 2. Exact Z_d Union Covering vs Toner's S_d (d in {2,4,8,16,32}) ===")
    rng = random.Random(123)
    for (n, p, ell), vs in sorted(groups.items()):
        lads = [v for v in vs if is_ladder(v)]
        if not lads:
            continue
        v0 = lads[0]
        q = ell * p
        print(f"  Sample (n={n}, p={p}, ell={ell}):")
        for d in (2, 4, 8, 16, 32):
            if ell % d != 0:
                continue
            m = q // d
            D = [x for x in v0 if x % d == 0]
            E = [x for x in v0 if x % d != 0]
            S_d = sum(w_cost(n + 1, d, math.gcd(x, d)) for x in E)
            d_wits = [a for a in range(m) if all(gap_holds(n, a, m, x) for x in D)]
            sums = []
            unions = []
            for a in d_wits[:10]:
                un = set()
                sm = 0
                for x in E:
                    bad = {s for s in range(d) if not gap_holds(n, a * d + s * m, q, x)}
                    sm += len(bad)
                    un |= bad
                sums.append(sm)
                unions.append(len(un))
            print(
                f"    d={d:2d}: |E|={len(E):2d}, S_d={S_d:2d}, |D_wits|={len(d_wits):3d}/{m}, "
                f"sum|B_i|={sums[:3]}, |union|={unions[:3]}"
            )
        # Compare W vs exact Z_d on 200 random lifts for x2, x3, x5
        for c in (2, 3, 5):
            if c != 2 and ell % c == 0:
                continue
            ell2 = ell * c
            q2 = ell2 * p
            w_hit = 0
            zd_hit = 0
            grid_hit = 0
            surv = 0
            N = 100
            for t in range(N):
                vb = lads[t % min(len(lads), 10)]
                vp = [x + q * rng.randrange(c) for x in vb]
                if has_W(vp, n, ell2):
                    w_hit += 1
                elif exact_zd_cover_catches(vp, n, p, ell2):
                    zd_hit += 1
                elif any(all(gap_holds(n, T, q2, x) for x in vp) for T in range(1, q2)):
                    grid_hit += 1
                else:
                    surv += 1
            print(
                f"    100 rand x{c} lifts (ell->{ell2}): "
                f"W_killed={w_hit}, exact_Zd_only={zd_hit}, other_grid={grid_hit}, surv={surv}"
            )

    print("\n=== 3. Exact Branch-and-Bound Lift Survival (x2, x3+W, x5+W) ===")
    for (n, p, ell), vs in sorted(groups.items()):
        seen = set()
        lads = []
        for v in vs:
            if is_ladder(v):
                tv = tuple(sorted(v))
                if tv not in seen:
                    seen.add(tv)
                    lads.append(v)
        if not lads:
            continue
        batch2 = lads[:50]
        k2 = s2 = u2 = mn2 = 0
        for v in batch2:
            r, nd = check_x2_lift(v, n, p, ell, node_limit=5000)
            mn2 = max(mn2, nd)
            if r is True:
                k2 += 1
            elif r is None:
                u2 += 1
            else:
                s2 += 1
        print(f"  (n={n}, p={p:3d}, ell={ell:2d}) x2 ({len(batch2)} distinct): killed={k2}, surv={s2}, unk={u2}, max_nodes={mn2}")
        batch_odd = lads[:5]
        for c in (3, 5):
            if ell % c == 0:
                continue
            kc = sc = uc = mnc = 0
            t0 = time.time()
            for v in batch_odd:
                r, nd = check_crt_lift_W(v, n, p, ell, c, node_limit=3000)
                mnc = max(mnc, nd)
                if r is True:
                    kc += 1
                elif r is None:
                    uc += 1
                else:
                    sc += 1
            print(
                f"    x{c}+W ({len(batch_odd)} distinct): killed={kc}, surv={sc}, unk={uc}, "
                f"max_nodes={mnc} ({time.time() - t0:.2f}s)"
            )


if __name__ == "__main__":
    main()
