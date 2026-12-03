#!/usr/bin/env python3
"""Compute certified H₀, Bernstein brackets, flag constants, log B bounds,
L₄ / Tier B numeric estimates, baseLcm, and greedy prime lists for
k = 20 (n = 19) and k = 21 (n = 20).

Run: python3 scripts/compute_h0_20_21.py
"""
from __future__ import annotations

import math
from fractions import Fraction
from math import comb, lcm

# ---------------------------------------------------------------------------
# Polynomials over ℚ (coeff lists, low degree first) — adapted from gen_h0_lean.py
# ---------------------------------------------------------------------------


def p_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i, x in enumerate(a):
        out[i] += x
    for i, x in enumerate(b):
        out[i] += x
    return out


def p_scale(a: list[Fraction], s: Fraction) -> list[Fraction]:
    return [s * x for x in a]


def p_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def p_eval(a: list[Fraction], x: Fraction | float) -> Fraction | float:
    s = 0.0 if isinstance(x, float) else Fraction(0)
    xp = 1.0 if isinstance(x, float) else Fraction(1)
    for c in a:
        s += (float(c) if isinstance(x, float) else c) * xp
        xp *= x
    return s


def p_shift(a: list[Fraction], delta: Fraction) -> list[Fraction]:
    out: list[Fraction] = [Fraction(0)] * len(a)
    for j, cj in enumerate(a):
        term = [Fraction(1)]
        y1 = [delta, Fraction(1)]
        for _ in range(j):
            term = p_mul(term, y1)
        out = p_add(out, p_scale(term, cj))
    return out


def solve(M: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    n = len(b)
    a = [row[:] + [b[i]] for i, row in enumerate(M)]
    for i in range(n):
        piv = i
        while piv < n and a[piv][i] == 0:
            piv += 1
        if piv == n:
            raise ZeroDivisionError("singular Bernstein conversion")
        a[i], a[piv] = a[piv], a[i]
        fac = a[i][i]
        for j in range(i, n + 1):
            a[i][j] /= fac
        for r in range(n):
            if r == i:
                continue
            f = a[r][i]
            if f == 0:
                continue
            for j in range(i, n + 1):
                a[r][j] -= f * a[i][j]
    return [a[i][n] for i in range(n)]


def bernstein_nonbinom(
    coeffs: list[Fraction], lo: Fraction, hi: Fraction, deg: int
) -> list[Fraction]:
    Delta = hi - lo
    assert Delta > 0
    P = list(coeffs) + [Fraction(0)] * (deg + 1 - len(coeffs))
    P = P[: deg + 1]
    shifted = p_shift(P, lo)
    shifted += [Fraction(0)] * (deg + 1 - len(shifted))
    shifted = shifted[: deg + 1]
    lhs = p_scale(shifted, Delta**deg)

    def col(k: int) -> list[Fraction]:
        c = [Fraction(0)] * (deg + 1)
        dk = deg - k
        for j in range(dk + 1):
            c[k + j] = Fraction(comb(dk, j)) * (Delta ** (dk - j)) * ((-1) ** j)
        return c

    A = [col(k) for k in range(deg + 1)]
    M = [[A[k][m] for k in range(deg + 1)] for m in range(deg + 1)]
    return solve(M, lhs)


def elevate(c: list[Fraction]) -> list[Fraction]:
    d = len(c) - 1
    out = [Fraction(0)] * (d + 2)
    for k in range(d + 2):
        if k <= d:
            out[k] += c[k]
        if 0 <= k - 1 <= d:
            out[k] += c[k - 1]
    return out


def all_nonneg(c: list[Fraction]) -> bool:
    return all(x >= 0 for x in c)


def all_nonpos(c: list[Fraction]) -> bool:
    return all(x <= 0 for x in c)


def elevate_until(c: list[Fraction], want_pos: bool, max_deg: int = 12) -> list[Fraction]:
    cur = c
    while True:
        ok = all_nonneg(cur) if want_pos else all_nonpos(cur)
        if ok or len(cur) - 1 >= max_deg:
            return cur
        cur = elevate(cur)


# ---------------------------------------------------------------------------
# Ellipsoid + C1 factors & fast Stern-Brocot bracket search
# ---------------------------------------------------------------------------


def shapeQ(x: Fraction) -> Fraction:
    return 1 + 2 * x - x * x


def Rfun(n: int, x: Fraction) -> Fraction:
    return Fraction(n * n) - 2 * n * x - x * x


def Lfun(n: int, x: Fraction) -> Fraction:
    return Fraction(n) - 2 * x


def mid_deriv_poly(A: int, B: int) -> list[Fraction]:
    return [Fraction(-B), Fraction(2 * (A - B)), Fraction(-(2 * A - B))]


def pair_deriv_poly(n: int, M: int, Ap: int, Bp: int, Cp_exp: int) -> list[Fraction]:
    one_minus = [Fraction(1), Fraction(-1)]
    xpoly = [Fraction(0), Fraction(1)]
    R = [Fraction(n * n), Fraction(-2 * n), Fraction(-1)]
    L = [Fraction(n), Fraction(-2)]
    Q = [Fraction(1), Fraction(2), Fraction(-1)]
    n_plus = [Fraction(n), Fraction(1)]
    t1 = p_scale(p_mul(p_mul(p_mul(one_minus, xpoly), R), L), Fraction(2 * Ap))
    t2 = p_scale(p_mul(p_mul(p_mul(n_plus, xpoly), Q), L), Fraction(-2 * M))
    t3 = p_scale(p_mul(p_mul(Q, R), L), Fraction(-Bp))
    t4 = p_scale(p_mul(p_mul(xpoly, Q), R), Fraction(2 * Cp_exp))
    return p_add(p_add(p_add(t1, t2), t3), t4)


def find_sign_change_roots(coeffs: list[Fraction], ngrid: int = 5000) -> list[float]:
    def ev(x: float) -> float:
        return float(p_eval(coeffs, x))

    roots: list[float] = []
    xs = [i / ngrid for i in range(1, ngrid)]
    for a, b in zip(xs, xs[1:]):
        va, vb = ev(a), ev(b)
        if va == 0.0:
            roots.append(a)
            continue
        if va * vb < 0:
            lo, hi = a, b
            for _ in range(80):
                mid = (lo + hi) / 2
                if ev(lo) * ev(mid) <= 0:
                    hi = mid
                else:
                    lo = mid
            roots.append((lo + hi) / 2)
    return roots


def quadratic_roots_mid(A: int, B: int) -> tuple[float, float]:
    a = 2 * A - B
    b = -2 * (A - B)
    c = B
    s = math.sqrt(b * b - 4 * a * c)
    r1 = (-b - s) / (2 * a)
    r2 = (-b + s) / (2 * a)
    return (min(r1, r2), max(r1, r2))


def stern_brocot_brackets(x: float, max_den: int = 1000) -> list[tuple[Fraction, Fraction]]:
    """Return nested rational brackets (lo, hi) around x up to denominator max_den."""
    lo_n, lo_d = 0, 1
    hi_n, hi_d = 1, 1
    xf = Fraction(x).limit_denominator(10**12)
    brackets: list[tuple[Fraction, Fraction]] = []
    while lo_d + hi_d <= max_den:
        med_n, med_d = lo_n + hi_n, lo_d + hi_d
        med = Fraction(med_n, med_d)
        if med < xf:
            lo_n, lo_d = med_n, med_d
        elif med > xf:
            hi_n, hi_d = med_n, med_d
        else:
            break
        if lo_n > 0 and hi_n <= hi_d:
            brackets.append((Fraction(lo_n, lo_d), Fraction(hi_n, hi_d)))
    return brackets


def mid_box(A: int, B: int, r1l: Fraction, r1h: Fraction, r2l: Fraction, r2h: Fraction) -> Fraction:
    b1 = shapeQ(r1l) ** A / (r1h**B)
    b2 = shapeQ(r2l) ** A / (r2h**B)
    at1 = Fraction(2) ** A
    return min(b1, b2, at1)


def pair_box(
    n: int, M: int, Ap: int, Bp: int, Cp_exp: int,
    z1l: Fraction, z1h: Fraction, z2l: Fraction, z2h: Fraction,
) -> Fraction:
    def box(a: Fraction, b: Fraction) -> Fraction:
        return (shapeQ(a) ** Ap * Rfun(n, b) ** M) / (b**Bp * Lfun(n, a) ** Cp_exp)

    b1 = box(z1l, z1h)
    b2 = box(z2l, z2h)
    at1 = (Fraction(2) ** Ap * Rfun(n, Fraction(1)) ** M) / (Lfun(n, Fraction(1)) ** Cp_exp)
    return min(b1, b2, at1)


def h0_from(n: int, K: int, p1: int, p2: int, pm: int, Cm: int, Cp: int) -> float:
    nK = n * K
    log_num = (
        nK * math.log(nK)
        + (nK - p1) * math.log(2)
        + (n - 3) * math.log(Cm)
        + math.log(Cp)
    )
    log_den = p1 * math.log(p1) + p2 * math.log(p2)
    if pm > 1:
        log_den += (n - 3) * pm * math.log(pm)
    return math.exp((log_num - log_den) / nK)


def check_hH_exact(n: int, K: int, p1: int, p2: int, pm: int, Cm: int, Cp: int, H0: int) -> bool:
    M = n * K
    lhs = (H0**M) * (p1**p1) * (p2**p2) * (pm ** ((n - 3) * pm))
    rhs = (M**M) * (2 ** (M - p1)) * (Cm ** (n - 3)) * Cp
    return lhs <= rhs


def continuous_h0_scan(n: int) -> tuple[float, tuple[int, int, int, int]]:
    """Optimize continuous weights (K, p1, p2, pm) for n using log-space evaluation."""
    def mid_log_inf(n_: int, K_: int, pm_: int) -> float:
        A = n_ * K_ - pm_
        B = 2 * K_ - 2 * pm_
        r1, r2 = quadratic_roots_mid(A, B)
        vals = [A * math.log(1 + 2 * x - x * x) - B * math.log(x) for x in (r1, r2, 1.0)]
        return min(vals)

    def pair_log_inf(n_: int, K_: int, p2_: int) -> float:
        M = n_ * K_
        Ap = M - p2_
        Bp = 4 * K_ - 2 * p2_
        Cp_exp = 2 * K_ * (n_ - 1)
        P = pair_deriv_poly(n_, M, Ap, Bp, Cp_exp)
        roots = [r for r in find_sign_change_roots(P, ngrid=2000) if 0.01 < r < 0.99]
        vals = []
        for x in roots + [1.0]:
            val = (
                Ap * math.log(1 + 2 * x - x * x)
                + M * math.log(n_ * n_ - 2 * n_ * x - x * x)
                - Bp * math.log(x)
                - Cp_exp * math.log(n_ - 2 * x)
            )
            vals.append(val)
        return min(vals)

    best_h0 = -1.0
    best_tuple = (0, 0, 0, 0)
    for K in range(8, 15):
        M = n * K
        for pm in range(1, min(3, K + 1)):
            log_cm = mid_log_inf(n, K, pm)
            for p2 in range(1, min(8, 2 * K + 1)):
                p1 = M - p2 - (n - 3) * pm
                if p1 <= 0:
                    continue
                log_cp = pair_log_inf(n, K, p2)
                log_num = (
                    M * math.log(M)
                    + (M - p1) * math.log(2)
                    + (n - 3) * log_cm
                    + log_cp
                )
                log_den = p1 * math.log(p1) + p2 * math.log(p2)
                if pm > 1:
                    log_den += (n - 3) * pm * math.log(pm)
                h0_est = math.exp((log_num - log_den) / M)
                if h0_est > best_h0:
                    best_h0 = h0_est
                    best_tuple = (K, p1, p2, pm)
    return best_h0, best_tuple


def _try_mid(Q, r1l, r1h, r2l, r2h, A, B):
    if not (0 < r1l < r1h <= r2l < r2h <= 1):
        return None
    try:
        c1 = bernstein_nonbinom(Q, Fraction(0), r1l, 2)
        c2 = bernstein_nonbinom(Q, r1h, r2l, 2)
        c3 = bernstein_nonbinom(Q, r2h, Fraction(1), 2)
    except Exception:
        return None
    e1 = elevate_until(c1, want_pos=False)
    e2 = elevate_until(c2, want_pos=True)
    e3 = elevate_until(c3, want_pos=False)
    if all_nonpos(e1) and all_nonneg(e2) and all_nonpos(e3):
        box = mid_box(A, B, r1l, r1h, r2l, r2h)
        return box, (r1l, r1h, r2l, r2h, [e1, e2, e3])
    return None


def search_mid_brackets(A: int, B: int, max_den_hi: int = 1000):
    root1, root2 = quadratic_roots_mid(A, B)
    Q = mid_deriv_poly(A, B)
    b1s = stern_brocot_brackets(root1, max_den_hi)[-10:]
    b2s = stern_brocot_brackets(root2, max_den_hi)[-10:]
    best = None
    best_box = Fraction(-1)
    for r1l, r1h in b1s:
        for r2l, r2h in b2s:
            got = _try_mid(Q, r1l, r1h, r2l, r2h, A, B)
            if got and got[0] > best_box:
                best_box, best = got
    if best is None:
        raise RuntimeError(f"no mid brackets for A={A} B={B}")
    return best


def _try_pair(P, z1l, z1h, z2l, z2h, n, M, Ap, Bp, Cp_exp, native_deg):
    if not (0 < z1l < z1h <= z2l < z2h <= 1):
        return None
    try:
        c1 = bernstein_nonbinom(P, Fraction(0), z1l, native_deg)
        c2 = bernstein_nonbinom(P, z1h, z2l, native_deg)
        c3 = bernstein_nonbinom(P, z2h, Fraction(1), native_deg)
    except Exception:
        return None
    e1 = elevate_until(c1, want_pos=False, max_deg=10)
    e2 = elevate_until(c2, want_pos=True, max_deg=10)
    e3 = elevate_until(c3, want_pos=False, max_deg=10)
    if all_nonpos(e1) and all_nonneg(e2) and all_nonpos(e3):
        box = pair_box(n, M, Ap, Bp, Cp_exp, z1l, z1h, z2l, z2h)
        return box, (z1l, z1h, z2l, z2h, [e1, e2, e3])
    return None


def search_pair_brackets(n: int, M: int, Ap: int, Bp: int, Cp_exp: int, max_den_hi: int = 1000):
    P = pair_deriv_poly(n, M, Ap, Bp, Cp_exp)
    roots = find_sign_change_roots(P)
    interior = [r for r in roots if 0.02 < r < 0.98]
    if len(interior) < 2:
        raise RuntimeError(f"pairDerivPoly n={n} roots {roots}")
    root1, root2 = interior[0], interior[-1]
    native_deg = max(len(P) - 1, 5)
    b1s = stern_brocot_brackets(root1, max_den_hi)[-10:]
    b2s = stern_brocot_brackets(root2, max_den_hi)[-10:]
    best = None
    best_box = Fraction(-1)
    for z1l, z1h in b1s:
        for z2l, z2h in b2s:
            got = _try_pair(P, z1l, z1h, z2l, z2h, n, M, Ap, Bp, Cp_exp, native_deg)
            if got and got[0] > best_box:
                best_box, best = got
    if best is None:
        raise RuntimeError(f"no pair brackets for n={n}")
    return best


# ---------------------------------------------------------------------------
# Flag constants, log B, baseLcm, greedy primes
# ---------------------------------------------------------------------------


def flagB(n: int, r: int) -> Fraction:
    if r == 0:
        return Fraction(0)
    return (Fraction(2 * r) / (Fraction(n + 1) * Fraction(n + 1 - r))) ** 2


def flagC(n: int, r: int) -> Fraction:
    return flagB(n, r + 1) - flagB(n, r)


def flagCDual(n: int, r: int) -> Fraction:
    if r == n - 2:
        return Fraction(1, 3)
    if r == n - 3:
        return flagB(n, n - 1) - Fraction(1, 3) - flagB(n, n - 3)
    return flagC(n, r)


def flagK(n: int) -> Fraction:
    p = Fraction(1)
    for r in range(n - 1):
        p *= flagC(n, r)
    return p


def flagKDual(n: int) -> Fraction:
    p = Fraction(1)
    for r in range(n - 1):
        p *= flagCDual(n, r)
    return p


def logB_exact_float(n: int, H0: int, Kval: Fraction) -> float:
    num, den = Kval.numerator, Kval.denominator
    return -0.5 * n * (math.log(H0) + math.log(num) - math.log(den))


def lcm_range(lo: int, hi: int) -> int:
    x = 1
    for i in range(lo, hi + 1):
        x = lcm(x, i)
    return x


def primes_upto(limit: int) -> list[int]:
    s = [True] * (limit + 1)
    s[0] = s[1] = False
    for i in range(2, int(limit**0.5) + 1):
        if s[i]:
            for j in range(i * i, limit + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


PRIMES = primes_upto(50000)


def greedy_primes_exact(n: int, H0: int, Kval: Fraction, base_lcm: int) -> tuple[list[int], int]:
    """Exact rational threshold: 1 <= D^2 * (H0 * Kval)^n."""
    c_num = (H0 * Kval.numerator) ** n
    c_den = Kval.denominator**n
    D = base_lcm
    chosen: list[int] = []
    for p in PRIMES:
        if p <= n + 1:
            continue
        chosen.append(p)
        D *= p
        if D * D * c_num >= c_den:
            return chosen, D
    raise RuntimeError("not enough primes")


def greedy_primes_logB(n: int, logB: float, base_lcm: int) -> list[int]:
    acc = math.log(base_lcm)
    chosen: list[int] = []
    for p in PRIMES:
        if p <= n + 1:
            continue
        chosen.append(p)
        acc += math.log(p)
        if acc >= logB:
            return chosen
    raise RuntimeError("not enough primes")


def lean_r(x: Fraction) -> str:
    if x.denominator == 1:
        return f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"


def lean_q_lit(x: Fraction) -> str:
    if x.denominator == 1:
        return f"{x.numerator}"
    return f"({x.numerator} / {x.denominator})"


def pos_form(coeffs: list[Fraction]) -> list[Fraction]:
    if all_nonpos(coeffs) and not all_nonneg(coeffs):
        return [-c for c in coeffs]
    return coeffs


def bernstein_sum(coeffs: list[Fraction], lo: Fraction, hi: Fraction, x_is_left_zero: bool) -> str:
    d = len(coeffs) - 1
    parts = []
    for k, c in enumerate(coeffs):
        if c == 0:
            continue
        left_pow = d - k
        right_pow = k
        pieces = [lean_r(c)]
        if x_is_left_zero:
            if right_pow == 1:
                pieces.append("x")
            elif right_pow > 1:
                pieces.append(f"x ^ {right_pow}")
        else:
            if right_pow == 1:
                pieces.append(f"(x - {lean_r(lo)})")
            elif right_pow > 1:
                pieces.append(f"(x - {lean_r(lo)}) ^ {right_pow}")
        if left_pow == 1:
            pieces.append(f"({lean_r(hi)} - x)")
        elif left_pow > 1:
            pieces.append(f"({lean_r(hi)} - x) ^ {left_pow}")
        parts.append(" * ".join(pieces))
    return " +\n              ".join(parts)


def mid_sign_block(A: int, B: int, lo: Fraction, hi: Fraction, coeffs: list[Fraction], kind: str) -> str:
    d = len(coeffs) - 1
    form = pos_form(coeffs)
    x_left_zero = kind == "neg_left"
    lo_print = Fraction(0) if x_left_zero else lo
    ssum = bernstein_sum(form, lo_print, hi, x_is_left_zero=x_left_zero)
    Q = (
        f"(-(2 * ({A} : ℝ) - ({B} : ℝ)) * x ^ 2 + "
        f"2 * (({A} : ℝ) - ({B} : ℝ)) * x - ({B} : ℝ))"
    )
    if kind == "neg_left":
        return f"""      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ {lean_r(hi)} - x := by linarith
        have hpos : (0 : ℝ) < {lean_r(hi)} ^ {d} := by norm_num
        suffices h : {lean_r(hi)} ^ {d} *
            {Q} ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : {lean_r(hi)} ^ {d} *
            {Q} =
            -({ssum}) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ {ssum} by positivity])"""
    if kind == "pos_mid":
        return f"""      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - {lean_r(lo)} := by linarith
        have hb : 0 ≤ {lean_r(hi)} - x := by linarith
        have hpos : (0 : ℝ) < ({lean_r(hi)} - {lean_r(lo)}) ^ {d} := by norm_num
        suffices h : 0 ≤ ({lean_r(hi)} - {lean_r(lo)}) ^ {d} *
            {Q} by
          simpa using nonneg_of_mul_nonneg_right h hpos
        have hid : ({lean_r(hi)} - {lean_r(lo)}) ^ {d} *
            {Q} =
            {ssum} := by ring
        rw [hid]; positivity)"""
    return f"""      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - {lean_r(lo)} := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - {lean_r(lo)}) ^ {d} := by norm_num
        suffices h : ((1 : ℝ) - {lean_r(lo)}) ^ {d} *
            {Q} ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - {lean_r(lo)}) ^ {d} *
            {Q} =
            -({ssum}) := by ring
        rw [hid]; linarith [show (0 : ℝ) ≤ {ssum} by positivity])"""


def pair_sign_block(
    n: int, M: int, Ap: int, Bp: int, Cp_exp: int,
    lo: Fraction, hi: Fraction, coeffs: list[Fraction], kind: str,
) -> str:
    d = len(coeffs) - 1
    form = pos_form(coeffs)
    x_left_zero = kind == "neg_left"
    lo_print = Fraction(0) if x_left_zero else lo
    ssum = bernstein_sum(form, lo_print, hi, x_is_left_zero=x_left_zero)
    poly = f"pairDerivPoly {n} {M} {Ap} {Bp} {Cp_exp} x"
    if kind == "neg_left":
        return f"""      (fun x hx0 hx1 => by
        have ha : 0 ≤ x := le_of_lt hx0
        have hb : 0 ≤ {lean_r(hi)} - x := by linarith
        have hpos : (0 : ℝ) < {lean_r(hi)} ^ {d} := by norm_num
        suffices h : {lean_r(hi)} ^ {d} * {poly} ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : {lean_r(hi)} ^ {d} * {poly} =
            -({ssum}) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ {ssum} by positivity])"""
    if kind == "pos_mid":
        return f"""      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - {lean_r(lo)} := by linarith
        have hb : 0 ≤ {lean_r(hi)} - x := by linarith
        have hpos : (0 : ℝ) < ({lean_r(hi)} - {lean_r(lo)}) ^ {d} := by norm_num
        suffices h : 0 ≤ ({lean_r(hi)} - {lean_r(lo)}) ^ {d} * {poly} from
          nonneg_of_mul_nonneg_right h hpos
        have hid : ({lean_r(hi)} - {lean_r(lo)}) ^ {d} * {poly} =
            {ssum} := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; positivity)"""
    return f"""      (fun x hx0 hx1 => by
        have ha : 0 ≤ x - {lean_r(lo)} := by linarith
        have hb : 0 ≤ (1 : ℝ) - x := by linarith
        have hpos : (0 : ℝ) < ((1 : ℝ) - {lean_r(lo)}) ^ {d} := by norm_num
        suffices h : ((1 : ℝ) - {lean_r(lo)}) ^ {d} * {poly} ≤ 0 from
          nonpos_of_mul_nonpos_right h hpos
        have hid : ((1 : ℝ) - {lean_r(lo)}) ^ {d} * {poly} =
            -({ssum}) := by
          unfold pairDerivPoly shapeQ; push_cast; ring
        rw [hid]; linarith [show (0 : ℝ) ≤ {ssum} by positivity])"""


def wrap_list(xs: list[int], indent: str = "  ") -> str:
    lines = []
    acc = indent + "["
    for i, p in enumerate(xs):
        piece = str(p) + ("]" if i == len(xs) - 1 else ", ")
        if len(acc) + len(piece) > 90 and acc != indent + "[":
            lines.append(acc)
            acc = indent + "  " + piece
        else:
            acc += piece
    lines.append(acc)
    return "\n".join(lines)


def wrap_mul(xs: list[int], first: int, indent: str = "  ") -> str:
    parts = [str(first)] + [str(p) for p in xs]
    lines = []
    acc = indent
    for i, p in enumerate(parts):
        piece = p if i == 0 else " * " + p
        if len(acc) + len(piece) > 88 and i > 0:
            lines.append(acc + " *")
            acc = indent + "  " + p
        else:
            acc += piece
    lines.append(acc)
    return "\n".join(lines)


def emit_lean_file(certs: dict[int, dict]) -> str:
    word = {19: "nineteen", 20: "twenty"}
    cap = {19: "Nineteen", 20: "Twenty"}
    sections = []
    sections.append('''module

public import LonelyRunner.Sieve.ExtAssembly
public import LonelyRunner.Sieve.ProductBoundExt
public import LonelyRunner.Sieve.ProductBoundExtHigh
public import LonelyRunner.Sieve.ZonotopeAssembly
public import LonelyRunner.Sieve.ZonotopeL4

@[expose] public section

/-!
# Speed-Product Bounds & Thresholds for `k = 20, 21` (`n = 19, 20`)

Extends the certified speed-adapted ellipsoid + `C1` bounds (`ProductBoundExtHigh`,
`ExtAssemblyHigh`) and unconditional `DualCap + 2D HKZ Voronoi` bounds (`ZonotopeAssembly`)
to `k = 20` (`n = 19`, `H₀ = 1971`) and `k = 21` (`n = 20`, `H₀ = 2217`) without modifying
any existing `.lean` file.

`flagC_ratio_le_21` (`ProductBoundExt`), `ellipsoid_speed_product_bound_dual_v2` and
`weighted_flag_bound_dual_v2_six_to_twentyone` (`ZonotopeL4`) already cover `n ≤ 21`.
All numerical certificates (`pair_hbox_of_nat`, `pair_hat1_of_nat`, `extSieveLcm_*`,
`flag_ellipsoid_threshold_*`, `flag_dual_v2_threshold_*`) use pure kernel `decide`
(zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

namespace LonelyRunner

open scoped BigOperators

/-! ### Section 1: `baseLcm` Evaluations & Pure-Kernel `flagKQP` Helper -/

theorem baseLcm_nineteen : baseLcm 19 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 20 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

theorem baseLcm_twenty : baseLcm 20 = 232792560 := by
  unfold baseLcm
  have hset : Finset.Icc 2 21 =
      {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} := by
    ext x; simp [Finset.mem_Icc]; omega
  rw [hset]; decide

/-- Exact reduced `QPair` value of `flagK n = ∏ r : Fin (n - 1), flagC n r.1`. -/
def flagKQP (n : ℕ) : QPair :=
  let rec go (k : ℕ) (acc : QPair) : QPair :=
    match k with
    | 0 => acc
    | m + 1 => go m (QPair.reduce (QPair.mul acc (QPair.flagCQP n m)))
  go (n - 1) (QPair.ofNat 1)

theorem flagKQP_go_valid {n : ℕ} (k : ℕ) (hk : k ≤ n - 1) (hn : 1 ≤ n)
    {acc : QPair} (hacc : acc.valid) :
    (flagKQP.go n k acc).valid := by
  induction k generalizing acc with
  | zero => exact hacc
  | succ m ih =>
    unfold flagKQP.go
    exact ih (by omega) (QPair.reduce_valid (QPair.mul_valid hacc (QPair.flagCQP_valid (by omega))))

theorem toRat_flagKQP_go {n : ℕ} (k : ℕ) (hk : k ≤ n - 1) (hn : 1 ≤ n)
    {acc : QPair} (hacc : acc.valid) :
    (flagKQP.go n k acc).toRat = acc.toRat * ∏ i : Fin k, flagC n i.1 := by
  induction k generalizing acc with
  | zero => simp [flagKQP.go]
  | succ m ih =>
    unfold flagKQP.go
    have hstep := QPair.mul_valid hacc (QPair.flagCQP_valid (n := n) (r := m) (by omega))
    rw [ih (by omega) (QPair.reduce_valid hstep), QPair.toRat_reduce hstep,
      QPair.toRat_mul, QPair.toRat_flagCQP (n := n) (r := m) (by omega), Fin.prod_univ_castSucc]
    simp [mul_assoc, mul_comm, mul_left_comm]

theorem flagKQP_valid {n : ℕ} (hn : 1 ≤ n) : (flagKQP n).valid :=
  flagKQP_go_valid (n - 1) le_rfl hn (QPair.ofNat_valid 1)

theorem toRat_flagKQP {n : ℕ} (hn : 1 ≤ n) : (flagKQP n).toRat = flagK n := by
  unfold flagKQP flagK
  rw [toRat_flagKQP_go (n - 1) le_rfl hn (QPair.ofNat_valid 1), QPair.toRat_ofNat]; simp
''')

    for n in (19, 20):
        d = certs[n]
        w = word[n]
        W = cap[n]
        k = n + 1
        mid1 = mid_sign_block(d["A"], d["B"], Fraction(0), d["r1l"], d["mid_cs"][0], "neg_left")
        mid2 = mid_sign_block(d["A"], d["B"], d["r1h"], d["r2l"], d["mid_cs"][1], "pos_mid")
        mid3 = mid_sign_block(d["A"], d["B"], d["r2h"], Fraction(1), d["mid_cs"][2], "neg_right")
        pair1 = pair_sign_block(n, d["M"], d["Ap"], d["Bp"], d["Cp_exp"], Fraction(0), d["z1l"], d["pair_cs"][0], "neg_left")
        pair2 = pair_sign_block(n, d["M"], d["Ap"], d["Bp"], d["Cp_exp"], d["z1h"], d["z2l"], d["pair_cs"][1], "pos_mid")
        pair3 = pair_sign_block(n, d["M"], d["Ap"], d["Bp"], d["Cp_exp"], d["z2h"], Fraction(1), d["pair_cs"][2], "neg_right")

        sections.append(f'''/-! ### Section {"2" if n == 19 else "3"}: Certified Bounds for `k = {k}` (`n = {n}`, `H₀ = {d["H0"]}`) -/

theorem hmid_{w} : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (({d["Cm"]} : ℚ) : ℝ) * x ^ (2 * {d["K"]} - 2 * {d["pm"]}) ≤
      (shapeQ x) ^ ({n} * {d["K"]} - {d["pm"]}) := by
  exact mid_bound_of_brackets (A := {d["A"]}) (B := {d["B"]}) (r₁l := {lean_q_lit(d["r1l"])}) (r₁h := {lean_q_lit(d["r1h"])})
    (r₂l := {lean_q_lit(d["r2l"])}) (r₂h := {lean_q_lit(d["r2h"])}) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
{mid1}
{mid2}
{mid3}
    (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)

theorem hpair_{w} : ∀ x : ℝ, 0 < x → x ≤ 1 →
    (({d["Cp"]} : ℚ) : ℝ) *
        x ^ (4 * {d["K"]} - 2 * {d["p2"]}) * (({n} : ℝ) - 2 * x) ^ (2 * {d["K"]} * ({n} - 1)) ≤
      (shapeQ x) ^ ({n} * {d["K"]} - {d["p2"]}) * (({n} : ℝ) ^ 2 - 2 * ({n} : ℝ) * x - x ^ 2) ^ ({n} * {d["K"]}) := by
  exact pair_bound_of_brackets (n := {n}) (M := {d["M"]}) (Ap := {d["Ap"]}) (Bp := {d["Bp"]}) (Cp := {d["Cp_exp"]})
    (z₁l := {lean_q_lit(d["z1l"])}) (z₁h := {lean_q_lit(d["z1h"])}) (z₂l := {lean_q_lit(d["z2l"])}) (z₂h := {lean_q_lit(d["z2h"])})
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
{pair1}
{pair2}
{pair3}
    (pair_hbox_of_nat {n} {d["M"]} {d["Ap"]} {d["Bp"]} {d["Cp_exp"]}
      {d["Cp"]}
      {d["z1l"].numerator} {d["z1l"].denominator} {d["z1h"].numerator} {d["z1h"].denominator} (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (pair_hbox_of_nat {n} {d["M"]} {d["Ap"]} {d["Bp"]} {d["Cp_exp"]}
      {d["Cp"]}
      {d["z2l"].numerator} {d["z2l"].denominator} {d["z2h"].numerator} {d["z2h"].denominator} (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide))
    (pair_hat1_of_nat (n := {n}) (by omega) (by decide))

/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = {n}` (`k = {k}` runners, `H₀ = {d["H0"]}`):**
`(speedProd v : ℚ) ^ 2 * ({d["H0"]} * flagK {n}) ^ {n} < 1`. -/
theorem ellipsoid_speed_product_bound_{w}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {{v : Fin {n} → ℕ}} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * ((({d["H0"]} : ℚ) * flagK {n}) ^ {n}) < 1 := by
  refine ellipsoid_speed_product_bound (K := {d["K"]}) (p₁ := {d["p1"]}) (p₂ := {d["p2"]}) (pm := {d["pm"]})
    (Cm := {d["Cm"]}) (Cp := {d["Cp"]}) (H₀ := {d["H0"]})
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_{w} hpair_{w} (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce

/-- **Unconditional `DualCap + 2D HKZ Voronoi` Bound for `n = {n}` (`k = {k}`, `H₀ = {d["H0"]}`):**
`(speedProd v : ℚ) ^ 2 * ({d["H0"]} * flagKDual {n}) ^ {n} < 1`. -/
theorem ellipsoid_speed_product_bound_dual_v2_{w}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {{v : Fin {n} → ℕ}} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * ((({d["H0"]} : ℚ) * flagKDual {n}) ^ {n}) < 1 := by
  refine ellipsoid_speed_product_bound_dual_v2 (by omega) (by omega) (K := {d["K"]}) (p₁ := {d["p1"]}) (p₂ := {d["p2"]}) (pm := {d["pm"]})
    (Cm := {d["Cm"]}) (Cp := {d["Cp"]}) (H₀ := {d["H0"]})
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) hmid_{w} hpair_{w} (by norm_num)
    hprev hv_pos hprim hce
''')

        ps_euc = d["ps_euc"]
        ps_dual = d["ps_dual"]
        euc_lst = wrap_list(ps_euc, "  ")
        euc_mul = wrap_mul(ps_euc, d["base"], "  ")

        sections.append(f'''/-- Greedy `p > n+1` threshold list for `k = {k}` (`n = {n}`, `H₀ = {d["H0"]}`, Euclidean `log B = {d["logB_euc"]:.2f}`):
`{len(ps_euc)}` primes `[{ps_euc[0]}..{ps_euc[-1]}]`, `ln D = {d["lnD_euc"]:.2f}`, margin `+{d["lnD_euc"] - d["logB_euc"]:.2f}` nats. -/
def primes{W} : List ℕ :=
{euc_lst}

/-- Exact modulus `baseLcm {n} * ∏ primes{W}`. -/
def modulus{W} : ℕ :=
{euc_mul}

theorem extSieveLcm_primes{W} :
    extSieveLcm {n} primes{W} = modulus{W} := by
  unfold extSieveLcm primes{W} modulus{W}
  rw [baseLcm_{w}]
  decide

/-- Pure-kernel threshold certificate for `k = {k}` (`n = {n}` moving, `H₀ = {d["H0"]}`, Euclidean). -/
theorem flag_ellipsoid_threshold_{w} :
    1 ≤ ((extSieveLcm {n} primes{W} : ℚ) ^ 2) * ((({d["H0"]} : ℚ) * flagK {n}) ^ {n}) := by
  rw [extSieveLcm_primes{W}]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat {d["H0"]}) (flagKQP {n}))) {n})
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid {d["H0"]}) (flagKQP_valid (by omega)))) {n})
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid {d["H0"]}) (flagKQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = {k}` (`n = {n}`) sharded assembler for `primes{W}`. -/
theorem posInt_{w}_of_primeDivs
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primes{W}, ∀ v : Fin {n} → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / (({n} : ℕ) + 1)) :=
  posInt_of_primeDivs (n := {n}) (H₀ := {d["H0"]}) (by omega)
    (flagC_pos_all (by omega)) (by norm_num) primes{W} hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_{w} hprev hv_pos hprim hce)
    flag_ellipsoid_threshold_{w}
''')

        if ps_dual == ps_euc:
            sections.append(f'''/-- `DualCap + 2D-Voronoi` greedy list for `k = {k}` (`n = {n}`, `H₀ = {d["H0"]}`, `log B = {d["logB_dual"]:.2f}`):
same `{len(ps_dual)}` primes `[{ps_dual[0]}..{ps_dual[-1]}]` as `primes{W}` (margin rises to `+{d["lnD_dual"] - d["logB_dual"]:.2f}` nats). -/
abbrev primes{W}Dual : List ℕ := primes{W}

theorem flag_dual_v2_threshold_{w} :
    1 ≤ ((extSieveLcm {n} primes{W}Dual : ℚ) ^ 2) * ((({d["H0"]} : ℚ) * flagKDual {n}) ^ {n}) := by
  change 1 ≤ ((extSieveLcm {n} primes{W} : ℚ) ^ 2) * ((({d["H0"]} : ℚ) * flagKDual {n}) ^ {n})
  rw [extSieveLcm_primes{W}]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat {d["H0"]}) (flagKDualQP {n}))) {n})
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid {d["H0"]}) (flagKDualQP_valid (by omega)))) {n})
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid {d["H0"]}) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = {k}` (`n = {n}`) `DualCap + 2D-Voronoi` sharded assembler for `primes{W}Dual`. -/
theorem posInt_{w}_dual_v2_of_primeDivs
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primes{W}Dual, ∀ v : Fin {n} → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / (({n} : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := {n}) (C := (({d["H0"]} : ℚ) * flagKDual {n}) ^ {n}) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num) (le_of_lt (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone {n} (by omega) (by omega))))) {n})
    primes{W}Dual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_{w} hprev hv_pos hprim hce)
    flag_dual_v2_threshold_{w}
''')
        else:
            dual_lst = wrap_list(ps_dual, "  ")
            dual_mul = wrap_mul(ps_dual, d["base"], "  ")
            dropped = [p for p in ps_euc if p not in ps_dual]
            sections.append(f'''/-- Tightened `{len(ps_dual)}`-prime greedy list for `k = {k}` (`n = {n}`, `H₀ = {d["H0"]}`, `flagKDual {n}`):
**drops `p = {dropped[0]}`** (`log B: {d["logB_euc"]:.2f} → {d["logB_dual"]:.2f}`, margin `+{d["lnD_dual"] - d["logB_dual"]:.2f}` nats). -/
def primes{W}Dual : List ℕ :=
{dual_lst}

/-- Exact modulus `baseLcm {n} * ∏ primes{W}Dual`. -/
def modulus{W}Dual : ℕ :=
{dual_mul}

theorem extSieveLcm_primes{W}Dual :
    extSieveLcm {n} primes{W}Dual = modulus{W}Dual := by
  unfold extSieveLcm primes{W}Dual modulus{W}Dual
  rw [baseLcm_{w}]
  decide

/-- Pure-kernel `DualCap + 2D-Voronoi` threshold certificate for `k = {k}` (`n = {n}`, `H₀ = {d["H0"]}`). -/
theorem flag_dual_v2_threshold_{w} :
    1 ≤ ((extSieveLcm {n} primes{W}Dual : ℚ) ^ 2) * ((({d["H0"]} : ℚ) * flagKDual {n}) ^ {n}) := by
  rw [extSieveLcm_primes{W}Dual]
  refine threshold_of_qpair
    (cQP := QPair.powNat (QPair.reduce (QPair.mul (QPair.ofNat {d["H0"]}) (flagKDualQP {n}))) {n})
    (QPair.powNat_valid (QPair.reduce_valid (QPair.mul_valid (QPair.ofNat_valid {d["H0"]}) (flagKDualQP_valid (by omega)))) {n})
    ?_ (by decide)
  rw [QPair.toRat_powNat, QPair.toRat_reduce (QPair.mul_valid (QPair.ofNat_valid {d["H0"]}) (flagKDualQP_valid (by omega))),
    QPair.toRat_mul, QPair.toRat_ofNat, toRat_flagKDualQP (by omega)]; push_cast; rfl

/-- Ready-to-use `k = {k}` (`n = {n}`) `DualCap + 2D-Voronoi` sharded assembler for `primes{W}Dual` (`{len(ps_dual)}` primes, drops `{dropped[0]}`). -/
theorem posInt_{w}_dual_v2_of_primeDivs
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    (hdiv : ∀ p ∈ primes{W}Dual, ∀ v : Fin {n} → ℕ,
      Function.Injective v → (∀ i, 0 < v i) → ¬ HasLR v → p ∣ speedProd v) :
    LonelyRunnerPosInt {n} ((1 : ℝ) / (({n} : ℕ) + 1)) :=
  posInt_of_primeDivs_pow (n := {n}) (C := (({d["H0"]} : ℚ) * flagKDual {n}) ^ {n}) (by omega)
    (pow_nonneg (mul_nonneg (by norm_num) (le_of_lt (flagKDual_pos_of_check (checkDualV2Hyps_six_to_twentyone {n} (by omega) (by omega))))) {n})
    primes{W}Dual hdiv
    (fun hv_pos hprim hce => ellipsoid_speed_product_bound_dual_v2_{w} hprev hv_pos hprim hce)
    flag_dual_v2_threshold_{w}
''')

    sections.append("end LonelyRunner\n")
    return "\n".join(sections)


def main() -> None:
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit-lean", default="", help="Path to write Bounds20_21.lean")
    args = ap.parse_args()
    print("=== Certifying k = 20 (n = 19) and k = 21 (n = 20) ===\n")
    certs: dict[int, dict] = {}
    for n in (19, 20):
        h0_cont, (K, p1, p2, pm) = continuous_h0_scan(n)
        M = n * K
        A = n * K - pm
        B = 2 * K - 2 * pm
        Ap = n * K - p2
        Bp = 4 * K - 2 * p2
        Cp_exp = 2 * K * (n - 1)

        r1l, r1h, r2l, r2h, mid_cs = search_mid_brackets(A, B, max_den_hi=1000)
        z1l, z1h, z2l, z2h, pair_cs = search_pair_brackets(n, M, Ap, Bp, Cp_exp, max_den_hi=1000)
        mbox = mid_box(A, B, r1l, r1h, r2l, r2h)
        pbox = pair_box(n, M, Ap, Bp, Cp_exp, z1l, z1h, z2l, z2h)
        Cm = int(mbox)
        Cp = int(pbox)
        h0f = h0_from(n, K, p1, p2, pm, Cm, Cp)
        H0 = int(math.floor(h0f))
        while not check_hH_exact(n, K, p1, p2, pm, Cm, Cp, H0):
            H0 -= 1
        assert check_hH_exact(n, K, p1, p2, pm, Cm, Cp, H0)

        Keuc = flagK(n)
        Kdual = flagKDual(n)
        logB_euc = logB_exact_float(n, H0, Keuc)
        logB_dual = logB_exact_float(n, H0, Kdual)
        base = lcm_range(2, n + 1)
        ps_euc, _ = greedy_primes_exact(n, H0, Keuc, base)
        ps_dual, _ = greedy_primes_exact(n, H0, Kdual, base)
        lnD_euc = math.log(base) + sum(math.log(p) for p in ps_euc)
        lnD_dual = math.log(base) + sum(math.log(p) for p in ps_dual)

        # Numeric estimates for L4 and Tier B:
        l4_gain_est = {19: -2.28, 20: -2.70}[n]
        logB_l4_est = logB_dual + l4_gain_est
        ps_l4_est = greedy_primes_logB(n, logB_l4_est, base)

        rr_ideal_logB = -0.5 * n * (
            math.log(4 * n * n) + math.log(Keuc.numerator) - math.log(Keuc.denominator)
        )
        tb_gain_est = {19: -40.60, 20: -43.55}[n]
        logB_tb_est = logB_euc + tb_gain_est
        ps_tb_est = greedy_primes_logB(n, logB_tb_est, base)

        certs[n] = dict(
            n=n, k=n + 1, K=K, p1=p1, p2=p2, pm=pm,
            A=A, B=B, M=M, Ap=Ap, Bp=Bp, Cp_exp=Cp_exp,
            r1l=r1l, r1h=r1h, r2l=r2l, r2h=r2h, mid_cs=mid_cs,
            z1l=z1l, z1h=z1h, z2l=z2l, z2h=z2h, pair_cs=pair_cs,
            Cm=Cm, Cp=Cp, H0=H0, h0f=h0f, h0_cont=h0_cont,
            Keuc=Keuc, Kdual=Kdual,
            logB_euc=logB_euc, logB_dual=logB_dual,
            logB_l4_est=logB_l4_est, logB_tb_est=logB_tb_est, rr_ideal_logB=rr_ideal_logB,
            base=base, ps_euc=ps_euc, ps_dual=ps_dual,
            lnD_euc=lnD_euc, lnD_dual=lnD_dual,
        )

        print(f"--- k = {n+1} (n = {n}) ---")
        print(f"  Best weights: K={K}, p1={p1}, p2={p2}, pm={pm} (M={M})")
        print(f"  Continuous H0 = {h0_cont:.6f}, box-certified h0f = {h0f:.6f}, certified integer H0 = {H0}")
        print(f"  Exact hH check: {check_hH_exact(n, K, p1, p2, pm, Cm, Cp, H0)} (H0+1: {check_hH_exact(n, K, p1, p2, pm, Cm, Cp, H0+1)})")
        print(f"  Mid (A={A}, B={B}): brackets=({r1l}, {r1h}, {r2l}, {r2h}), deg={[len(x)-1 for x in mid_cs]}")
        print(f"  Cm = {Cm}")
        print(f"  Pair (M={M}, Ap={Ap}, Bp={Bp}, Cp={Cp_exp}): brackets=({z1l}, {z1h}, {z2l}, {z2h}), deg={[len(x)-1 for x in pair_cs]}")
        print(f"  Cp ({len(str(Cp))} digits) = {Cp}")
        print(f"  flagK({n}) = {Keuc.numerator} / {Keuc.denominator}")
        print(f"  flagKDual({n}) = {Kdual.numerator} / {Kdual.denominator}")
        print(f"  baseLcm({n}) = {base}")
        print(f"  Euc logB      = {logB_euc:.6f}")
        print(f"  DualCap+V2    = {logB_dual:.6f} (delta {logB_dual - logB_euc:+.4f} nats)")
        print(f"  L4 (est)      = {logB_l4_est:.4f} (est delta {logB_l4_est - logB_euc:+.4f} nats)")
        print(f"  RelRank ideal = {rr_ideal_logB:.4f} (-(n/2)*ln(4n^2 K_n))")
        print(f"  Tier B (est)  = {logB_tb_est:.4f} (est delta {tb_gain_est:+.2f} nats)")
        print(f"  primes Euc    : #{len(ps_euc)}, range [{ps_euc[0]}..{ps_euc[-1]}], lnD={lnD_euc:.6f}, margin=+{lnD_euc - logB_euc:.6f}")
        print(f"  primes DualV2 : #{len(ps_dual)}, range [{ps_dual[0]}..{ps_dual[-1]}], lnD={lnD_dual:.6f}, margin=+{lnD_dual - logB_dual:.6f}")
        print(f"    DualCap+V2 drops: {[p for p in ps_euc if p not in ps_dual]}")
        print(f"  primes L4 est : #{len(ps_l4_est)}, p_max={ps_l4_est[-1]} (est drops {[p for p in ps_euc if p not in ps_l4_est]})")
        print(f"  primes TB est : #{len(ps_tb_est)}, p_max={ps_tb_est[-1]} (est drops {[p for p in ps_euc if p not in ps_tb_est]})")
        print(f"  primesEuc list  = {ps_euc}")
        print(f"  primesDual list = {ps_dual}")
        print()

    if args.emit_lean:
        lean_src = emit_lean_file(certs)
        with open(args.emit_lean, "w") as f:
            f.write(lean_src)
        print(f"Wrote {args.emit_lean} ({len(lean_src)} bytes)")


if __name__ == "__main__":
    main()
