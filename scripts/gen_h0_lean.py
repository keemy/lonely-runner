#!/usr/bin/env python3
"""Generate Lean Bernstein certificates for ellipsoid + C1 H₀ (n = 14..18)
and greedy prime / extra-prime-power lists through k = 19.

Reproduces the n = 9..13 certificates in ProductBoundExt.lean as a sanity check.
"""
from __future__ import annotations

import math
from fractions import Fraction
from math import comb, gcd, lcm


# ---------------------------------------------------------------------------
# Polynomials over ℚ (coeff lists, low degree first)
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
    s = 0 if isinstance(x, float) else Fraction(0)
    xp = 1 if isinstance(x, float) else Fraction(1)
    for c in a:
        s += (float(c) if isinstance(x, float) else c) * xp
        xp *= x
    return s


def p_shift(a: list[Fraction], delta: Fraction) -> list[Fraction]:
    """Coeffs of P(y + delta)."""
    out: list[Fraction] = [Fraction(0)] * len(a)
    for j, cj in enumerate(a):
        # cj * (y + delta)^j
        term = [Fraction(1)]
        y1 = [delta, Fraction(1)]  # delta + y
        for _ in range(j):
            term = p_mul(term, y1)
        out = p_add(out, p_scale(term, cj))
    return out


def bernstein_nonbinom(
    coeffs: list[Fraction], lo: Fraction, hi: Fraction, deg: int
) -> list[Fraction]:
    """c_k such that (hi-lo)^deg P(x) = sum_k c_k (x-lo)^k (hi-x)^{deg-k}."""
    Delta = hi - lo
    assert Delta > 0
    P = list(coeffs) + [Fraction(0)] * (deg + 1 - len(coeffs))
    P = P[: deg + 1]
    shifted = p_shift(P, lo)
    shifted += [Fraction(0)] * (deg + 1 - len(shifted))
    shifted = shifted[: deg + 1]
    lhs = p_scale(shifted, Delta ** deg)  # coeffs in y = x - lo

    def col(k: int) -> list[Fraction]:
        # y^k (Δ - y)^{deg-k}
        c = [Fraction(0)] * (deg + 1)
        dk = deg - k
        for j in range(dk + 1):
            c[k + j] = Fraction(comb(dk, j)) * (Delta ** (dk - j)) * ((-1) ** j)
        return c

    A = [col(k) for k in range(deg + 1)]  # A[k][m] = coeff of y^m in col k
    # Solve A^T c = lhs, i.e. sum_k c_k A[k][m] = lhs[m]
    M = [[A[k][m] for k in range(deg + 1)] for m in range(deg + 1)]
    return solve(M, lhs)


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


def elevate(c: list[Fraction]) -> list[Fraction]:
    """Degree-elevate non-binomial Bernstein: c'_k = c_k + c_{k-1}."""
    d = len(c) - 1
    out = [Fraction(0)] * (d + 2)
    for k in range(d + 2):
        if k <= d:
            out[k] += c[k]
        if k - 1 >= 0 and k - 1 <= d:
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
        if ok:
            return cur
        if len(cur) - 1 >= max_deg:
            return cur
        cur = elevate(cur)


# ---------------------------------------------------------------------------
# shapeQ / pairDerivPoly / mid quadratic
# ---------------------------------------------------------------------------

def shapeQ_poly() -> list[Fraction]:
    return [Fraction(1), Fraction(2), Fraction(-1)]  # 1 + 2x - x^2


def mid_deriv_poly(A: int, B: int) -> list[Fraction]:
    # -(2A-B) x^2 + 2(A-B) x - B
    return [
        Fraction(-B),
        Fraction(2 * (A - B)),
        Fraction(-(2 * A - B)),
    ]


def pair_deriv_poly(n: int, M: int, Ap: int, Bp: int, Cp_exp: int) -> list[Fraction]:
    # 2 Ap (1-x) x R L - 2 M (n+x) x Q L - Bp Q R L + 2 Cp x Q R
    one_minus = [Fraction(1), Fraction(-1)]
    xpoly = [Fraction(0), Fraction(1)]
    R = [Fraction(n * n), Fraction(-2 * n), Fraction(-1)]
    L = [Fraction(n), Fraction(-2)]
    Q = shapeQ_poly()
    n_plus = [Fraction(n), Fraction(1)]
    t1 = p_scale(
        p_mul(p_mul(p_mul(p_mul(one_minus, xpoly), R), L), [Fraction(1)]),
        Fraction(2 * Ap),
    )
    t2 = p_scale(
        p_mul(p_mul(p_mul(p_mul(n_plus, xpoly), Q), L), [Fraction(1)]),
        Fraction(-2 * M),
    )
    t3 = p_scale(p_mul(p_mul(Q, R), L), Fraction(-Bp))
    t4 = p_scale(p_mul(p_mul(p_mul(xpoly, Q), R), [Fraction(1)]), Fraction(2 * Cp_exp))
    return p_add(p_add(p_add(t1, t2), t3), t4)


def find_sign_change_roots(coeffs: list[Fraction], ngrid: int = 4000) -> list[float]:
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
    # (2A-B) x^2 - 2(A-B) x + B = 0
    a = 2 * A - B
    b = -2 * (A - B)
    c = B
    disc = b * b - 4 * a * c
    s = math.sqrt(disc)
    r1 = (-b - s) / (2 * a)
    r2 = (-b + s) / (2 * a)
    return (min(r1, r2), max(r1, r2))


def best_lo_hi(x: float, max_den: int) -> tuple[Fraction, Fraction]:
    best_lo = Fraction(0)
    best_hi = Fraction(1)
    xf = Fraction(x).limit_denominator(10**9)
    for q in range(1, max_den + 1):
        p = math.floor(x * q)
        lo = Fraction(p, q)
        if lo >= xf:
            lo = Fraction(p - 1, q) if p > 0 else Fraction(0)
        if 0 < lo < xf and (xf - lo) < (xf - best_lo):
            best_lo = lo
        hi = Fraction(p + 1, q)
        if hi > 1:
            hi = Fraction(1)
        if xf < hi <= 1 and (hi - xf) < (best_hi - xf):
            best_hi = hi
    if best_lo >= xf:
        best_lo = Fraction(max(1, int(x * max_den) - 1), max_den)
        if best_lo >= xf:
            best_lo = Fraction(1, max_den)
    if best_hi <= xf:
        best_hi = Fraction(min(max_den, int(x * max_den) + 1), max_den)
        if best_hi <= xf:
            best_hi = Fraction(max_den - 1, max_den)
    return best_lo, best_hi


# ---------------------------------------------------------------------------
# Boxes / H0
# ---------------------------------------------------------------------------

def shapeQ(x: Fraction) -> Fraction:
    return 1 + 2 * x - x * x


def Rfun(n: int, x: Fraction) -> Fraction:
    return Fraction(n * n) - 2 * n * x - x * x


def Lfun(n: int, x: Fraction) -> Fraction:
    return Fraction(n) - 2 * x


def mid_box(A: int, B: int, r1l: Fraction, r1h: Fraction, r2l: Fraction, r2h: Fraction) -> Fraction:
    b1 = shapeQ(r1l) ** A / (r1h ** B)
    b2 = shapeQ(r2l) ** A / (r2h ** B)
    at1 = Fraction(2) ** A
    return min(b1, b2, at1)


def pair_box(
    n: int,
    M: int,
    Ap: int,
    Bp: int,
    Cp_exp: int,
    z1l: Fraction,
    z1h: Fraction,
    z2l: Fraction,
    z2h: Fraction,
) -> Fraction:
    def box(a: Fraction, b: Fraction) -> Fraction:
        return (shapeQ(a) ** Ap * Rfun(n, b) ** M) / (b ** Bp * Lfun(n, a) ** Cp_exp)

    b1 = box(z1l, z1h)
    b2 = box(z2l, z2h)
    at1 = (Fraction(2) ** Ap * Rfun(n, Fraction(1)) ** M) / (
        Lfun(n, Fraction(1)) ** Cp_exp
    )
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


# ---------------------------------------------------------------------------
# Bracket search
# ---------------------------------------------------------------------------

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


def search_mid_brackets(A: int, B: int) -> tuple[Fraction, Fraction, Fraction, Fraction, list[list[Fraction]]]:
    root1, root2 = quadratic_roots_mid(A, B)
    Q = mid_deriv_poly(A, B)
    best = None
    best_box = Fraction(-1)
    for max_den in range(15, 401):
        r1l, r1h = best_lo_hi(root1, max_den)
        r2l, r2h = best_lo_hi(root2, max_den)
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


def search_pair_brackets(
    n: int, M: int, Ap: int, Bp: int, Cp_exp: int
) -> tuple[Fraction, Fraction, Fraction, Fraction, list[list[Fraction]]]:
    P = pair_deriv_poly(n, M, Ap, Bp, Cp_exp)
    roots = find_sign_change_roots(P)
    interior = [r for r in roots if 0.02 < r < 0.98]
    if len(interior) < 2:
        raise RuntimeError(f"pairDerivPoly n={n} roots {roots}")
    root1, root2 = interior[0], interior[-1]
    native_deg = max(len(P) - 1, 5)
    best = None
    best_box = Fraction(-1)
    for max_den in range(15, 401):
        z1l, z1h = best_lo_hi(root1, max_den)
        z2l, z2h = best_lo_hi(root2, max_den)
        got = _try_pair(P, z1l, z1h, z2l, z2h, n, M, Ap, Bp, Cp_exp, native_deg)
        if got and got[0] > best_box:
            best_box, best = got
    if best is None:
        raise RuntimeError(f"no pair brackets for n={n}")
    return best


# ---------------------------------------------------------------------------
# Lean pretty-print
# ---------------------------------------------------------------------------

def lean_r(x: Fraction) -> str:
    x = Fraction(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"


def lean_frac_as_rat(x: Fraction) -> str:
    x = Fraction(x)
    if x.denominator == 1:
        return f"({x.numerator} / {1} : ℝ)" if False else f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"


def pos_form(coeffs: list[Fraction]) -> list[Fraction]:
    """Negate if needed so we print a sum of nonnegative terms."""
    if all_nonpos(coeffs) and not all_nonneg(coeffs):
        return [-c for c in coeffs]
    return coeffs


def bernstein_sum(
    coeffs: list[Fraction], lo: Fraction, hi: Fraction, x_is_left_zero: bool
) -> str:
    """Sum c_k (x-lo)^k (hi-x)^{d-k} as Lean, using x vs (x-lo) when lo=0."""
    d = len(coeffs) - 1
    parts = []
    for k, c in enumerate(coeffs):
        if c == 0:
            continue
        left_pow = d - k
        right_pow = k
        # basis: (hi - x)^{d-k} * (x - lo)^k   matching existing files:
        #   (r - x)^{d-k} * x^k   when lo = 0
        #   (hi - x)^{d-k} * (x - lo)^k
        c_s = lean_r(c)
        pieces = [c_s]
        # Match ProductBoundExt: coeff * x^k * (hi - x)^{d-k}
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


def mid_sign_block(
    A: int,
    B: int,
    lo: Fraction,
    hi: Fraction,
    coeffs: list[Fraction],
    kind: str,
) -> str:
    """kind in {neg_left, pos_mid, neg_right}."""
    d = len(coeffs) - 1
    scale_base = hi if kind == "neg_left" else (hi - lo)
    want_pos = kind == "pos_mid"
    form = pos_form(coeffs)
    x_left_zero = kind == "neg_left"
    lo_print = Fraction(0) if x_left_zero else lo
    ssum = bernstein_sum(form, lo_print, hi, x_is_left_zero=x_left_zero)
    Q = (
        f"(-(2 * ({A} : ℝ) - ({B} : ℝ)) * x ^ 2 + "
        f"2 * (({A} : ℝ) - ({B} : ℝ)) * x - ({B} : ℝ))"
    )
    scale = f"{lean_r(scale_base)} ^{d}" if d != 1 else lean_r(scale_base)
    if d == 2 and scale_base.denominator != 1:
        # match existing style: (11 / 130 : ℝ) ^ 2
        scale = f"{lean_r(scale_base)} ^ {d}"
    elif d != 2:
        scale = f"{lean_r(scale_base)} ^ {d}"
    else:
        scale = f"{lean_r(scale_base)} ^ 2"

    if kind == "neg_left":
        ha = "have ha : 0 ≤ x := le_of_lt hx0"
        hb = f"have hb : 0 ≤ {lean_r(hi)} - x := by linarith"
        hid_rhs = f"-({ssum})"
        return f"""      (fun x hx0 hx1 => by
        {ha}
        {hb}
        have hpos : (0 : ℝ) < {lean_r(hi)} ^ {d} := by norm_num
        suffices h : {lean_r(hi)} ^ {d} *
            {Q} ≤ 0 by
          simpa using nonpos_of_mul_nonpos_right h hpos
        have hid : {lean_r(hi)} ^ {d} *
            {Q} =
            {hid_rhs} := by ring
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
    # neg_right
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
    n: int,
    M: int,
    Ap: int,
    Bp: int,
    Cp_exp: int,
    lo: Fraction,
    hi: Fraction,
    coeffs: list[Fraction],
    kind: str,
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


# ---------------------------------------------------------------------------
# Flag / primes
# ---------------------------------------------------------------------------

def flagB(n: int, r: int) -> Fraction:
    if r == 0:
        return Fraction(0)
    return (Fraction(2 * r) / (Fraction(n + 1) * Fraction(n + 1 - r))) ** 2


def flagC(n: int, r: int) -> Fraction:
    return flagB(n, r + 1) - flagB(n, r)


def flagK(n: int) -> Fraction:
    p = Fraction(1)
    for r in range(n - 1):
        p *= flagC(n, r)
    return p


def logB_from_H0(n: int, H0: int) -> float:
    return -0.5 * n * (math.log(H0) + math.log(float(flagK(n))))


def primes_upto(limit: int) -> list[int]:
    s = [True] * (limit + 1)
    s[0] = s[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, limit + 1, i):
                s[j] = False
    return [i for i, v in enumerate(s) if v]


PRIMES = primes_upto(20000)


def lcm_range(lo: int, hi: int) -> int:
    x = 1
    for i in range(lo, hi + 1):
        x = lcm(x, i)
    return x


def greedy_primes(mass_needed: float, floor: int) -> list[int]:
    acc = 0.0
    chosen = []
    for p in PRIMES:
        if p < floor:
            continue
        chosen.append(p)
        acc += math.log(p)
        if acc >= mass_needed:
            return chosen
    raise RuntimeError("not enough primes")


def extra_first_powers(n: int) -> list[int]:
    extras = []
    for q in PRIMES:
        if q > n + 1:
            break
        e = 1
        while q ** (e + 1) <= n + 1:
            e += 1
        extras.append(q ** (e + 1))
    return extras


def extra_boost_ln(n: int) -> float:
    """ln of extra factor vs baseLcm: product of the primes q ≤ n+1."""
    prod = 1
    for q in PRIMES:
        if q > n + 1:
            break
        prod *= q
    return math.log(prod)


WORD = {
    8: "eight",
    9: "nine",
    10: "ten",
    11: "eleven",
    12: "twelve",
    13: "thirteen",
    14: "fourteen",
    15: "fifteen",
    16: "sixteen",
    17: "seventeen",
    18: "eighteen",
}


CERT = {
    9: dict(K=5, p1=36, p2=3, pm=1, H0=316, Cm=175414543670, Cp=25135868799348572611125782),
    10: dict(K=6, p1=49, p2=4, pm=1, H0=416, Cm=261390836140674, Cp=30259953549100625316467060568011),
    11: dict(K=6, p1=55, p2=3, pm=1, H0=530, Cm=805215363890811, Cp=20736362762714914415117895230746116),
    12: dict(K=7, p1=71, p2=4, pm=1, H0=659, Cm=1809479559609218286, Cp=58090504171036274652029867816479001659815),
    13: dict(K=7, p1=78, p2=3, pm=1, H0=802, Cm=5483296813179954606, Cp=54232392848202301334818096811495115956887216),
}

TARGET = {
    14: dict(K=8, p1=97, p2=4, pm=1, H0=961),
    15: dict(K=9, p1=119, p2=4, pm=1, H0=1133),
    16: dict(K=9, p1=127, p2=4, pm=1, H0=1321),
    17: dict(K=10, p1=152, p2=4, pm=1, H0=1523),
    18: dict(K=10, p1=161, p2=4, pm=1, H0=1740),
}

PRIMES_TEN_FAST = [
    19, 31, 43, 53, 97, 103, 107, 109, 127, 131, 137, 139, 149, 151,
    157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233, 239, 241, 251,
]


def exponents(n: int, K: int, p1: int, p2: int, pm: int) -> dict:
    return dict(
        A=n * K - pm,
        B=2 * K - 2 * pm,
        M=n * K,
        Ap=n * K - p2,
        Bp=4 * K - 2 * p2,
        Cp_exp=2 * K * (n - 1),
    )


def certify_n(n: int, K: int, p1: int, p2: int, pm: int, target_H0: int | None) -> dict:
    e = exponents(n, K, p1, p2, pm)
    assert p1 + p2 + (n - 3) * pm == n * K
    r1l, r1h, r2l, r2h, mid_cs = search_mid_brackets(e["A"], e["B"])
    z1l, z1h, z2l, z2h, pair_cs = search_pair_brackets(n, e["M"], e["Ap"], e["Bp"], e["Cp_exp"])
    mbox = mid_box(e["A"], e["B"], r1l, r1h, r2l, r2h)
    pbox = pair_box(n, e["M"], e["Ap"], e["Bp"], e["Cp_exp"], z1l, z1h, z2l, z2h)
    Cm = int(mbox)  # floor; equality is allowed in hmid/hpair boxes
    Cp = int(pbox)
    h0f = h0_from(n, K, p1, p2, pm, Cm, Cp)
    H0 = int(math.floor(h0f))
    if target_H0 is not None and H0 >= target_H0:
        H0 = target_H0
    return dict(
        n=n, K=K, p1=p1, p2=p2, pm=pm, **e,
        r1l=r1l, r1h=r1h, r2l=r2l, r2h=r2h, mid_cs=mid_cs,
        z1l=z1l, z1h=z1h, z2l=z2l, z2h=z2h, pair_cs=pair_cs,
        Cm=Cm, Cp=Cp, H0=H0, h0f=h0f, mbox=mbox, pbox=pbox,
    )


def emit_theorem(d: dict) -> str:
    n = d["n"]
    w = WORD[n]
    k = n + 1
    mid1 = mid_sign_block(d["A"], d["B"], Fraction(0), d["r1l"], d["mid_cs"][0], "neg_left")
    mid2 = mid_sign_block(d["A"], d["B"], d["r1h"], d["r2l"], d["mid_cs"][1], "pos_mid")
    mid3 = mid_sign_block(d["A"], d["B"], d["r2h"], Fraction(1), d["mid_cs"][2], "neg_right")
    pair1 = pair_sign_block(n, d["M"], d["Ap"], d["Bp"], d["Cp_exp"], Fraction(0), d["z1l"], d["pair_cs"][0], "neg_left")
    pair2 = pair_sign_block(n, d["M"], d["Ap"], d["Bp"], d["Cp_exp"], d["z1h"], d["z2l"], d["pair_cs"][1], "pos_mid")
    pair3 = pair_sign_block(n, d["M"], d["Ap"], d["Bp"], d["Cp_exp"], d["z2h"], Fraction(1), d["pair_cs"][2], "neg_right")
    return f'''/-- **Sharp Speed-Adapted Ellipsoid + `C1` Bound for `n = {n}` (`k = {k}` runners, `H₀ = {d["H0"]}`):**
`(speedProd v : ℚ) ^ 2 * ({d["H0"]} * flagK {n}) ^ {n} < 1`. -/
theorem ellipsoid_speed_product_bound_{w}
    (hprev : ∀ m < {n}, LonelyRunnerPosInt m ((1 : ℝ) / (m + 1)))
    {{v : Fin {n} → ℕ}} (hv_pos : ∀ i, 0 < v i) (hprim : speedGcd v = 1) (hce : ¬ HasLR v) :
    ((speedProd v : ℚ) ^ 2) * ((({d["H0"]} : ℚ) * flagK {n}) ^ {n}) < 1 := by
  refine ellipsoid_speed_product_bound (K := {d["K"]}) (p₁ := {d["p1"]}) (p₂ := {d["p2"]}) (pm := {d["pm"]})
    (Cm := {d["Cm"]}) (Cp := {d["Cp"]}) (H₀ := {d["H0"]})
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num)
    hprev (flagC_pos_all (by omega)) (flagC_ratio_le_21 (by omega)) hv_pos hprim hce
  · -- Middle factor: `A = {d["A"]}`, `B = {d["B"]}`, Bernstein-certified quadratic brackets
    exact mid_bound_of_brackets (A := {d["A"]}) (B := {d["B"]}) (r₁l := {lean_r(d["r1l"]).replace(" : ℝ","")}) (r₁h := {lean_r(d["r1h"]).replace(" : ℝ","")})
      (r₂l := {lean_r(d["r2l"]).replace(" : ℝ","")}) (r₂h := {lean_r(d["r2h"]).replace(" : ℝ","")}) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
{mid1}
{mid2}
{mid3}
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
  · -- Pair factor: `M = {d["M"]}`, `Ap = {d["Ap"]}`, `Bp = {d["Bp"]}`, `Cp = {d["Cp_exp"]}`, Bernstein-certified brackets
    exact pair_bound_of_brackets (n := {n}) (M := {d["M"]}) (Ap := {d["Ap"]}) (Bp := {d["Bp"]}) (Cp := {d["Cp_exp"]})
      (z₁l := {lean_r(d["z1l"]).replace(" : ℝ","")}) (z₁h := {lean_r(d["z1h"]).replace(" : ℝ","")}) (z₂l := {lean_r(d["z2l"]).replace(" : ℝ","")}) (z₂h := {lean_r(d["z2h"]).replace(" : ℝ","")})
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
{pair1}
{pair2}
{pair3}
      (by norm_num [shapeQ]) (by norm_num [shapeQ]) (by norm_num)
'''


def fmt_list(xs: list[int], indent: str = "  ") -> str:
    line = indent + "["
    rows = []
    cur = indent + "  "
    first = True
    for p in xs:
        piece = ("" if first else ", ") + str(p)
        first = False
        if len(cur) + len(piece) > 88:
            rows.append(cur.rstrip())
            cur = indent + "  " + str(p)
            first = False
            # after line break we already put p without comma prefix on new line... fix:
            cur = indent + "  " + str(p)
        else:
            cur += piece if cur.strip() else indent + "  " + str(p)
    # simpler wrap
    items = [str(p) for p in xs]
    lines = []
    acc = indent + "["
    for i, it in enumerate(items):
        add = it + ("]" if i == len(items) - 1 else ", ")
        if len(acc) + len(add) > 90 and acc != indent + "[":
            lines.append(acc)
            acc = indent + "  " + add
        else:
            acc += add
    lines.append(acc)
    return "\n".join(lines)


def fmt_mul(xs: list[int]) -> str:
    return " * ".join(str(p) for p in xs)


def icc_set(n: int) -> str:
    return "{" + ", ".join(str(i) for i in range(2, n + 2)) + "}"


def main() -> None:
    print("=== sanity: n=13 H0 from published Cm/Cp ===")
    c = CERT[13]
    e = exponents(13, c["K"], c["p1"], c["p2"], c["pm"])
    print("exponents", e)
    print("h0_from published Cm/Cp", h0_from(13, c["K"], c["p1"], c["p2"], c["pm"], c["Cm"], c["Cp"]))
    Q = mid_deriv_poly(e["A"], e["B"])
    pub_mid = (Fraction(11, 130), Fraction(16, 189), Fraction(27, 32), Fraction(38, 45))
    got = _try_mid(Q, *pub_mid, e["A"], e["B"])
    print("published mid Bernstein ok", got is not None, "box", got[0] if got else None, "Cm", c["Cm"])
    P = pair_deriv_poly(13, e["M"], e["Ap"], e["Bp"], e["Cp_exp"])
    pub_pair = (Fraction(25, 136), Fraction(16, 87), Fraction(28, 33), Fraction(17, 20))
    gotp = _try_pair(P, *pub_pair, 13, e["M"], e["Ap"], e["Bp"], e["Cp_exp"], 5)
    print("published pair Bernstein ok", gotp is not None, "box", gotp[0] if gotp else None, "Cp", c["Cp"])
    print("published mid box", mid_box(e["A"], e["B"], *pub_mid))
    print("published pair box", pair_box(13, e["M"], e["Ap"], e["Bp"], e["Cp_exp"], *pub_pair))

    print("\n=== search brackets n=13 (may differ from Lean file) ===")
    d13 = certify_n(13, c["K"], c["p1"], c["p2"], c["pm"], target_H0=802)
    print("n=13 got H0", d13["H0"], "h0f", d13["h0f"], "Cm", d13["Cm"], "published Cm", c["Cm"])
    print("  mid brackets", d13["r1l"], d13["r1h"], d13["r2l"], d13["r2h"])
    print("  pair brackets", d13["z1l"], d13["z1h"], d13["z2l"], d13["z2h"])
    print("  mid bernstein lens", [len(x) for x in d13["mid_cs"]],
          "signs", [all_nonpos(d13["mid_cs"][0]), all_nonneg(d13["mid_cs"][1]), all_nonpos(d13["mid_cs"][2])])
    print("  pair bernstein lens", [len(x) for x in d13["pair_cs"]],
          "signs", [all_nonpos(d13["pair_cs"][0]), all_nonneg(d13["pair_cs"][1]), all_nonpos(d13["pair_cs"][2])])

    results = {}
    for n, spec in TARGET.items():
        print(f"\n=== certify n={n} k={n+1} ===")
        d = certify_n(n, spec["K"], spec["p1"], spec["p2"], spec["pm"], spec["H0"])
        results[n] = d
        print(f"  H0={d['H0']} (target {spec['H0']}) h0f={d['h0f']:.4f}")
        print(f"  Cm={d['Cm']} Cp={d['Cp']}")
        print(f"  mid {d['r1l']} {d['r1h']} {d['r2l']} {d['r2h']} deg {[len(x)-1 for x in d['mid_cs']]}")
        print(f"  pair {d['z1l']} {d['z1h']} {d['z2l']} {d['z2h']} deg {[len(x)-1 for x in d['pair_cs']]}")

    header = '''module

public import LonelyRunner.Sieve.ProductBoundExt

@[expose] public section

/-!
# Higher-`k` speed-product bounds (`k = 15..19`, `n = 14..18`)

Bernstein-certified speed-adapted ellipsoid + `C1` bounds, extending
`ProductBoundExt` without modifying the published `k ≤ 14` `H₀` values.
`flagC_pos_all` / `flagC_ratio_le_21` already cover `n ≤ 21`.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace LonelyRunner

open scoped BigOperators

'''
    body = "\n".join(emit_theorem(results[n]) for n in range(14, 19))
    footer = "\nend LonelyRunner\n"
    out = header + body + footer
    path = "/Users/negative/workspace/lonely-runner/LonelyRunner/Sieve/ProductBoundExtHigh.lean"
    with open(path, "w") as f:
        f.write(out)
    print(f"\nWrote {path} ({len(out)} bytes)")

    print("\n=== baseLcm n=13..18 ===")
    for n in range(13, 19):
        print(f"  n={n} baseLcm={lcm_range(2, n+1)}")

    print("\n=== extra first powers ===")
    for n in range(10, 19):
        xs = extra_first_powers(n)
        print(f"  n={n} extras={xs} boost_ln={extra_boost_ln(n):.2f}")

    print("\n=== greedy prime lists (p > n+1) ===")
    H0s = {10: 416, 11: 530, 12: 659, 13: 802}
    for n, d in results.items():
        H0s[n] = d["H0"]
    lists = {}
    for n in range(10, 19):
        H0 = H0s[n]
        L = lcm_range(2, n + 1)
        need = logB_from_H0(n, H0) - math.log(L)
        ps = greedy_primes(need, n + 2)
        Dln = math.log(L) + sum(math.log(p) for p in ps)
        logB = logB_from_H0(n, H0)
        lists[n] = ps
        extras = extra_first_powers(n)
        extra_ln = extra_boost_ln(n)
        need2 = need - extra_ln
        ps2 = greedy_primes(need2, n + 2) if need2 > 0 else []
        print(
            f"  k={n+1} n={n} H0={H0} #={len(ps)} max={ps[-1]} "
            f"lnD={Dln:.2f} logB={logB:.2f} margin={Dln-logB:.2f} "
            f"with_pow #{len(ps2)} max={ps2[-1] if ps2 else '—'} extras={extras}"
        )

    print("\nprimesTenFast check:")
    n = 10
    L = lcm_range(2, 11)
    Dln = math.log(L) + sum(math.log(p) for p in PRIMES_TEN_FAST)
    logB = logB_from_H0(10, 416)
    print(f"  lnD={Dln:.2f} logB={logB:.2f} margin={Dln-logB:.2f} #{len(PRIMES_TEN_FAST)} max={PRIMES_TEN_FAST[-1]}")

    # dump lists for ExtAssembly
    dump = {
        "H0": H0s,
        "lists": {str(n): lists[n] for n in lists},
        "ten_fast": PRIMES_TEN_FAST,
        "extras": {str(n): extra_first_powers(n) for n in range(10, 19)},
        "baseLcm": {str(n): lcm_range(2, n + 1) for n in range(8, 19)},
    }
    import json
    with open("/Users/negative/workspace/lonely-runner/scripts/h0_gen_meta.json", "w") as f:
        json.dump(dump, f, indent=2)
        f.write("\n")
    print("Wrote scripts/h0_gen_meta.json")


if __name__ == "__main__":
    main()
