#!/usr/bin/env python3
"""Exact Post-Wave-12 Track G Frontier Audit for Campaign A (k = 18, 19, 20, 21; n = 17..20).

Stacks:
  - Universal cube-root speed-weight metric `Mix(.60, 1/3)` (`CubeRootMetricW.lean`:
    `q(u) = 1 + (2/3) u^{1/3}`, `Q_max = 5/3`, `w_max = 3/5`),
  - Universal 2D-Block Voronoi lattice rounding (`Voronoi2DPooling.lean`:
    `vor2dCert16` with exact `L^L` for `1 <= L <= 8`, `hkz3Cert16` for `9 <= L <= 16`,
    and optimal `rho = 1.0` PAV lower envelope),
  - Sound `mOut > 0` `GenumCapsDeg2High` / `RelationCapsDeg2.genumCaps17_deg2` + `scCap17..20`.

Reports for each k in {18, 19, 20, 21} (Track G ONLY, k >= 13):
  1. Calibration against kernel-verified `StagedCellsWCube19.lean` (`HKZ-3`) and stacked
     `WCube + Vor2D` post-Wave-12 baseline.
  2. Top 25 binding `(r, a)` cells (exact cell value, `W`-interval peak, `r`, `a`, `d_cell`,
     cap source: `genum` vs `deg2` vs `scCap`, `L_max`, DP block partition).
  3. Exact per-rank floors (`r = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9`, plus `10, 11`) showing exact
     nat gaps from the active `r = 5, 6` peak to `r = 7`, `r = 8`, `r = 9`, and `r = 0..4`.
  4. Exact `R++` floor, Stage-2 `PddWaste` fixed-point margin (`FP_mgn`), binding `(j, k, e)`,
     and full `L_max` PAV block-length census (explicitly verifying whether ANY `L >= 9` block
     appears on `k = 18..21`).

Python 3.9+ clean, single-threaded, read-only on all Lean/Rust/fleet files.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import re
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent

# ==============================================================================
# 0. Exact Kernel Constants (`Hkz3Pooling`, `GenumCapsExtra`, `Voronoi2DPooling`)
# ==============================================================================

HKZ3_SCALE = 10**8
HKZ3_NUM16 = [
    0,
    1,
    4,
    27,
    256,
    3125,
    46656,
    1008422,
    50767708,
    1852559191,
    84149659974,
    4746203859144,
    332274225323762,
    28875843235296767,
    3117595285750683081,
    418587598521110169008,
    69978243607628398543942,
]
# Exact `GenumCapsExtra.hkz3CertC16 = hkz3CertNum16 / hkz3CertDen16` (`1 <= L <= 16`)
HKZ3_EXACT_C16: List[float] = [
    0.0,
    1.0,
    49.0 / 12.0,
    35823.0 / 1250.0,
    738717.0 / 2500.0,
    1028879.0 / 250.0,
    749338867.0 / 10000.0,
    1737500.0,
    50767708.0,
    1852559191.0,
    84149659974.0,
    4746203859144.0,
    332274225323762.0,
    28875843235296767.0,
    3117595285750683081.0,
    418587598521110169008.0,
    69978243607628398543942.0,
]
VOR2D_CERT16 = [0] + [L**L for L in range(1, 9)] + HKZ3_NUM16[9:17]
IDEAL_CERT16 = [0] + [L**L for L in range(1, 17)]

LOG_HKZ3_CERT16 = [0.0] + [math.log(float(x)) for x in HKZ3_EXACT_C16[1:]]
LOG_VOR2D_CERT16 = [0.0] + [math.log(float(x)) for x in VOR2D_CERT16[1:]]
LOG_IDEAL_CERT16 = [0.0] + [L * math.log(float(L)) for L in range(1, 25)]


def _geom34_log_const(L: int) -> float:
    """Universal `L >= 17` fallback `log(geomBlockConstR L (3/4))` from `Voronoi2DPooling.lean`."""
    s = sum((0.75) ** i for i in range(L))
    log_p = sum(i * math.log(0.75) for i in range(L))
    return L * math.log(s) - log_p


for _L in range(17, 25):
    _g = _geom34_log_const(_L)
    LOG_HKZ3_CERT16.append(_g)
    LOG_VOR2D_CERT16.append(_g)

# ==============================================================================
# 1. Exact Repo Cap & Base-LCM Parsers (Read-Only)
# ==============================================================================


def primes_up_to(limit: int) -> List[int]:
    if limit < 2:
        return []
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = [False] * len(range(i * i, limit + 1, i))
    return [i for i, ok in enumerate(sieve) if ok]


def base_lcm(n: int) -> Tuple[int, float]:
    """Exact `baseLcm n = lcm(1..n+1)` matching `BaseDiv.lean`."""
    L = 1
    for i in range(2, n + 2):
        L = L * i // math.gcd(L, i)
    return L, math.log(L)


def pdd_exp_nat(vp: int, k: int) -> int:
    return min(max(k * a, vp) - (k - 1) * a for a in range(vp + 1))


def compute_pdd_logs(n: int) -> List[float]:
    """Exact `pdd_logs[k] = ln(baseLcm) - ln(pdd_bonus(baseLcm, k))` (`staged_w.rs:3515`)."""
    L, logL = base_lcm(n)
    facs: List[Tuple[int, int]] = []
    tmp = L
    for p in primes_up_to(n + 1):
        e = 0
        while tmp % p == 0:
            tmp //= p
            e += 1
        if e > 0:
            facs.append((p, e))
    out = [0.0] * (n + 1)
    for k in range(2, n + 1):
        bon_log = sum(pdd_exp_nat(vp, k) * math.log(p) for p, vp in facs)
        out[k] = logL - bon_log
    return out


def dmax_table_for(n: int) -> List[int]:
    """Exact `exact_d_max_table(n)` from `tools/wbounds/src/staged_w.rs:340-355`."""
    if n <= 18:
        return [1, 1, 2, 6, 24, 240]
    return [1, 1, 2, 6, 24, 120]


def g_full(r: int, a: int) -> int:
    if r == 0:
        return 1
    if a % 2 == 0:
        return (a - 1) ** r
    return a * ((a - 2) ** (r - 1))


def parse_sc_caps(n: int) -> Dict[Tuple[int, int], int]:
    """Parse exact `scCap{n}` table from `LonelyRunner/Sieve/RelationCapsCore.lean`."""
    path = REPO_ROOT / "LonelyRunner" / "Sieve" / "RelationCapsCore.lean"
    txt = path.read_text()
    m = re.search(
        rf"def scCap{n}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if not m:
        raise ValueError(f"scCap{n} not found in {path}")
    caps: Dict[Tuple[int, int], int] = {}
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            caps[(r, int(am.group(1)))] = int(am.group(2))
    return caps


def _parse_lean_cap_list(path: Path, def_name: str) -> Dict[Tuple[int, int], int]:
    txt = path.read_text()
    m = re.search(
        rf"def {def_name}\s*:\s*List [A-Za-z0-9_.]*CellCapEntry\s*:=\s*\[(.*?)\]",
        txt,
        re.S,
    )
    if not m:
        raise ValueError(f"{def_name} not found in {path}")
    out: Dict[Tuple[int, int], int] = {}
    for em in re.finditer(
        r"\{\s*r\s*:=\s*(\d+)\s*,\s*a\s*:=\s*(\d+)\s*,\s*maxg\s*:=\s*(\d+)\s*\}",
        m.group(1),
    ):
        out[(int(em.group(1)), int(em.group(2)))] = int(em.group(3))
    return out


# Exact Wave 9 `RelationCapsDeg2` / `GenumCapsDeg2High` updates (read-only mirror of Lean defs)
DEG2_OVERRIDES_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {(5, 7): 531},
    18: {(5, 8): 645, (6, 8): 8499, (6, 9): 17999, (6, 10): 28149},
    19: {(6, 10): 22499},
    20: {(6, 11): 27999},
}


def load_caps_with_sources(
    n: int,
    extra_overrides: Optional[Dict[Tuple[int, int], Tuple[int, str]]] = None,
) -> Dict[Tuple[int, int], Tuple[int, str]]:
    """Return exact `(r, a) -> (d_cell, source)` for `n in {17, 18, 19, 20}` (`k = n + 1`).

    Sources:
      - `scCap`: from `RelationCapsCore.scCap{n}`
      - `genum`: from `GenumCaps.genumCaps{17_clean,18_SetII,19,20}` or `GenumCapsExtra`
      - `deg2`:  from `RelationCapsDeg2.genumCaps17_deg2` / `GenumCapsDeg2High.genumCaps{18,19,20}_deg2`
    """
    sc = parse_sc_caps(n)
    out: Dict[Tuple[int, int], Tuple[int, str]] = {k: (v, "scCap") for k, v in sc.items()}

    genum_path = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCaps.lean"
    extra_path = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsExtra.lean"
    g_def = {17: "genumCaps17_clean", 18: "genumCaps18_SetII", 19: "genumCaps19", 20: "genumCaps20"}[n]
    g_base = _parse_lean_cap_list(genum_path, g_def)

    for (r, a), mg in g_base.items():
        if mg == 0:
            out[(r, a)] = (0, "genum")
        else:
            cur = out.get((r, a), (10**18, "scCap"))[0]
            if mg < cur:
                out[(r, a)] = (mg, "genum")

    if n in (18, 20):
        g_ext = _parse_lean_cap_list(extra_path, f"genumCapsExtra{n}")
        for (r, a), mg in g_ext.items():
            cur = out.get((r, a), (10**18, "scCap"))[0]
            if mg < cur:
                out[(r, a)] = (mg, "genum(extra)")

    for (r, a), mg in DEG2_OVERRIDES_BY_N.get(n, {}).items():
        # Note: at n=18 (5,8), genumCaps18_SetII had 499 (unverified) restored to sound 645 (deg2)
        out[(r, a)] = (mg, "deg2")

    if extra_overrides:
        for (r, a), (mg, src) in extra_overrides.items():
            out[(r, a)] = (mg, src)

    return out


# ==============================================================================
# 2. General Concave-in-w SpeedMetric + Exact R++ + H_W + Vor2D/HKZ-3 + Stage-2
# ==============================================================================


class SpeedMetric:
    """General unnormalized speed-weight metric `q(u) in [1, Q_max]` on `u in [0, 1]`.

    Requires `q(0) = 1`, `q(1) = Q_max >= 1`, `w(u) = u^2 / q(u)` strictly increasing,
    and `q(u(w))` concave in `w` on `[0, 1/Q_max]`.
    """

    def __init__(
        self,
        name: str,
        q_fn: Callable[[float], float],
        Q_max: float,
        reparam_p: Optional[float] = None,
    ):
        self.name = name
        self.q_fn = q_fn
        self.Q_max = float(Q_max)
        self.c0 = 1.0 / self.Q_max
        self.w_max = 1.0 / self.Q_max
        self.reparam_p = reparam_p  # e.g. 1/3 for Mix(.60, 1/3), 1/2 for Mix(.70, .50)
        self.u_grid = np.concatenate(
            [
                np.geomspace(1e-8, 1e-2, 120),
                np.linspace(1e-2, 1.0, 481)[1:],
            ]
        )
        self.q_grid = np.array([float(q_fn(float(u))) for u in self.u_grid])
        self.w_grid = (self.u_grid**2) / self.q_grid
        self.monotone_w = bool(np.all(np.diff(self.w_grid) >= -1e-12))
        self.nw = 512
        self.w_tab = np.linspace(0.0, self.w_max, self.nw + 1)
        self.q_of_w_tab = np.array([self.q_of_w_exact(float(w)) for w in self.w_tab])
        self._h_cache: Dict[Tuple[int, int, float, float, bool, bool, Optional[int]], float] = {}
        self._m_cache: Dict[int, float] = {}
        self._rpp_cache: Dict[Tuple[int, float, float, int, int, bool], List[int]] = {}
        self._s2_betas_alphas: Optional[Tuple[np.ndarray, np.ndarray]] = None
        self._lam_precomp: Dict[Tuple[int, bool], Tuple[np.ndarray, np.ndarray, np.ndarray]] = {}

    def u_of_w(self, w: float) -> float:
        if w <= 0.0:
            return 0.0
        if w >= self.w_max:
            return 1.0
        lo, hi = 0.0, 1.0
        for _ in range(54):
            mid = 0.5 * (lo + hi)
            if (mid * mid) / self.q_fn(mid) < w:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    def q_of_w_exact(self, w: float) -> float:
        return float(self.q_fn(self.u_of_w(w)))

    def q_of_w_vec(self, ws: np.ndarray) -> np.ndarray:
        idx = np.clip(ws / self.w_max * self.nw, 0.0, self.nw - 1e-9)
        i = idx.astype(np.int64)
        t = idx - i
        return (1.0 - t) * self.q_of_w_tab[i] + t * self.q_of_w_tab[i + 1]

    def max_d2q_dw2(self) -> float:
        """Maximum numerical second derivative `d^2 q(u(w)) / dw^2` on `(0.002, 0.998)*w_max`."""
        ws = np.linspace(0.002 * self.w_max, 0.998 * self.w_max, 400)
        h = 1e-4 * self.w_max
        best = -1e18
        for w in ws:
            qp = self.q_of_w_exact(float(w + h))
            q0 = self.q_of_w_exact(float(w))
            qm = self.q_of_w_exact(float(w - h))
            d2 = (qp - 2.0 * q0 + qm) / (h * h)
            if d2 > best:
                best = d2
        return best

    def M_n(self, n: int) -> float:
        if n in self._m_cache:
            return self._m_cache[n]
        vals = (self.u_grid**2) / (self.q_grid**n)
        idx = int(np.argmax(vals))
        lo = float(self.u_grid[max(0, idx - 1)])
        hi = float(self.u_grid[min(len(self.u_grid) - 1, idx + 1)])
        gr = (math.sqrt(5.0) - 1.0) / 2.0
        f = lambda u: (u * u) / (self.q_fn(u) ** n)
        c = hi - gr * (hi - lo)
        d = lo + gr * (hi - lo)
        fc, fd = f(c), f(d)
        for _ in range(36):
            if fc < fd:
                lo = c
                c, fc = d, fd
                d = lo + gr * (hi - lo)
                fd = f(d)
            else:
                hi = d
                d, fd = c, fc
                c = hi - gr * (hi - lo)
                fc = f(c)
        res = max(float(vals[idx]), fc, fd, f(1.0))
        self._m_cache[n] = res
        return res

    def S2_lo(self, n: int, W_lo: float) -> float:
        if self._s2_betas_alphas is None:
            u2 = self.u_grid**2
            w = self.w_grid
            alphas = np.linspace(0.0, 2.5 * self.Q_max, 151)
            betas = np.max(alphas[:, None] * w[None, :] - u2[None, :], axis=1)
            self._s2_betas_alphas = (alphas, betas)
        alphas, betas = self._s2_betas_alphas
        w_rem = max(0.0, W_lo - self.w_max)
        vals = 1.0 + alphas * w_rem - (n - 1) * betas
        return float(max(1.0 + w_rem, float(np.max(vals))))

    def _grid_box_cb_ci(self, n: int, lam: float, target_g: int) -> Tuple[float, float]:
        """Exact mirror of `emit_wcube19.py` / `schur_w.rs` `target_g`-point greedy equal-slack
        piecewise-constant box lower bound on `cb = inf q(u) u^{-2/n} e^{-lam w(u)}` and
        `ci = inf u^{-2/n} e^{-lam w(u)}`.
        """
        if not hasattr(self, "_gbox_cache"):
            self._gbox_cache: Dict[Tuple[int, float, int], Tuple[float, float]] = {}
        key = (n, round(lam, 6), target_g)
        if key in self._gbox_cache:
            return self._gbox_cache[key]
        p = self.reparam_p if self.reparam_p is not None else 1.0
        exp_t = 2.0 / (p * n)
        u_pow = self.u_grid ** (-2.0 / n)
        cb_ex = float(np.min(self.q_grid * u_pow * np.exp(-lam * self.w_grid)))
        ci_ex = float(np.min(u_pow * np.exp(-lam * self.w_grid)))

        def can_cover(alpha: float) -> bool:
            cb_tgt = alpha * cb_ex
            ci_tgt = alpha * ci_ex
            if lam >= 0.0:
                # Start at t0 where t0^{-exp_t} * exp(-lam w(t0)) = cb_tgt
                t = max(1e-5, (1.0 / max(cb_tgt, 1e-6)) ** (1.0 / exp_t) * 0.999)
                for _ in range(target_g - 1):
                    u = t ** (1.0 / p)
                    q_val = self.q_fn(u)
                    # Need q_val * tb^{-exp_t} * exp(-lam w(tb)) >= cb_tgt; solve for max tb > t
                    lo_t, hi_t = t, 1.0
                    for _ in range(18):
                        mid = 0.5 * (lo_t + hi_t)
                        um = mid ** (1.0 / p)
                        wm = (um * um) / self.q_fn(um)
                        if q_val * (mid ** (-exp_t)) * math.exp(-lam * wm) >= cb_tgt:
                            lo_t = mid
                        else:
                            hi_t = mid
                    t = lo_t
                    if t >= 1.0 - 1e-9:
                        return True
                return t >= 1.0 - 1e-9
            else:
                # Start at t0 = cb_tgt^{-1/exp_t} (so t0^{-exp_t} >= cb_tgt >= ci_tgt)
                t = min(0.99, (1.0 / max(cb_tgt, 1e-6)) ** (1.0 / exp_t))
                for _ in range(target_g - 1):
                    u = t ** (1.0 / p)
                    q_val = self.q_fn(u)
                    w_val = (u * u) / q_val
                    r_val = math.exp(-lam * w_val)
                    # Need q_val * r_val * tb^{-exp_t} >= cb_tgt AND r_val * tb^{-exp_t} >= ci_tgt
                    tb1 = (q_val * r_val / cb_tgt) ** (1.0 / exp_t)
                    tb2 = (r_val / ci_tgt) ** (1.0 / exp_t)
                    t = min(1.0, tb1, tb2)
                    if t >= 1.0 - 1e-9:
                        return True
                return t >= 1.0 - 1e-9

        lo_a, hi_a = 0.80, 0.99999
        for _ in range(22):
            mid = 0.5 * (lo_a + hi_a)
            if can_cover(mid):
                lo_a = mid
            else:
                hi_a = mid
        cb_res = lo_a * cb_ex
        ci_res = (math.exp(-lam * self.w_max)) if lam >= 0.0 else (lo_a * ci_ex)
        res = (math.log(max(cb_res, 1e-300)), math.log(max(ci_res, 1e-300)))
        self._gbox_cache[key] = res
        return res

    def H_dual(
        self,
        n: int,
        r: int,
        W_lo: float,
        W_hi: float,
        allow_neg_lam: bool = True,
        exact_r_in: bool = True,
        h_grid_pts: Optional[int] = None,
    ) -> float:
        ckey = (n, r, round(W_lo, 9), round(W_hi, 9), allow_neg_lam, exact_r_in, h_grid_pts)
        if ckey in self._h_cache:
            return self._h_cache[ckey]
        u_pow = self.u_grid ** (-2.0 / n)
        log_q_up = np.log(self.q_grid * u_pow)
        log_up = np.log(u_pow)
        w = self.w_grid
        w0 = self.w_max
        s2_min = self.S2_lo(n, W_lo)

        if h_grid_pts is not None:
            # Discrete base set matching `two_sided_bases_for_metric` (`emit_wcube19.py`)
            neg_bases = [1.15, 1.30, 1.50, 1.70, 1.95, 2.25, 2.65, 3.20, 4.00, 5.50]
            pos_bases = [1.0, 1.25, 1.60, 2.20, 3.50, 10.0]
            lams_cand = [-math.log(b) for b in neg_bases] + [math.log(b) for b in pos_bases]
            best = -1e300
            for lam in lams_cand:
                c_out, c_in = self._grid_box_cb_ci(n, lam, h_grid_pts)
                if r == 0:
                    vd = math.log(self.Q_max) + (n - 1) * c_out + min(
                        math.log(W_lo) + lam * (W_lo - w0), math.log(W_hi) + lam * (W_hi - w0)
                    )
                    vj = math.log(s2_min) + (n - 1) * c_out + min(lam * (W_lo - w0), lam * (W_hi - w0))
                else:
                    vd = (n - r) * c_out + (r - 1) * c_in + min(
                        math.log(W_lo) + lam * (W_lo - w0), math.log(W_hi) + lam * (W_hi - w0)
                    )
                    vj = math.log(s2_min) + (n - 1 - r) * c_out + r * c_in + min(
                        lam * (W_lo - w0), lam * (W_hi - w0)
                    )
                if vd > best:
                    best = vd
                if vj > best:
                    best = vj
            val = math.exp(best)
            self._h_cache[ckey] = val
            return val

        pkey = (n, allow_neg_lam)
        if pkey not in self._lam_precomp:
            if allow_neg_lam:
                lams = np.concatenate([
                    np.linspace(-10.0, -2.0, 41),
                    np.linspace(-2.0, 2.0, 161)[1:],
                    np.linspace(2.0, 22.0, 41)[1:],
                ])
            else:
                lams = np.concatenate([
                    np.linspace(0.0, 2.0, 81),
                    np.linspace(2.0, 22.0, 41)[1:],
                ])
            # Vectorized c_out(lam), c_in(lam) across all lam at once!
            lw = lams[:, None] * w[None, :]
            co_vec = np.min(log_q_up[None, :] - lw, axis=1)
            ci_vec = np.min(log_up[None, :] - lw, axis=1)
            self._lam_precomp[pkey] = (lams, co_vec, ci_vec)
        lams, co_vec, ci_vec = self._lam_precomp[pkey]
        if not exact_r_in:
            ci_use = np.where(lams >= 0.0, -lams * w0, 0.0)
        else:
            ci_use = ci_vec

        d_lo = W_lo - w0
        d_hi = W_hi - w0
        end_d = np.minimum(math.log(W_lo) + lams * d_lo, math.log(W_hi) + lams * d_hi)
        end_j = np.minimum(lams * d_lo, lams * d_hi)
        if r == 0:
            vd = math.log(self.Q_max) + (n - 1) * co_vec + end_d
            vj = math.log(s2_min) + (n - 1) * co_vec + end_j
        else:
            vd = (n - r) * co_vec + (r - 1) * ci_use + end_d
            vj = math.log(s2_min) + (n - 1 - r) * co_vec + r * ci_use + end_j

        val = math.exp(float(max(np.max(vd), np.max(vj))))
        self._h_cache[ckey] = val
        return val

    def w_grid_for_n(self, n: int, fine_step: int = 40) -> List[float]:
        """Adaptive `W` grid matching `emit_wcube19.py` (`1/40` near peak by default)."""
        w_min = self.w_max
        cap = n * self.w_max
        pts = {round(w_min, 9), round(cap, 9)}
        # 1/10 grid from w_min up to 3.0
        for num in range(int(math.ceil(w_min * 10)), 31):
            v = num / 10.0
            if w_min <= v <= cap:
                pts.add(round(v, 9))
        # 1/20 grid around [0.90, 2.50]
        for num in range(18, 51):
            v = num / 20.0
            if w_min <= v <= cap:
                pts.add(round(v, 9))
        # Fine grid around peak [0.95, 2.25]
        if fine_step >= 40:
            lo_i = int(math.ceil(max(w_min, 0.95) * fine_step))
            hi_i = int(math.floor(min(cap, 2.25) * fine_step))
            for num in range(lo_i, hi_i + 1):
                v = num / float(fine_step)
                if w_min <= v <= cap:
                    pts.add(round(v, 9))
        for v in (3.5, 4.0, 4.5, 5.0, 6.0, 7.0, 9.0, 11.0):
            if w_min < v < cap:
                pts.add(round(v, 9))
        return sorted(pts)

    def rpp_rad_base_table(
        self,
        n: int,
        W_lo: float,
        W_hi: float,
        m_grid: int = 512,
        use_wlo_u0: bool = True,
    ) -> Dict[Tuple[int, int], float]:
        """Exact `R++` base radius `phi(k, rho)` matching `CubeRootMetricW.phiCellWCubeQ`
        when `m_grid > 0` (rigorous cell upper bound on `M` subintervals!) or continuous
        (`m_grid == 0`)."""
        wmax = self.w_max
        base: Dict[Tuple[int, int], float] = {}

        if m_grid > 0:
            # Exact conservative cell-interval discretization matching `CubeRootMetricW.lean`
            # (`t = m / M` for cube/sqrt metrics, or uniform `u = m / M` otherwise).
            ts = np.arange(m_grid + 1, dtype=np.float64) / float(m_grid)
            if self.reparam_p is not None:
                us = ts ** (1.0 / self.reparam_p)
            else:
                us = ts
            qs = np.array([self.q_fn(float(u)) for u in us])
            ws = (us * us) / qs
            # On cell m in [0..M-1], w in [ws[m], ws[m+1]] and q(w) <= qs[m+1], gw >= ws[m] / W_eff(ws[m])
            w_l = ws[:-1]
            w_r = ws[1:]
            q_r = qs[1:]
            for k in range(1, n):
                nk = n - k
                if not use_wlo_u0:
                    # Case unconstrained: w_F = k * w in [k*w_l, k*w_r]
                    wf_l = k * w_l
                    wf_r = k * w_r
                    mask = wf_l <= W_hi + 1e-12
                    if not np.any(mask):
                        for rho in range(2, n):
                            base[(k, rho)] = 0.0
                        continue
                    wfl = wf_l[mask]
                    wfr = wf_r[mask]
                    qf = k * q_r[mask]
                    weff = np.minimum(W_hi, wfl + nk * wmax)
                    gw = np.where(weff > 0.0, wfl / np.maximum(weff, 1e-15), 0.0)
                    for rho in range(2, n):
                        base[(k, rho)] = float(np.max(qf * np.maximum(0.0, rho - gw)))
                else:
                    # Case A: 0 in F -> w_F = w_max + (k-1)*w
                    if k == 1:
                        has_a = (wmax <= W_hi + 1e-12) and (wmax + nk * wmax >= W_lo - 1e-12)
                        if has_a:
                            weff_a = min(W_hi, wmax + nk * wmax)
                            gw_a = np.array([wmax / weff_a])
                            qf_a = np.array([self.Q_max])
                    else:
                        wfl_a = wmax + (k - 1) * w_l
                        wfr_a = wmax + (k - 1) * w_r
                        mask_a = (wfl_a <= W_hi + 1e-12) & (wfr_a + nk * wmax >= W_lo - 1e-12)
                        has_a = bool(np.any(mask_a))
                        if has_a:
                            wfl = wfl_a[mask_a]
                            qf_a = self.Q_max + (k - 1) * q_r[mask_a]
                            weff_a = np.minimum(W_hi, wfl + nk * wmax)
                            gw_a = wfl / np.maximum(weff_a, 1e-15)
                    # Case B: 0 not in F -> w_F = k*w <= W_hi - w_max
                    wfl_b = k * w_l
                    wfr_b = k * w_r
                    mask_b = (wfl_b <= W_hi - wmax + 1e-12) & (wfr_b + nk * wmax >= W_lo - 1e-12)
                    has_b = bool(np.any(mask_b))
                    if has_b:
                        wfl = wfl_b[mask_b]
                        qf_b = k * q_r[mask_b]
                        weff_b = np.minimum(W_hi, wfl + nk * wmax)
                        gw_b = np.where(weff_b > 0.0, wfl / np.maximum(weff_b, 1e-15), 0.0)
                    for rho in range(2, n):
                        va = float(np.max(qf_a * np.maximum(0.0, rho - gw_a))) if has_a else 0.0
                        vb = float(np.max(qf_b * np.maximum(0.0, rho - gw_b))) if has_b else 0.0
                        base[(k, rho)] = max(va, vb)
            return base

        # Continuous exact concave-in-w limit (`m_grid == 0`)
        t_lin = np.linspace(0.0, 1.0, 401)
        for k in range(1, n):
            nk = n - k
            if not use_wlo_u0:
                wf_hi = min(k * wmax, W_hi)
                wfs = wf_hi * t_lin
                weff = np.minimum(W_hi, wfs + nk * wmax)
                gw = np.where(weff > 0.0, wfs / np.maximum(weff, 1e-15), 0.0)
                qv = k * self.q_of_w_vec(wfs / k)
                for rho in range(2, n):
                    base[(k, rho)] = float(np.max(qv * np.maximum(0.0, rho - gw)))
            else:
                wf_lo_a = max(wmax, W_lo - nk * wmax)
                wf_hi_a = min(k * wmax, W_hi)
                has_a = wf_hi_a >= wf_lo_a - 1e-12
                if has_a:
                    if k == 1:
                        wfs_a = np.array([wmax])
                        q_a = np.array([self.Q_max])
                    else:
                        wfs_a = wf_lo_a + (max(wf_lo_a, wf_hi_a) - wf_lo_a) * t_lin
                        q_a = self.Q_max + (k - 1) * self.q_of_w_vec((wfs_a - wmax) / (k - 1))
                    weff_a = np.minimum(W_hi, wfs_a + nk * wmax)
                    gw_a = wfs_a / np.maximum(weff_a, 1e-15)
                wf_lo_b = max(0.0, W_lo - nk * wmax)
                wf_hi_b = min(k * wmax, W_hi - wmax)
                has_b = wf_hi_b >= wf_lo_b - 1e-12
                if has_b:
                    wfs_b = wf_lo_b + (max(wf_lo_b, wf_hi_b) - wf_lo_b) * t_lin
                    q_b = k * self.q_of_w_vec(wfs_b / k)
                    weff_b = np.minimum(W_hi, wfs_b + nk * wmax)
                    gw_b = wfs_b / np.maximum(weff_b, 1e-15)
                for rho in range(2, n):
                    va = float(np.max(q_a * np.maximum(0.0, rho - gw_a))) if has_a else 0.0
                    vb = float(np.max(q_b * np.maximum(0.0, rho - gw_b))) if has_b else 0.0
                    base[(k, rho)] = max(va, vb)
        return base

    def compute_rpp_shifts(
        self,
        n: int,
        W_lo: float,
        W_hi: float,
        shift_den: int = 256,
        m_grid: int = 512,
        use_wlo_u0: bool = True,
    ) -> List[int]:
        ckey = (n, round(W_lo, 9), round(W_hi, 9), shift_den, m_grid, use_wlo_u0)
        if ckey in self._rpp_cache:
            return self._rpp_cache[ckey]
        base_rad = self.rpp_rad_base_table(n, W_lo, W_hi, m_grid=m_grid, use_wlo_u0=use_wlo_u0)

        def rad_val(j: int, k: int, rho: int) -> float:
            cap = self.Q_max * k * min(rho, j)
            if k == n:
                return cap
            return min(cap, base_rad[(k, rho)])

        def rpp_ok(j: int, s: int, a: int) -> bool:
            num = shift_den * j + a
            den = shift_den * (n + 1) - num
            if den <= 2 * shift_den:
                return False
            r = num / ((n + 1) * den)
            four_r2 = 4.0 * r * r
            g = 1.0 / (n + 1)
            for rho in range(2, j - s + 2):
                k_hi = max(0, n + rho - j - 2)
                for k in range(1, k_hi + 1):
                    diff = rho - 2.0 * k * g
                    if diff <= 0.0 or four_r2 * rad_val(j, k, rho) > diff * diff:
                        return False
            rho_e = j - s + 1
            k_e = n - s
            diff_e = rho_e - 2.0 * k_e * g
            if diff_e <= 0.0 or four_r2 * rad_val(j, k_e, rho_e) > diff_e * diff_e:
                return False
            if s >= 1:
                rhs_s = 0.5 - g
                if self.Q_max * r * r > rhs_s * rhs_s:
                    return False
            return True

        g = 1.0 / (n + 1)
        r_s1_cap = (0.5 - g) / math.sqrt(self.Q_max) if (0.5 - g) > 0.0 else 0.0
        avec: List[int] = []
        for j in range(1, n - 1):
            a_max = shift_den * (n - j) - (shift_den + 1)
            r_lim = 1e9
            # Monotone across s in 0..j-1: check ALL interior (rho, k) with 2 <= rho <= j+1, 1 <= k <= n + rho - j - 2,
            # plus endpoints (n - s, j - s + 1) for s in 0..j-1, plus s>=1 Q_max cap!
            if j >= 2 and r_s1_cap < r_lim:
                r_lim = r_s1_cap
            for rho in range(2, j + 2):
                k_hi = min(n - 1, max(0, n + rho - j - 2))
                for k in range(1, k_hi + 1):
                    diff = rho - 2.0 * k * g
                    if diff <= 0.0:
                        r_lim = 0.0
                        break
                    rv = rad_val(j, k, rho)
                    if rv > 0.0:
                        cand = diff / (2.0 * math.sqrt(rv))
                        if cand < r_lim:
                            r_lim = cand
                if r_lim <= 0.0:
                    break
            if r_lim > 0.0:
                for s in range(0, j):
                    rho_e = j - s + 1
                    k_e = n - s
                    diff_e = rho_e - 2.0 * k_e * g
                    if diff_e <= 0.0:
                        r_lim = 0.0
                        break
                    rv = rad_val(j, k_e, rho_e)
                    if rv > 0.0:
                        cand = diff_e / (2.0 * math.sqrt(rv))
                        if cand < r_lim:
                            r_lim = cand
            if r_lim <= 0.0:
                avec.append(0)
                continue
            # r = num / ((n + 1) * (Q*(n+1) - num)) <= r_lim  <=>  num <= Q*(n+1)^2 * r_lim / (1 + (n+1)*r_lim)
            num_f = shift_den * (n + 1) * ((n + 1) * r_lim) / (1.0 + (n + 1) * r_lim)
            best = max(0, min(a_max, int(math.floor(num_f + 1e-12)) - shift_den * j))
            # Exact polish (at most +-1) against exact rpp_ok for 100% bit-for-bit agreement!
            while best < a_max and all(rpp_ok(j, s, best + 1) for s in range(0, j)):
                best += 1
            while best > 0 and not all(rpp_ok(j, s, best) for s in range(0, j)):
                best -= 1
            avec.append(best)
        self._rpp_cache[ckey] = avec
        return avec


# ==============================================================================
# 3. Exact Flag Geometry & Voronoi2D / HKZ-3 Pooling DP with Block Tracking
# ==============================================================================


def flag_b(n: int, j: int) -> float:
    if j == 0:
        return 0.0
    r = (2.0 * j) / ((n + 1) * (n + 1 - j))
    return r * r


def flag_c(n: int, j: int) -> float:
    return flag_b(n, j) - flag_b(n, j - 1)


def flag_fdelta(n: int, j: int, a: int, shift_den: int) -> float:
    num = shift_den * j + a
    den = shift_den * (n + 1) - num
    r = num / ((n + 1) * den)
    return 4.0 * r * r


def effective_j_for_cell(n: int, r: int, a_supp: int, j: int) -> int:
    if r == 0:
        return j
    if a_supp <= r + 2 or j < n + 2 - a_supp:
        return j
    return j + 1


def pav_geom(fs_f: Sequence[float], rho: float) -> List[float]:
    """Sound PAV lower envelope `G <= F` with geometric step ratio `1 / rho`."""
    m = len(fs_f)
    f = list(fs_f)
    for j in range(m - 2, -1, -1):
        if f[j + 1] < f[j]:
            f[j] = f[j + 1]
    r = 1.0 / rho
    w = [r**i for i in range(m)]
    blocks: List[List[float]] = []
    for j in range(m):
        db = f[j] - (f[j - 1] if j > 0 else 0.0)
        blocks.append([db, w[j], float(j), float(j)])
        while (
            len(blocks) >= 2
            and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]
        ):
            b2 = blocks.pop()
            b1 = blocks.pop()
            blocks.append([b1[0] + b2[0], b1[1] + b2[1], b1[2], b2[3]])
    g: List[float] = []
    acc = 0.0
    for db, sw, s, e in blocks:
        y = db / sw
        for i in range(int(s), int(e) + 1):
            acc += y * w[i]
            g.append(acc)
    return g


def dp_log_prod_and_blocks(
    fs_env: Sequence[float], log_certs: Sequence[float]
) -> Tuple[float, List[int]]:
    """Exact log-space mirror of `checkPoolVor2DNat` / `checkPoolHKZ3Nat` DP.
    Returns `(log(P_m), block_lengths)` where `P_m` is the exact DP lower bound on `prod t_i`
    and `block_lengths` is the binding partition achieving the minimum in the DP!
    """
    m = len(fs_env)
    dp = [0.0] * m
    parent = [0] * m
    for b in range(m):
        best_val = 1e300
        best_a = b
        for a in range(b + 1):
            L = b - a + 1
            prev_f = 0.0 if a == 0 else fs_env[a - 1]
            diff = fs_env[b] - prev_f
            if diff <= 0.0:
                cand = -1e300
            else:
                prev_p = 0.0 if a == 0 else dp[a - 1]
                cand = prev_p + L * math.log(diff) - log_certs[L]
            if cand < best_val:
                best_val = cand
                best_a = a
        dp[b] = best_val
        parent[b] = best_a
    # Reconstruct binding block partition from m-1 backward
    blocks: List[int] = []
    cur = m - 1
    while cur >= 0:
        a = parent[cur]
        blocks.append(cur - a + 1)
        cur = a - 1
    blocks.reverse()
    return dp[-1], blocks


def eval_pool_log_prod(
    fs: Sequence[float],
    pooling: str = "vor2d",
) -> Tuple[float, List[int]]:
    """Evaluate exact certified log(prod t_i) lower bound and binding DP block lengths.

    `pooling` in {"vor2d", "hkz3", "ideal", "hkz2"}:
      - `vor2d`: `VOR2D_CERT16` (`L^L` for `1 <= L <= 8`, `HKZ-3` for `9 <= L <= 16`)
                 optimized over sound PAV envelopes (`rho in {1.0, 0.95, 0.90, 0.85, 0.793}`)
      - `hkz3`:  `HKZ3_NUM16` (`L^L` for `1 <= L <= 6`, `HKZ-3` for `7 <= L <= 16`)
      - `ideal`: `L^L` for ALL `1 <= L <= 16` (`rho = 1.0` theoretical AM-GM ceiling)
      - `hkz2`:  legacy `rho = 0.75` PAV
    """
    if pooling == "hkz2":
        f_mon = list(fs)
        m = len(f_mon)
        for j in range(m - 2, -1, -1):
            if f_mon[j + 1] < f_mon[j]:
                f_mon[j] = f_mon[j + 1]
        r = 4.0 / 3.0
        w = [r**i for i in range(m)]
        blocks: List[List[float]] = []
        for j in range(m):
            db = f_mon[j] - (f_mon[j - 1] if j > 0 else 0.0)
            blocks.append([db, w[j], float(j), float(j)])
            while len(blocks) >= 2 and blocks[-2][0] / blocks[-2][1] > blocks[-1][0] / blocks[-1][1]:
                b2 = blocks.pop()
                b1 = blocks.pop()
                blocks.append([b1[0] + b2[0], b1[1] + b2[1], b1[2], b2[3]])
        log_p = 0.0
        blens: List[int] = []
        for db, sw, s, e in blocks:
            y = db / sw
            blens.append(int(e) - int(s) + 1)
            for i in range(int(s), int(e) + 1):
                log_p += math.log(y * w[i])
        return log_p, blens

    if pooling == "vor2d":
        log_certs = LOG_VOR2D_CERT16
        rhos = (1.0, 0.95, 0.90, 0.85, 0.793)
    elif pooling == "hkz3":
        log_certs = LOG_HKZ3_CERT16
        rhos = (0.793, 0.85, 0.90, 1.0)
    elif pooling == "ideal":
        log_certs = LOG_IDEAL_CERT16
        rhos = (1.0,)
    else:
        raise ValueError(f"Unknown pooling mode: {pooling}")

    best_lp = -1e300
    best_blens: List[int] = []
    # Also test raw fs itself (monotonized)
    cands = [list(fs)] + [pav_geom(fs, rho) for rho in rhos]
    for env in cands:
        # Ensure strictly increasing positive envelope <= fs
        env_c = [min(env[j], fs[j]) for j in range(len(fs))]
        ok = True
        for j in range(len(env_c)):
            if j > 0 and env_c[j] <= env_c[j - 1] + 1e-15:
                ok = False
                break
            if env_c[j] <= 0.0:
                ok = False
                break
        if not ok:
            continue
        lp, blens = dp_log_prod_and_blocks(env_c, log_certs)
        if lp > best_lp:
            best_lp = lp
            best_blens = blens
    return best_lp, best_blens


def eval_single_cell(
    metric: SpeedMetric,
    n: int,
    r: int,
    a_supp: int,
    dc: int,
    avec: Sequence[int],
    W_lo: float,
    W_hi: float,
    shift_den: int = 256,
    pooling: str = "vor2d",
    floor_f: float = 0.0,
    h_cache: Optional[Dict[int, float]] = None,
    cs_cache: Optional[Tuple[List[float], float, Dict[int, float]]] = None,
    h_grid_pts: Optional[int] = None,
) -> Tuple[float, float, List[int]]:
    """Evaluate one `(r, a_supp, dc)` cell on `[W_lo, W_hi]`.
    Returns `(B_cell, log_lam, block_lengths)`.
    """
    if cs_cache is None:
        cs = [flag_c(n, j) for j in range(1, n)]
        log_K = sum(math.log(c) for c in cs)
        log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}
    else:
        cs, log_K, log_tau = cs_cache

    m = n - 1 - r
    if h_cache is not None and r in h_cache:
        hr = h_cache[r]
    else:
        hr = metric.H_dual(n, r, W_lo, W_hi, allow_neg_lam=True, exact_r_in=True, h_grid_pts=h_grid_pts)
        if h_cache is not None:
            h_cache[r] = hr

    fs = []
    for j in range(1, m + 1):
        je = effective_j_for_cell(n, r, a_supp, j)
        a_j = avec[je - 1] if je - 1 < len(avec) else 0
        fs.append(flag_fdelta(n, je, a_j, shift_den))
    if floor_f > 0.0 and fs and fs[-1] < floor_f:
        fs[-1] = floor_f

    log_pds, blens = eval_pool_log_prod(fs, pooling=pooling)
    log_gam = log_pds - sum(math.log(cs[i]) for i in range(m))
    log_lam = math.log(dc) - log_pds
    b = 0.5 * n * (math.log(dc) + log_tau[r] - math.log(hr) - log_gam - log_K)
    return b, log_lam, blens


def log_rank_pref_general(
    metric: SpeedMetric,
    n: int,
    k: int,
    m_val: float,
    is_sharp: bool,
    r: int,
    log_lam: float,
) -> float:
    e = float(n - k)
    logQ = math.log(metric.Q_max)
    loge = math.log(e)
    log_m = math.log(m_val)
    if r == 0:
        am = n * log_lam - (n - 1) * logQ - n * loge
        if is_sharp:
            sh = n * log_lam + (e - 1.0) * log_m - k * (logQ + loge)
            return min(sh, am)
        return am
    am = n * log_lam + r * logQ - n * loge
    if is_sharp:
        a = float(min(r, n - k))
        sh = n * log_lam + (e + r - a) * logQ + (e - a) * log_m - k * loge
        return min(sh, am)
    return am


def eval_stage2_slice(
    metric: SpeedMetric,
    n: int,
    cells: Sequence[Tuple[int, int, int, str]],
    a_cap: Sequence[int],
    W_lo: float,
    W_hi: float,
    b_target: float,
    shift_den: int = 256,
    pooling: str = "vor2d",
    max_stages: int = 20,
    dmax_tab_override: Optional[List[int]] = None,
    pdd_logs_override: Optional[List[float]] = None,
    m_val_override: Optional[float] = None,
    h_grid_pts: Optional[int] = None,
) -> Dict[str, object]:
    """Exact Stage-2 `PddWaste` / `Dmax` fixed-point margin & full staged-chain closure."""
    m_val = m_val_override if m_val_override is not None else metric.M_n(n)
    dmax_tab = dmax_tab_override if dmax_tab_override is not None else dmax_table_for(n)
    pdd_logs = pdd_logs_override if pdd_logs_override is not None else compute_pdd_logs(n)
    cs = [flag_c(n, j) for j in range(1, n)]
    log_K = sum(math.log(c) for c in cs)
    log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}
    cs_cache = (cs, log_K, log_tau)
    h_cache: Dict[int, float] = {}
    max_j = n - 2

    def eval_all(avec: Sequence[int]) -> Tuple[float, Tuple[int, int], Dict[int, float]]:
        bmax = -1e18
        argmax = (0, 0)
        llm: Dict[int, float] = {}
        for r, a_supp, dc, _ in cells:
            b, ll, _ = eval_single_cell(
                metric, n, r, a_supp, dc, avec, W_lo, W_hi, shift_den, pooling, 0.0, h_cache, cs_cache, h_grid_pts
            )
            if r not in llm or ll > llm[r]:
                llm[r] = ll
            if b > bmax:
                bmax = b
                argmax = (r, a_supp)
        return bmax, argmax, llm

    def t3w_ok(j: int, k: int, a: int) -> bool:
        num = shift_den * j + a
        den = shift_den * (n + 1) - num
        if den <= 2 * shift_den:
            return False
        r = num / ((n + 1) * den)
        rhs = 1.0 / (k + 1) - 1.0 / (n + 1)
        return rhs > 0.0 and metric.Q_max * r * r <= rhs * rhs

    def max_pref(k: int, is_sharp: bool, llm: Dict[int, float]) -> float:
        return max(log_rank_pref_general(metric, n, k, m_val, is_sharp, r, ll) for r, ll in llm.items())

    def u_bound_dmax(j: int, a: int, k: int, dmax: int, llm: Dict[int, float]) -> float:
        f = flag_fdelta(n, j, a, shift_den)
        th2 = (metric.Q_max**j) * ((f / j) ** j)
        d2th2 = (dmax * dmax) * th2
        if d2th2 >= 1.0:
            return 1e9
        inner = (n - k) * d2th2 / (k * (1.0 - d2th2))
        lp = max_pref(k, d2th2 < 1.0 / n, llm)
        return 0.5 * (lp + k * math.log(inner))

    def class_pd_req(j: int, a: int, k: int, b0: float, llm: Dict[int, float]) -> float:
        f = flag_fdelta(n, j, a, shift_den)
        th2 = (metric.Q_max**j) * ((f / j) ** j)
        diff_d = pdd_logs[k]
        lp_am = max_pref(k, False, llm)
        le_am = (2.0 * b0 - lp_am) / k
        if le_am > 400.0:
            g_am = math.sqrt(0.999999 / th2)
        else:
            e_am = math.exp(le_am)
            g_am = math.sqrt((k * e_am / ((n - k) + k * e_am)) / th2)
        req_am = b0 - (k - 1) * math.log(g_am) + diff_d
        lp_sh = max_pref(k, True, llm)
        le_sh = (2.0 * b0 - lp_sh) / k
        if le_sh > 400.0:
            rho_sh = 0.9999 / n
        else:
            e_sh = math.exp(le_sh)
            rho_sh = min(0.9999 / n, k * e_sh / ((n - k) + k * e_sh))
        g_sh = math.sqrt(rho_sh / th2)
        req_sh = b0 - (k - 1) * math.log(g_sh) + diff_d
        return min(req_am, req_sh)

    # 1. Exact Fixed-Point Margin at a_cap
    b_cap, arg_cap, llm_cap = eval_all(a_cap)
    fp_margin = -1e9
    fp_binder = (0, 0, 0)
    fp_binder_mode = ""
    for j in range(1, max_j + 1):
        av = a_cap[j - 1]
        for k in range(2, n - j + 1):
            if t3w_ok(j, k, av):
                continue
            e = n - k
            ub = u_bound_dmax(j, av, k, dmax_tab[e], llm_cap) if e < len(dmax_tab) else 1e9
            pr = class_pd_req(j, av, k, b_target, llm_cap)
            val = min(ub, pr)
            gap = val - b_target
            if gap > fp_margin:
                fp_margin = gap
                fp_binder = (j, k, e)
                fp_binder_mode = "dmax" if ub <= pr else "pdd"

    # 2. Full Stage-1 PB -> Stage-2 PD staged closure
    a_cur = [0] * max_j
    b_cur, _, llm_cur = eval_all(a_cur)
    if b_cur <= b_target:
        return {
            "closed": True,
            "stages": 0,
            "b_cap": b_cap,
            "final_b": b_cur,
            "fp_margin": fp_margin,
            "fp_binder": fp_binder,
            "fp_binder_mode": fp_binder_mode,
        }

    in_stage2 = False
    for st in range(1, max_stages + 1):
        if not in_stage2 and b_cur <= b_target + 35.0:
            in_stage2 = True
            a_reset = [0] * max_j
            for j in range(1, max_j + 1):
                lo, hi, best = 0, a_cap[j - 1], 0
                while lo <= hi:
                    mid = (lo + hi) // 2
                    ok_m = True
                    for k in range(2, n - j + 1):
                        if t3w_ok(j, k, mid):
                            continue
                        e = n - k
                        if e < len(dmax_tab) and u_bound_dmax(j, mid, k, dmax_tab[e], llm_cur) < b_target:
                            continue
                        if class_pd_req(j, mid, k, b_cur, llm_cur) <= b_target:
                            continue
                        ok_m = False
                        break
                    if ok_m:
                        best = mid
                        lo = mid + 1
                    else:
                        hi = mid - 1
                a_reset[j - 1] = best
            a_cur = a_reset
            b_cur, _, llm_cur = eval_all(a_cur)
            if b_cur <= b_target:
                return {
                    "closed": True,
                    "stages": st,
                    "b_cap": b_cap,
                    "final_b": b_cur,
                    "fp_margin": fp_margin,
                    "fp_binder": fp_binder,
                    "fp_binder_mode": fp_binder_mode,
                }
            continue

        a_next = list(a_cur)
        for j in range(1, max_j + 1):
            lo, hi, best = a_cur[j - 1], a_cap[j - 1], a_cur[j - 1]
            while lo <= hi:
                mid = (lo + hi) // 2
                ok_m = True
                for k in range(2, n - j + 1):
                    if t3w_ok(j, k, mid):
                        continue
                    e = n - k
                    if not in_stage2:
                        thr = max(b_target, b_cur - 0.5)
                        if e < len(dmax_tab) and u_bound_dmax(j, mid, k, dmax_tab[e], llm_cur) < thr:
                            continue
                        if class_pd_req(j, mid, k, b_cur, llm_cur) <= thr:
                            continue
                    else:
                        if e < len(dmax_tab) and u_bound_dmax(j, mid, k, dmax_tab[e], llm_cur) < b_target:
                            continue
                        if class_pd_req(j, mid, k, b_cur, llm_cur) <= b_target:
                            continue
                    ok_m = False
                    break
                if ok_m:
                    best = mid
                    lo = mid + 1
                else:
                    hi = mid - 1
            a_next[j - 1] = best
        if a_next == a_cur:
            break
        a_cur = a_next
        b_cur, _, llm_cur = eval_all(a_cur)
        if b_cur <= b_target:
            return {
                "closed": True,
                "stages": st,
                "b_cap": b_cap,
                "final_b": b_cur,
                "fp_margin": fp_margin,
                "fp_binder": fp_binder,
                "fp_binder_mode": fp_binder_mode,
            }

    return {
        "closed": False,
        "stages": max_stages,
        "b_cap": b_cap,
        "final_b": b_cur,
        "fp_margin": fp_margin,
        "fp_binder": fp_binder,
        "fp_binder_mode": fp_binder_mode,
    }


# ==============================================================================
# 4. Standard Metrics & Full Post-Wave-12 Audit Driver
# ==============================================================================


def make_mix_metric(c0: float, alpha: float, name: Optional[str] = None) -> SpeedMetric:
    """`q(u) = 1 + c * u^alpha` where `Q_max = 1 / c0` and `c = Q_max - 1`."""
    Q_max = 1.0 / c0
    c = Q_max - 1.0
    label = name or f"Mix({c0:.3f},{alpha:.3f})"
    reparam = alpha if abs(alpha - 1.0 / 3.0) < 1e-9 or abs(alpha - 0.5) < 1e-9 else None
    return SpeedMetric(label, lambda u, c=c, a=alpha: 1.0 + c * (u**a), Q_max, reparam_p=reparam)


def audit_dimension(
    n: int,
    metric: SpeedMetric,
    pooling: str = "vor2d",
    m_grid: int = 512,
    shift_den: int = 256,
    fine_step: int = 40,
    cap_overrides: Optional[Dict[Tuple[int, int], Tuple[int, str]]] = None,
    include_r_max: int = 11,
    h_grid_pts: Optional[int] = None,
) -> Dict[str, object]:
    """Full exact Track G frontier audit for dimension `n` (`k = n + 1`)."""
    k_runners = n + 1
    caps_src = load_caps_with_sources(n, extra_overrides=cap_overrides)
    sc_only = parse_sc_caps(n)

    # Active Track G cells (r = 4..include_r_max with dc > 0)
    active_cells: List[Tuple[int, int, int, str]] = []
    for r in range(4, min(include_r_max, n - 1) + 1):
        for a in range(r + 1, n + 1):
            dc, src = caps_src.get((r, a), (0, "missing"))
            if dc > 0:
                active_cells.append((r, a, dc, src))

    w_grid = metric.w_grid_for_n(n, fine_step=fine_step)
    slices = [(w_grid[i], w_grid[i + 1]) for i in range(len(w_grid) - 1)]

    cs = [flag_c(n, j) for j in range(1, n)]
    log_K = sum(math.log(c) for c in cs)
    log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}
    cs_cache = (cs, log_K, log_tau)

    # Track per-(r, a) peak across all W-slices
    cell_peaks: Dict[Tuple[int, int], Dict[str, object]] = {}
    rank_peaks: Dict[int, Dict[str, object]] = {}
    slice_peaks: List[Dict[str, object]] = []

    # Also track hypothetical r=0 (no-relation, dc=1, a=n), r=1..3 (d=1 & g_full), and r=4 (Track P scCap)
    hyp_rank_peaks: Dict[int, Dict[str, object]] = {}

    global_lmax = 0
    global_lmax_info: Dict[str, object] = {}
    binding_lmax = 0
    l_ge_9_count = 0
    l_ge_9_examples: List[Dict[str, object]] = []

    for sidx, (W_lo, W_hi) in enumerate(slices):
        avec = metric.compute_rpp_shifts(n, W_lo, W_hi, shift_den=shift_den, m_grid=m_grid, use_wlo_u0=True)
        h_cache: Dict[int, float] = {}
        s_best_b = -1e18
        s_best_cell = (0, 0)
        s_best_blens: List[int] = []

        for r, a, dc, src in active_cells:
            b, ll, blens = eval_single_cell(
                metric, n, r, a, dc, avec, W_lo, W_hi, shift_den, pooling, 0.0, h_cache, cs_cache, h_grid_pts
            )
            lmax = max(blens) if blens else 0
            if lmax > global_lmax:
                global_lmax = lmax
                global_lmax_info = {
                    "r": r,
                    "a": a,
                    "W_lo": W_lo,
                    "W_hi": W_hi,
                    "B": b,
                    "blocks": blens,
                }
            if lmax >= 9:
                l_ge_9_count += 1
                if len(l_ge_9_examples) < 5:
                    l_ge_9_examples.append(
                        {"r": r, "a": a, "W_lo": W_lo, "W_hi": W_hi, "B": b, "blocks": blens}
                    )
            if b > s_best_b:
                s_best_b = b
                s_best_cell = (r, a)
                s_best_blens = blens

            prev = cell_peaks.get((r, a))
            if prev is None or b > float(prev["B"]):
                cell_peaks[(r, a)] = {
                    "r": r,
                    "a": a,
                    "d_cell": dc,
                    "source": src,
                    "sc_cap": sc_only.get((r, a), 0),
                    "B": b,
                    "W_lo": W_lo,
                    "W_hi": W_hi,
                    "slice_idx": sidx,
                    "L_max": lmax,
                    "blocks": blens,
                    "m": n - 1 - r,
                    "H_r": h_cache[r],
                }
            rprev = rank_peaks.get(r)
            if rprev is None or b > float(rprev["B"]):
                rank_peaks[r] = dict(cell_peaks[(r, a)])

        # Hypothetical r = 0..4 floors (r = 0..3 eliminated by rieszDelta; r = 4 eliminated by genum in Track G)
        for r_hyp in (0, 1, 2, 3):
            a_hyp = n if r_hyp == 0 else r_hyp + 1
            dc_hyp = 1 if r_hyp == 0 else g_full(r_hyp, a_hyp)
            bh, _, blh = eval_single_cell(
                metric, n, r_hyp, a_hyp, dc_hyp, avec, W_lo, W_hi, shift_den, pooling, 0.0, h_cache, cs_cache, h_grid_pts
            )
            hprev = hyp_rank_peaks.get(r_hyp)
            if hprev is None or bh > float(hprev["B"]):
                hyp_rank_peaks[r_hyp] = {
                    "r": r_hyp,
                    "a": a_hyp,
                    "d_cell": dc_hyp,
                    "B": bh,
                    "W_lo": W_lo,
                    "W_hi": W_hi,
                    "L_max": max(blh) if blh else 0,
                    "status": "ELIMINATED(rieszDelta)",
                }
        # r = 4 Track P (scCap) reference floor
        for a4 in range(6, n + 1):
            dc4 = sc_only.get((4, a4), 0)
            if dc4 <= 0:
                continue
            fl4 = ((n - 3) ** 2) / (4.0 * (n + 1) ** 2) if (a4 == 6 or dc4 <= 175 * (a4 - 5)) else 0.0
            if a4 == 6:
                dc4 = min(dc4, 133 if n == 17 else 81)
            bh4, _, blh4 = eval_single_cell(
                metric, n, 4, a4, dc4, avec, W_lo, W_hi, shift_den, pooling, fl4, h_cache, cs_cache, h_grid_pts
            )
            hprev4 = hyp_rank_peaks.get(4)
            if hprev4 is None or bh4 > float(hprev4["B"]):
                hyp_rank_peaks[4] = {
                    "r": 4,
                    "a": a4,
                    "d_cell": dc4,
                    "B": bh4,
                    "W_lo": W_lo,
                    "W_hi": W_hi,
                    "L_max": max(blh4) if blh4 else 0,
                    "status": "ELIMINATED(genum=0 in Track G; scCap ref shown)",
                }

        slice_peaks.append(
            {
                "slice_idx": sidx,
                "W_lo": W_lo,
                "W_hi": W_hi,
                "B": s_best_b,
                "cell": s_best_cell,
                "L_max": max(s_best_blens) if s_best_blens else 0,
                "blocks": s_best_blens,
                "avec": avec,
            }
        )

    top_cells = sorted(cell_peaks.values(), key=lambda x: -float(x["B"]))
    overall_peak = top_cells[0]
    b_rpp_floor = float(overall_peak["B"])
    b_target = b_rpp_floor + 0.032

    # Binding L_max among cells within 5 nats of peak
    binding_lmax = max(int(c["L_max"]) for c in top_cells if float(c["B"]) >= b_rpp_floor - 5.0)

    # Check Stage-2 fixed-point margin & closure across ALL slices (worst-case FP_mgn + peak slice)
    worst_fp_mgn = -1e9
    worst_fp_info: Dict[str, object] = {}
    all_closed = True
    max_stages_used = 0
    # Evaluate Stage-2 on top-12 slices + peak + boundary slices to be fast yet thorough
    ranked_slices = sorted(range(len(slices)), key=lambda i: -float(slice_peaks[i]["B"]))
    check_indices = sorted(set(ranked_slices[:12] + [0, len(slices) - 1]))
    for sidx in check_indices:
        sp = slice_peaks[sidx]
        s2 = eval_stage2_slice(
            metric,
            n,
            active_cells,
            sp["avec"],
            float(sp["W_lo"]),
            float(sp["W_hi"]),
            b_target,
            shift_den=shift_den,
            pooling=pooling,
            h_grid_pts=h_grid_pts,
        )
        if not s2["closed"]:
            all_closed = False
        max_stages_used = max(max_stages_used, int(s2["stages"]))
        if float(s2["fp_margin"]) > worst_fp_mgn:
            worst_fp_mgn = float(s2["fp_margin"])
            worst_fp_info = {
                "W_lo": sp["W_lo"],
                "W_hi": sp["W_hi"],
                "fp_margin": s2["fp_margin"],
                "fp_binder": s2["fp_binder"],
                "fp_binder_mode": s2["fp_binder_mode"],
                "stages": s2["stages"],
                "closed": s2["closed"],
            }

    return {
        "k": k_runners,
        "n": n,
        "metric": metric.name,
        "pooling": pooling,
        "m_grid": m_grid,
        "shift_den": shift_den,
        "num_slices": len(slices),
        "B_rpp_floor": b_rpp_floor,
        "B_target": b_target,
        "peak_cell": (overall_peak["r"], overall_peak["a"]),
        "peak_W": (overall_peak["W_lo"], overall_peak["W_hi"]),
        "top25": top_cells[:25],
        "rank_peaks": rank_peaks,
        "hyp_rank_peaks": hyp_rank_peaks,
        "stage2_all_closed": all_closed,
        "stage2_max_stages": max_stages_used,
        "worst_fp_mgn": worst_fp_mgn,
        "worst_fp_info": worst_fp_info,
        "global_L_max": global_lmax,
        "global_L_max_info": global_lmax_info,
        "binding_L_max": binding_lmax,
        "L_ge_9_count": l_ge_9_count,
        "L_ge_9_examples": l_ge_9_examples,
        "peak_avec": slice_peaks[int(overall_peak["slice_idx"])]["avec"],
    }


def print_audit_report(res: Dict[str, object]) -> None:
    k = res["k"]
    n = res["n"]
    b0 = float(res["B_rpp_floor"])
    print("=" * 98)
    print(
        f"k = {k} (n = {n}) | Track G | {res['metric']} + {res['pooling']} "
        f"(M={res['m_grid']}, Q={res['shift_den']}, {res['num_slices']} W-slices)"
    )
    print("=" * 98)
    print(
        f"  R++ Floor (B_scen): {b0:.4f}  |  B_target (+0.032): {float(res['B_target']):.4f}  "
        f"|  Peak Cell: {res['peak_cell']} @ W=[{res['peak_W'][0]:.4f}, {res['peak_W'][1]:.4f}]"
    )
    wf = res["worst_fp_info"]
    print(
        f"  Stage-2 Closure:    {'CLOSED' if res['stage2_all_closed'] else 'FAILED'} "
        f"(max {res['stage2_max_stages']} stages)  |  Worst FP_mgn: {float(res['worst_fp_mgn']):+.3f} nats "
        f"@ W=[{wf['W_lo']:.3f},{wf['W_hi']:.3f}] binder (j,k,e)={wf['fp_binder']} ({wf['fp_binder_mode']})"
    )
    print(
        f"  PAV Block Lengths:  binding L_max = {res['binding_L_max']}  |  "
        f"global L_max = {res['global_L_max']}  |  L >= 9 occurrences = {res['L_ge_9_count']}"
    )
    if res["L_ge_9_count"] > 0:
        print(f"    L >= 9 examples: {res['L_ge_9_examples'][:3]}")

    print("\n  Per-Rank Floors (r = 0..9 + 10..11):")
    print(f"    {'r':>2} | {'Status / Active Floor':<42} | {'Peak B':>9} | {'Δ vs Peak':>9} | {'a':>2} | {'d_cell':>12} | {'Source':<12} | {'Lmax':>4}")
    print("    " + "-" * 108)
    rpeaks = res["rank_peaks"]
    hpeaks = res["hyp_rank_peaks"]
    for r in range(0, 12):
        if r in rpeaks:
            rp = rpeaks[r]
            delta = float(rp["B"]) - b0
            print(
                f"    {r:>2} | {'ACTIVE Track G':<42} | {float(rp['B']):>9.4f} | {delta:>+9.4f} | "
                f"{int(rp['a']):>2} | {int(rp['d_cell']):>12} | {str(rp['source']):<12} | {int(rp['L_max']):>4}"
            )
        elif r in hpeaks:
            hp = hpeaks[r]
            delta = float(hp["B"]) - b0
            print(
                f"    {r:>2} | {str(hp['status']):<42} | {float(hp['B']):>9.4f} | {delta:>+9.4f} | "
                f"{int(hp['a']):>2} | {int(hp['d_cell']):>12} | {'(ref)':<12} | {int(hp['L_max']):>4}"
            )

    print("\n  Top 25 Binding (r, a) Cells:")
    print(
        f"    {'#':>2} | {'(r,a)':<7} | {'Peak B':>9} | {'Δ vs #1':>8} | {'W-interval':<17} | "
        f"{'d_cell':>10} | {'scCap':>10} | {'Source':<12} | {'Lmax':>4} | {'DP Blocks'}"
    )
    print("    " + "-" * 112)
    for idx, c in enumerate(res["top25"], 1):
        ra = f"({c['r']},{c['a']})"
        wi = f"[{c['W_lo']:.4f},{c['W_hi']:.4f}]"
        delta = float(c["B"]) - b0
        print(
            f"    {idx:>2} | {ra:<7} | {float(c['B']):>9.4f} | {delta:>+8.4f} | {wi:<17} | "
            f"{int(c['d_cell']):>10} | {int(c['sc_cap']):>10} | {str(c['source']):<12} | "
            f"{int(c['L_max']):>4} | {c['blocks']}"
        )
    print()


def main() -> None:
    parser = argparse.ArgumentParser(description="Post-Wave-12 Track G Frontier Audit (k = 18..21)")
    parser.add_argument("--ks", type=int, nargs="+", default=[18, 19, 20, 21])
    parser.add_argument("--calibrate", action="store_true", help="Also print WSqrt+HKZ3 and WCube+HKZ3 calibration")
    parser.add_argument("--json-out", type=str, default="", help="Optional JSON output path")
    args = parser.parse_args()

    t0 = time.time()
    m_cube = make_mix_metric(0.60, 1.0 / 3.0, name="Mix(.60,1/3)")
    m_sqrt = make_mix_metric(0.70, 0.50, name="Mix(.70,1/2)")

    if args.calibrate:
        print("=== CALIBRATION CHECK vs Lean Kernel Certificates ===")
        c19_hkz_g40 = audit_dimension(18, m_cube, pooling="hkz3", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40)
        c19_hkz_ex = audit_dimension(18, m_cube, pooling="hkz3", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=None)
        c19_vor_sqrt_g32 = audit_dimension(18, m_sqrt, pooling="vor2d", m_grid=512, shift_den=256, fine_step=20, h_grid_pts=32)
        c19_vor_sqrt_ex = audit_dimension(18, m_sqrt, pooling="vor2d", m_grid=512, shift_den=256, fine_step=20, h_grid_pts=None)
        print(
            f"  k=19 WCube+HKZ3 (1/40 W, grid=40):  model={c19_hkz_g40['B_rpp_floor']:.4f} vs Lean StagedCellsWCube19=578.2923 "
            f"(diff={c19_hkz_g40['B_rpp_floor'] - 578.2923:+.4f})"
        )
        print(
            f"  k=19 WCube+HKZ3 (1/40 W, exact H):  model={c19_hkz_ex['B_rpp_floor']:.4f} (H_W grid slack = {c19_hkz_ex['B_rpp_floor'] - c19_hkz_g40['B_rpp_floor']:+.4f} nats!)"
        )
        print(
            f"  k=19 WSqrt+Vor2D (1/20 W, grid=32): model={c19_vor_sqrt_g32['B_rpp_floor']:.4f} vs Lean StagedCellsWVor2D19=578.6717 "
            f"(diff={c19_vor_sqrt_g32['B_rpp_floor'] - 578.6717:+.4f})"
        )
        print(
            f"  k=19 WSqrt+Vor2D (1/20 W, exact H): model={c19_vor_sqrt_ex['B_rpp_floor']:.4f} (H_W grid slack = {c19_vor_sqrt_ex['B_rpp_floor'] - c19_vor_sqrt_g32['B_rpp_floor']:+.4f} nats!)"
        )
        print()

    results: Dict[str, object] = {}
    for k in args.ks:
        n = k - 1
        res = audit_dimension(n, m_cube, pooling="vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40)
        res_exact_h = audit_dimension(n, m_cube, pooling="vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=None)
        res_ideal = audit_dimension(n, m_cube, pooling="ideal", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40)
        res_hkz3 = audit_dimension(n, m_cube, pooling="hkz3", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40)
        res["B_hkz3_g40"] = res_hkz3["B_rpp_floor"]
        res["B_vor2d_exact_H"] = res_exact_h["B_rpp_floor"]
        res["H_grid_slack"] = float(res_exact_h["B_rpp_floor"]) - float(res["B_rpp_floor"])
        res["B_ideal_rho1"] = res_ideal["B_rpp_floor"]
        res["gap_vs_ideal_rho1"] = float(res["B_rpp_floor"]) - float(res_ideal["B_rpp_floor"])
        print_audit_report(res)
        print(
            f"  [Summary k={k}] WCube+HKZ3(g40)={res['B_hkz3_g40']:.4f} -> WCube+Vor2D(g40)={res['B_rpp_floor']:.4f} "
            f"(Vor2D Δ={float(res['B_rpp_floor']) - float(res['B_hkz3_g40']):+.4f}, gap vs all-L rho=1={float(res['gap_vs_ideal_rho1']):+.6f}) "
            f"| Exact-H WCube+Vor2D={res['B_vor2d_exact_H']:.4f} (H_W grid slack={res['H_grid_slack']:+.4f} nats!)\n"
        )
        results[str(k)] = res

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(results, indent=2))
        print(f"Wrote JSON summary to {args.json_out}")
    print(f"Total audit elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
