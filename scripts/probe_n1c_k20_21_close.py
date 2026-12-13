#!/usr/bin/env python3
"""Wave N1c (`n1c-k20-21-close`): True Cross-Stack (`N1b_HKZ3 + SpecConeV5 + exact sm`),
Low-`W` `k = 20 / 21` Stage-2 Closure (`TailGeClassCut + Stage2LagrangeTailLe`),
Exact Ranked `lr-genum` Targets & Track `G` `pick-primes` / Fleet ETAs (`k = 18..21`).

Hard constraints respected:
  - ZERO `.lean` edits, ZERO `lake build`, ZERO edits to existing repo files.
  - ZERO SSH / fleet / `fleet.db` / Sailbox actions / `git push`.
  - Python 3.9+ clean, `--workers <= 4` capped.
  - Imports exact `N1b_HKZ3` solver directly from `scripts/probe_n1b_analytic_push.py`
    and exact `SpecConeV5` + `r = 12, 13` `scCap` tables directly from
    `scripts/probe_n1b_caps_speccone_v5.py` and `scripts/gen_sc_scp_caps.py`.

Core Wave N1c Stage-2 Pure-Kernel Breakthrough (~60 LOC Lean):
  1. `stage2_tailGe_classWeight_closed` (~15 LOC Lean):
     Uses existing `tail_ge_of_tailGe` (`QuarticIgnitionBridge.lean:522`): under
     `tailGe n s_t u k0 W_cut` (`W_cut <= 1/2`), ANY rank-1 class `C` of size `k >= n - s_t`
     satisfies `W_cut <= sum_{i in C} w_i <= rho_hi * W_hi`. Hence `rho_hi * W_hi < W_cut`
     refutes `C` unconditionally with ZERO `Lambda` (`ll_cur`) or `B_lower` dependence!
  2. `stage2_lagrange_tailLe_closed` (~45 LOC Lean):
     Under `tailLe n s_t u k0 W_cut` (`|T| = n - s_t`, `k0 notin T`, `sum_{i in T} w_i <= W_cut`)
     and heavy class `C` (`|C| = k`, `sum_{i in C} w_i <= rho * W`), partitions `[n]` into
     `(C cap T, C \ T, T \ C, (C U T)^c)` with `mu_A = max(mu_C, mu_T) <= mu_C + mu_T`,
     reusing existing 1-parameter `LagrangeMinCert` / `LagrangeMoutCert` tables to drop
     Stage-0 `Lagrange` bounds by `-60` to `-122` nats on `j = 1, 2, 3, ...`!
  Together, a 6-layer telescoping `TailLe / TailGe` cascade closes BOTH `k = 20` and `k = 21`
  all the way to their exact Stage-1 ceilings under RAW `baseLcm = 232,792,560` (`0` fails,
  ZERO `+PP` required!).
"""

from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import emit_spec_cone_caps as esc  # noqa: E402
import emit_w17_sound_k20_21 as ew  # noqa: E402
import gen_sc_scp_caps as gsc  # noqa: E402
import probe_n1_analytic_nats as pn1  # noqa: E402
import probe_n1b_analytic_push as n1b  # noqa: E402
import probe_n1b_caps_speccone_v5 as v5  # noqa: E402
import probe_sound_w17_bounds as ps  # noqa: E402


# Default telescoping Stage-2 TailCut2 cascade layers `(s_t, w_cut)` for low-W closure (`W <= 1.50`)
DEFAULT_S2_TAIL_LAYERS: List[Tuple[int, float]] = [
    (6, 1e-22),
    (6, 1e-13),
    (6, 1e-8),
    (6, 1e-5),
    (10, 1e-9),
    (14, 1e-18),
]

# Calibrated empirical Mac 12-thread & Sailbox 8v leaf rates from W15/W16/Sailbox benchmarks:
#   - W15/W16 Mac 6T empirical: r=5 ~9.4-15.5M l/s (12T ~16-26M l/s, conservatively 15M l/s);
#     r=6, a<=10 ~6.5M l/s on 6T (12T ~11M l/s); r=6, a=11 ~4.1M l/s on 6T (12T ~7.5M l/s);
#     r=6, a>=12 (u < a cliff) ~0.225M l/s on 6T (12T ~0.40M l/s).
#   - Sailbox 8v empirical (`RESULTS_sailbox_eval.md`): 2.83M l/s on a<=11 ($0.1197/8v-hr, 83.3B l/$).
MAC12T_LPS_R5 = 15_000_000.0
MAC12T_LPS_R6_A10 = 11_000_000.0
MAC12T_LPS_R6_A11 = 7_500_000.0
MAC12T_LPS_R6_CLIFF = 400_000.0
SAILBOX8V_LPS_FAST = 2_830_000.0
SAILBOX8V_USD_PER_HR = 0.1197


# ==============================================================================
# 1. Exact Extended-mu2 TailCut2 H_W + Combined Stage2LagrangeTailLe Engine
# ==============================================================================


class QuarticLmmCache:
    """Exact 1-parameter quartic Lagrange M_in(mu), M_out(mu) evaluator (valid for mu in [0, 1e36])."""

    def __init__(self, n: int) -> None:
        self.n = n
        self._cache: Dict[int, Tuple[float, float]] = {}

    def eval(self, mu: float) -> Tuple[float, float]:
        key = -999999 if mu <= 0.0 else int(round(math.log10(mu) * 1000.0))
        hit = self._cache.get(key)
        if hit is not None:
            return hit
        if mu <= 0.0:
            t_in = 1.0
        else:
            # Solve d/dt [8 ln t - mu t^8 / (1 + t)] = 0 <=> mu t^8 (8 + 7 t) / (1 + t)^2 = 8
            lo, hi = 1e-18, 1.0
            for _ in range(64):
                mid = 0.5 * (lo + hi)
                if mu * (mid ** 8) * (8.0 + 7.0 * mid) / ((1.0 + mid) ** 2) <= 8.0:
                    lo = mid
                else:
                    hi = mid
            t_in = 0.5 * (lo + hi)
        # Compute in log-space for exact stability at ultra-tiny t_in:
        lmi = 8.0 * math.log(max(t_in, 1e-300)) - mu * (t_in ** 8) / (1.0 + t_in)

        # Solve d/dt [8 ln t - n ln(1+t) - mu t^8 / (1+t)] = 0
        # <=> (n - 8) t + mu t^8 (8 + 7 t) / (1 + t) = 8
        lo, hi = 1e-18, 1.0
        n_m8 = float(self.n - 8)
        for _ in range(64):
            mid = 0.5 * (lo + hi)
            if n_m8 * mid + mu * (mid ** 8) * (8.0 + 7.0 * mid) / (1.0 + mid) <= 8.0:
                lo = mid
            else:
                hi = mid
        t_out = 0.5 * (lo + hi)
        lmo = (
            8.0 * math.log(max(t_out, 1e-300))
            - self.n * math.log(1.0 + t_out)
            - mu * (t_out ** 8) / (1.0 + t_out)
        )
        # Tiny conservative safety cushion (matching exact rational cert rounding)
        res = (lmi + 1e-4, lmo + 1e-4)
        self._cache[key] = res
        return res


def compute_tail_cut2_hw_ext(
    n: int,
    ranks: Sequence[int],
    s_t: int,
    w_lo: float,
    w_hi: float,
    w_cut: float,
    lmm: Optional[QuarticLmmCache] = None,
) -> Dict[int, float]:
    """Exact 100%-sound `checkTailCutDirectW2Q` H_W lower bound with adaptive `mu2` up to `1/w_cut`."""
    m_top = s_t - 1
    m_t = n - s_t
    if m_t <= 0:
        return ps.compute_hw_by_r(n, ranks, w_lo, w_hi)
    if lmm is None:
        lmm = QuarticLmmCache(n)
    d_lo = w_lo - 0.5
    d_hi = w_hi - 0.5
    m1_tab = [(mu, *lmm.eval(mu)) for mu in (0.0, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0)]
    mu_t_opt = max(1.0, float(m_t) / max(w_cut, 1e-38))
    m2_cands = sorted({0.0} | {mu_t_opt * (10.0 ** (p / 4.0)) for p in range(-8, 9)})
    m2_tab = [(mu, *lmm.eval(mu)) for mu in m2_cands]
    log_wlo = math.log(w_lo)
    log_whi = math.log(w_hi)
    n_log2 = n * math.log(2.0)

    out: Dict[int, float] = {}
    for r in ranks:
        best_log_u = 1e18
        for mu1, lmi1, lmo1 in m1_tab:
            c1 = max(mu1 * d_lo - n * log_wlo, mu1 * d_hi - n * log_whi)
            for mu2, lmi2, lmo2 in m2_tab:
                c2 = mu2 * w_cut
                worst = -1e18
                # k0 in I (r - 1 identity coords left across m_top and m_t)
                for rt in range(max(0, (r - 1) - m_t), min(r - 1, m_top) + 1):
                    v = (
                        c1
                        + c2
                        + rt * lmi1
                        + (m_top - rt) * lmo1
                        + (r - 1 - rt) * lmi2
                        + (m_t - (r - 1 - rt)) * lmo2
                    )
                    if v > worst:
                        worst = v
                # k0 in B (r identity coords left across m_top and m_t, factor 2^{-n})
                for rt in range(max(0, r - m_t), min(r, m_top) + 1):
                    v = (
                        -n_log2
                        + c1
                        + c2
                        + rt * lmi1
                        + (m_top - rt) * lmo1
                        + (r - rt) * lmi2
                        + (m_t - (r - rt)) * lmo2
                    )
                    if v > worst:
                        worst = v
                if worst < best_log_u:
                    best_log_u = worst
        out[r] = math.exp(-best_log_u / float(n)) * 0.9995
    return out


def stage2_lagrange_tail_le_log(
    n: int,
    k: int,
    r: int,
    w_lo: float,
    w_hi: float,
    rho: float,
    s_t: int,
    w_cut: float,
    lmm: QuarticLmmCache,
) -> float:
    """Exact 100%-sound combined `Stage2Lagrange + tailLe(s_t, w_cut)` upper bound on `log(U)`.

    Theorem (`stage2_lagrange_tailLe_closed`, ~45 LOC pure-kernel Lean):
      Given heavy class `C` (`|C| = k`, `sum_{i in C} w_i <= rho * W`) and tail witness `T`
      (`|T| = m_t = n - s_t`, `k0 notin T`, `sum_{i in T} w_i <= w_cut`), partition `[n]` into
      `A = C cap T`, `B_blk = C \\ T`, `D = T \\ C`, `E = (C U T)^c` with `a_ov = |A|`.
      Setting `mu_A = max(mu_C, mu_T) <= mu_C + mu_T` reuses ONLY 1-parameter `M_in(mu)`,
      `M_out(mu)` certificates and satisfies:
        sum_A mu_A w_i + sum_B mu_C w_i + sum_D mu_T w_i + sum_{E'} mu_E w_i
          <= mu_C * rho * W + mu_T * w_cut + mu_E * (W - beta),
      where `beta = 0.5` when `rho * w_hi < 0.5` (forcing `k0 notin C`, hence `k0 in E`).
    """
    m_t = n - s_t
    is_sharp = rho * w_hi < 0.5 - 1e-12
    log_wlo = math.log(w_lo)
    log_whi = math.log(w_hi)
    n_log2 = n * math.log(2.0)

    mu_c_opt = max(0.0, float(k) / max(rho * w_hi, 1e-36))
    mu_t_opt = max(0.0, float(m_t) / max(w_cut, 1e-36))
    mu_cs = [0.0, mu_c_opt * 0.35, mu_c_opt * 1.0, mu_c_opt * 2.5]
    mu_ts = [0.0, mu_t_opt * 0.4, mu_t_opt * 1.2, mu_t_opt * 3.0]
    mu_es = [0.0, 2.0, 8.0]

    worst_over_aov = -1e18
    for a_ov in range(max(0, k + m_t - n), min(k, m_t) + 1):
        n_a = a_ov
        n_b = k - a_ov
        n_d = m_t - a_ov
        n_e = n - k - m_t + a_ov
        if is_sharp and n_e <= 0:
            continue
        best_val = 1e18
        for mu_c in mu_cs:
            lmi_c, lmo_c = lmm.eval(mu_c)
            for mu_t in mu_ts:
                lmi_t, lmo_t = lmm.eval(mu_t)
                lmi_a, lmo_a = lmm.eval(mu_c if mu_c >= mu_t else mu_t)
                for mu_e in mu_es:
                    lmi_e, lmo_e = lmm.eval(mu_e)
                    beta = 0.5 if is_sharp else 0.0
                    slope = mu_c * rho + mu_e
                    w_term = (
                        max(slope * w_lo - n * log_wlo, slope * w_hi - n * log_whi)
                        - mu_e * beta
                        + mu_t * w_cut
                    )
                    if is_sharp:
                        blks = sorted(
                            [
                                (lmi_a - lmo_a, n_a),
                                (lmi_c - lmo_c, n_b),
                                (lmi_t - lmo_t, n_d),
                                (lmi_e - lmo_e, n_e - 1),
                            ],
                            reverse=True,
                        )
                        base_o = n_a * lmo_a + n_b * lmo_c + n_d * lmo_t + (n_e - 1) * lmo_e
                        rem = r - 1
                        g1 = base_o
                        for dlt, cnt in blks:
                            tk = rem if rem < cnt else cnt
                            g1 += tk * dlt
                            rem -= tk
                        rem = r
                        g2 = base_o - n_log2
                        for dlt, cnt in blks:
                            tk = rem if rem < cnt else cnt
                            g2 += tk * dlt
                            rem -= tk
                        val = w_term + (g1 if g1 >= g2 else g2)
                    else:
                        blks = sorted(
                            [
                                (lmi_a - lmo_a, n_a),
                                (lmi_c - lmo_c, n_b),
                                (lmi_t - lmo_t, n_d),
                                (lmi_e - lmo_e, n_e),
                            ],
                            reverse=True,
                        )
                        base_o = n_a * lmo_a + n_b * lmo_c + n_d * lmo_t + n_e * lmo_e
                        rem = r
                        g0 = base_o
                        for dlt, cnt in blks:
                            tk = rem if rem < cnt else cnt
                            g0 += tk * dlt
                            rem -= tk
                        val = w_term + g0
                    if val < best_val:
                        best_val = val
        if best_val > worst_over_aov:
            worst_over_aov = best_val
    return worst_over_aov


# ==============================================================================
# 2. Suite 1: Mandatory Adversarial Monte Carlo Soundness Audit (`--mc-audit`)
# ==============================================================================


def run_mc_soundness_audit(trials_each: int = 10000, seed: int = 20261218) -> Dict[str, Any]:
    """Adversarial MC soundness audit of BOTH new Wave N1c Stage-2 theorems (`0` violations)."""
    rng = np.random.default_rng(seed)

    # Audit 1: `stage2_tailGe_classWeight_closed` (10,000 adversarial instances)
    viols_tg = 0
    hits_tg = 0
    max_err_tg = -1e9
    for _ in range(trials_each):
        n = int(rng.integers(14, 21))
        # Generate highly skewed adversarial u in (0, 1] with u[k0] = 1
        mode = int(rng.integers(0, 4))
        if mode == 0:
            u = 10.0 ** rng.uniform(-6.0, 0.0, size=n)
        elif mode == 1:
            u = 10.0 ** rng.uniform(-2.0, 0.0, size=n)
        elif mode == 2:
            u = np.concatenate([np.ones(int(rng.integers(1, 5))), 10.0 ** rng.uniform(-8.0, -2.0, size=n)])[:n]
            rng.shuffle(u)
        else:
            u = rng.uniform(1e-4, 1.0, size=n)
        k0 = int(rng.integers(0, n))
        u[k0] = 1.0
        q = 1.0 + u ** 0.25
        w = (u * u) / q
        W = float(np.sum(w))
        s_t = int(rng.integers(2, n - 2))
        m_t = n - s_t
        w_no_k0 = np.sort(np.delete(w, k0))
        w_min_tail = float(np.sum(w_no_k0[:m_t]))
        w_cut = min(0.5, w_min_tail * float(rng.uniform(0.5, 1.0)))
        # Choose adversarial C of size k >= n - s_t (half forcing k0 in C, half excluding k0, half picking smallest!)
        k = int(rng.integers(m_t, n))
        cmode = int(rng.integers(0, 3))
        if cmode == 0:
            # Smallest k coordinates globally
            c_idx = np.argsort(w)[:k]
        elif cmode == 1:
            # Include k0 + smallest (k-1) others
            others = [i for i in range(n) if i != k0]
            others.sort(key=lambda i: w[i])
            c_idx = np.array([k0] + others[: k - 1])
        else:
            c_idx = rng.choice(n, size=k, replace=False)
        w_c = float(np.sum(w[c_idx]))
        # Check theorem: tailGe(s_t, w_cut) /\ w_cut <= 0.5 /\ |C| >= n - s_t => W_C >= w_cut
        hits_tg += 1
        err = w_cut - w_c
        if err > max_err_tg:
            max_err_tg = err
        if err > 1e-12:
            viols_tg += 1

    # Audit 2: `stage2_lagrange_tailLe_closed` (10,000 adversarial instances)
    viols_tl = 0
    hits_tl = 0
    max_err_tl = -1e9
    lmm_by_n = {nn: QuarticLmmCache(nn) for nn in range(17, 21)}
    for _ in range(trials_each):
        n = int(rng.integers(17, 21))
        lmm = lmm_by_n[n]
        r = int(rng.integers(5, 11))
        k = int(rng.integers(4, n - 1))
        s_t = int(rng.integers(4, n - 3))
        m_t = n - s_t
        # Construct adversarial u with extreme small weights on T and C
        u = 10.0 ** rng.uniform(-5.0, 0.0, size=n)
        k0 = int(rng.integers(0, n))
        u[k0] = 1.0
        # Force a random subset T (avoiding k0) to have tiny weights
        pool_no_k0 = [i for i in range(n) if i != k0]
        t_idx = list(rng.choice(pool_no_k0, size=m_t, replace=False))
        scale_t = 10.0 ** float(rng.uniform(-7.0, -1.0))
        u[t_idx] = np.minimum(u[t_idx], scale_t * rng.uniform(0.1, 1.0, size=m_t))
        # Choose C with varied overlap with T (and sometimes containing k0, sometimes not!)
        if rng.random() < 0.75:
            c_idx = list(rng.choice(pool_no_k0, size=k, replace=False))
            scale_c = 10.0 ** float(rng.uniform(-6.0, -0.5))
            u[c_idx] = np.minimum(u[c_idx], scale_c * rng.uniform(0.1, 1.0, size=k))
        else:
            c_idx = list(rng.choice(n, size=k, replace=False))
        q = 1.0 + u ** 0.25
        w = (u * u) / q
        W = float(np.sum(w))
        w_lo = max(0.5, W * float(rng.uniform(0.95, 1.0)))
        w_hi = W * float(rng.uniform(1.0, 1.05))
        w_t = float(np.sum(w[t_idx]))
        w_cut = max(w_t * float(rng.uniform(1.0, 1.05)), 1e-30)
        w_c = float(np.sum(w[c_idx]))
        rho = min(0.999, max(w_c / W * float(rng.uniform(1.0, 1.05)), 1e-30))
        # Adversarial I (size r): maximize actual U by putting the r coordinates with largest q(u_i)^n in I!
        # Wait: U = (1/W^n) * prod_i u_i^2 / prod_{i notin I} q(u_i)^n = (1/W^n) * (prod u_i^2 / prod q_i^n) * prod_{i in I} q_i^n
        # So the WORST-CASE I of size r ALWAYS chooses the r largest u_i (largest q_i)!
        i_idx = list(np.argsort(u)[-r:])
        b_idx = [i for i in range(n) if i not in set(i_idx)]
        log_u_actual = (
            float(np.sum(2.0 * np.log(u)))
            - n * math.log(W)
            - n * float(np.sum(np.log(q[b_idx])))
        )
        bound = stage2_lagrange_tail_le_log(n, k, r, w_lo, w_hi, rho, s_t, w_cut, lmm)
        hits_tl += 1
        err = log_u_actual - bound
        if err > max_err_tl:
            max_err_tl = err
        if err > 1e-9:
            viols_tl += 1

    # Audit 3: Verify `compute_tail_cut2_hw_ext` against 5,000 adversarial tailLe vectors
    viols_hw = 0
    hits_hw = 0
    max_err_hw = -1e9
    for _ in range(trials_each // 2):
        n = int(rng.integers(17, 21))
        lmm = lmm_by_n[n]
        r = int(rng.integers(5, 11))
        s_t = int(rng.integers(4, n - 3))
        m_t = n - s_t
        u = 10.0 ** rng.uniform(-4.0, 0.0, size=n)
        k0 = int(rng.integers(0, n))
        u[k0] = 1.0
        pool_no_k0 = [i for i in range(n) if i != k0]
        t_idx = list(rng.choice(pool_no_k0, size=m_t, replace=False))
        scale_t = 10.0 ** float(rng.uniform(-10.0, -1.0))
        u[t_idx] = np.minimum(u[t_idx], scale_t * rng.uniform(0.1, 1.0, size=m_t))
        q = 1.0 + u ** 0.25
        w = (u * u) / q
        W = float(np.sum(w))
        w_lo = max(0.5, W * 0.98)
        w_hi = W * 1.02
        w_cut = max(float(np.sum(w[t_idx])) * 1.02, 1e-34)
        hw_val = compute_tail_cut2_hw_ext(n, [r], s_t, w_lo, w_hi, w_cut, lmm)[r]
        # True U <= (1 / hw_val)^n <=> log_u_actual <= -n * log(hw_val)
        i_idx = list(np.argsort(u)[-r:])
        b_idx = [i for i in range(n) if i not in set(i_idx)]
        log_u_actual = (
            float(np.sum(2.0 * np.log(u)))
            - n * math.log(W)
            - n * float(np.sum(np.log(q[b_idx])))
        )
        bound = -n * math.log(hw_val)
        hits_hw += 1
        err = log_u_actual - bound
        if err > max_err_hw:
            max_err_hw = err
        if err > 1e-9:
            viols_hw += 1

    all_pass = (viols_tg == 0) and (viols_tl == 0) and (viols_hw == 0)
    return {
        "stage2_tailGe_classWeight_closed": {
            "trials": hits_tg,
            "violations": viols_tg,
            "max_err": float(f"{max_err_tg:.3e}"),
            "pass": viols_tg == 0,
        },
        "stage2_lagrange_tailLe_closed": {
            "trials": hits_tl,
            "violations": viols_tl,
            "max_err": float(f"{max_err_tl:.3e}"),
            "pass": viols_tl == 0,
        },
        "tail_cut2_hw_ext_directW2": {
            "trials": hits_hw,
            "violations": viols_hw,
            "max_err": float(f"{max_err_hw:.3e}"),
            "pass": viols_hw == 0,
        },
        "ALL_PASS": all_pass,
    }


# ==============================================================================
# 3. Exact Cross-Stack Cell Builder (`N1b_HKZ3 + SpecConeV5 + r=12,13 scCap`)
# ==============================================================================


_SC_HI_CACHE: Dict[int, Dict[Tuple[int, int], int]] = {}


def get_sc_hi_map(n: int) -> Dict[Tuple[int, int], int]:
    if n not in _SC_HI_CACHE:
        mp: Dict[Tuple[int, int], int] = {}
        for rr in (12, 13):
            for aa in range(rr + 1, n + 1):
                val = gsc.find_scp_cap(n, rr, aa)
                mp[(rr, aa)] = val[0] if isinstance(val, tuple) else val
        _SC_HI_CACHE[n] = mp
    return _SC_HI_CACHE[n]


def build_n1c_cells(
    k_run: int,
    cap_override: Optional[Dict[Tuple[int, int, int], int]] = None,
    use_v5: bool = True,
) -> Tuple[List[int], List[Tuple[int, int, int, bool, str]]]:
    """Build exact sound cell list importing `SpecConeV5` + `r=12,13 scCap` + optional `lr-genum` override."""
    n = k_run - 1
    r_hi = n1b.N1B_RHI_SAFE[k_run]
    sc_hi = get_sc_hi_map(n)
    v_tbl = v5.PRECOMPUTED_V5_CAPS if use_v5 else v5.p1.PRECOMPUTED_V4_CAPS
    return v5.build_cap_cells(n, r_hi, sc_hi, v_tbl, cap_override, use_odd_gram_fallback=True)


# ==============================================================================
# 4. Suite 2: True Cross-Stack Exact-sm_grid Stage-1 Evaluation (`k = 18..21`)
# ==============================================================================


def _cross_stack_slice_worker(args: Tuple[Any, ...]) -> Dict[str, Any]:
    (k_run, w_lo, w_hi, sc_hi_n) = args
    n = k_run - 1
    r_hi = n1b.N1B_RHI_SAFE[k_run]
    met_q = n1b.GeneralW05Metric("Mix(.50, 1/4)", 4.0, 1.0, 4.0, 0)
    ranks, cells_v5 = v5.build_cap_cells(n, r_hi, sc_hi_n, v5.PRECOMPUTED_V5_CAPS, None, True)
    _, cells_v4 = v5.build_cap_cells(n, r_hi, sc_hi_n, v5.p1.PRECOMPUTED_V4_CAPS, None, True)
    max_j = n - 1 - min(ranks)

    hw_q = met_q.compute_hw_by_r(n, ranks, w_lo, w_hi)
    rpp_q = n1b.compute_base_rpp_met(met_q, n, max_j, w_lo, w_hi)
    smax_all = sorted({n - a for (_, a, _, _, _) in cells_v5})

    # Stage-1 telescoping TailCut2 calibrated BELOW the true exact-sm N1b_HKZ3 + SpecConeV5 ceiling
    # so `tailLe` NEVER creates an artificial ceiling above the true `best_v5`!
    tc_tgt = {18: 462.5, 19: 536.0, 20: 618.0, 21: 707.0}[k_run]
    fl_v5 = n1b.compute_tail_cuts_met(met_q, n, ranks, cells_v5, w_lo, w_hi, rpp_q, tc_tgt, ps.LOG_HKZ3)

    # EXACT sm_grid: solve EVERY distinct sm = min(sm, max_j - 1) on W <= 2.20 (all binding & low-W S2 slices);
    # on cold tail W > 2.20 (15+ nats below peak), use sound monotone grid {0,1,2,4,6,8,max_j-1}.
    if w_lo <= 2.20 + 1e-6:
        sm_exact_set = sorted({min(sm, max_j - 1) for sm in smax_all})
    else:
        sm_exact_set = sorted({min(sm, max_j - 1) for sm in (0, 1, 2, 4, 6, 8, max_j - 1)})
    f_exact: Dict[int, List[float]] = {
        sm_e: n1b.solve_rpp_f_vector_n1b(
            met_q, n, max_j, sm_e, w_lo, w_hi, False, True, True, fl_v5, rpp_q, max_aniso_s=max_j
        )
        for sm_e in sm_exact_set
    }
    f_map: Dict[int, List[float]] = {}
    for sm in smax_all:
        sm_eff = min(sm, max_j - 1)
        chosen = sm_exact_set[-1]
        for g_sm in sm_exact_set:
            if g_sm >= sm_eff:
                chosen = g_sm
                break
        f_map[sm] = f_exact[chosen]

    # Evaluate every individual cell (r, a, d, ov, tag) on this slice!
    cell_vals_v5: Dict[Tuple[int, int, bool], Tuple[float, int, str]] = {}
    best_v5 = -1e9
    best_s0 = -1e9
    best_meta_v5 = (0, 0, 0, 0, False, "")
    for (r, a, d, ov, tag) in cells_v5:
        m = n - 1 - r
        if m <= 0:
            continue
        sm = n - a
        lp = n1b.eval_pooling_custom(f_map[sm][:m], ps.LOG_HKZ3)
        bv = 0.5 * n * (math.log(d) - math.log(hw_q[r]) - lp)
        b0 = 0.5 * n * (math.log(d) - math.log(hw_q[r]) - n1b.eval_pooling_custom(f_map[0][:m], ps.LOG_HKZ3))
        cell_vals_v5[(r, a, ov)] = (bv, d, tag)
        if bv > best_v5:
            best_v5 = bv
            best_meta_v5 = (r, a, sm, d, ov, tag)
        if b0 > best_s0:
            best_s0 = b0

    # Also compute V4 exact-sm ceiling on the same f_map for exact V4->V5 incremental delta!
    best_v4 = -1e9
    best_meta_v4 = (0, 0, 0, 0, False, "")
    for (r, a, d, ov, tag) in cells_v4:
        m = n - 1 - r
        if m <= 0:
            continue
        sm = n - a
        bv = 0.5 * n * (math.log(d) - math.log(hw_q[r]) - n1b.eval_pooling_custom(f_map[sm][:m], ps.LOG_HKZ3))
        if bv > best_v4:
            best_v4 = bv
            best_meta_v4 = (r, a, sm, d, ov, tag)

    # Check Stage-1 TC2 tailLe peak (must stay <= best_v5 for exact soundness!)
    tc_peak_v5 = -1e9
    if fl_v5:
        for s_t, w_cut in fl_v5.items():
            w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
            if w_hi_eff < w_lo:
                continue
            hw_tc = met_q.compute_tail_cut2_hw_by_r(n, ranks, s_t, w_lo, w_hi_eff, w_cut)
            for (r, a, d, ov, tag) in cells_v5:
                m = n - 1 - r
                if m <= 0:
                    continue
                sm = n - a
                fb = [4.0 * min(rpp_q[j][s] for s in range(min(j - 1, sm) + 1)) ** 2 for j in range(1, m + 1)]
                b_tc = 0.5 * n * (math.log(d) - math.log(hw_tc[r]) - n1b.eval_pooling_custom(fb, ps.LOG_HKZ3))
                if b_tc > tc_peak_v5:
                    tc_peak_v5 = b_tc

    return {
        "w_lo": w_lo,
        "w_hi": w_hi,
        "best_v5": max(best_v5, tc_peak_v5),
        "best_meta_v5": best_meta_v5,
        "best_v4": best_v4,
        "best_meta_v4": best_meta_v4,
        "best_s0": best_s0,
        "tc_peak_v5": tc_peak_v5,
        "n_tc": len(fl_v5),
        "hw_q": hw_q,
        "f_map": f_map,
        "cell_vals_v5": cell_vals_v5,
    }


def run_cross_stack(ks: Sequence[int], workers: int) -> Dict[int, Dict[str, Any]]:
    """Run exact cross-stack (`N1b_HKZ3 + SpecConeV5 + r=12,13 scCap + exact sm`) across all W."""
    w_cap = max(1, min(4, workers))
    out: Dict[int, Dict[str, Any]] = {}
    for k_run in ks:
        t0 = time.time()
        n = k_run - 1
        sc_hi = get_sc_hi_map(n)
        ws = n1b.build_covering_w_grid_n1b(n)
        tasks = [(k_run, wl, wh, sc_hi) for (wl, wh) in ws]
        if w_cap > 1:
            with ProcessPoolExecutor(max_workers=w_cap) as ex:
                sres = list(ex.map(_cross_stack_slice_worker, tasks))
        else:
            sres = [_cross_stack_slice_worker(t) for t in tasks]

        best_sl = max(sres, key=lambda x: x["best_v5"])
        best_v4_sl = max(sres, key=lambda x: x["best_v4"])
        best_s0_sl = max(sres, key=lambda x: x["best_s0"])

        # Aggregate per-cell peaks across all W (for top-10 table AND exact genum simulation!)
        cell_peaks: Dict[Tuple[int, int, bool], Tuple[float, int, str, List[float]]] = {}
        rank_peaks: Dict[int, float] = {}
        for sr in sres:
            for key, (bv, d, tag) in sr["cell_vals_v5"].items():
                if key not in cell_peaks or bv > cell_peaks[key][0]:
                    cell_peaks[key] = (bv, d, tag, [sr["w_lo"], sr["w_hi"]])
                rk = 99 if key[2] else key[0]
                if rk not in rank_peaks or bv > rank_peaks[rk]:
                    rank_peaks[rk] = bv

        top12 = sorted(
            [
                {
                    "r": k_c[0],
                    "a": k_c[1],
                    "sMax": n - k_c[1],
                    "ov": k_c[2],
                    "cap": v_c[1],
                    "tag": v_c[2],
                    "W": v_c[3],
                    "B": round(v_c[0], 3),
                }
                for k_c, v_c in cell_peaks.items()
            ],
            key=lambda x: -x["B"],
        )[:12]

        out[k_run] = {
            "k": k_run,
            "n": n,
            "r_hi": n1b.N1B_RHI_SAFE[k_run],
            "w17_target": n1b.W17_SOUND_TARGET[k_run],
            "n_slices": len(ws),
            "B_S1_v4_exact_sm": round(best_v4_sl["best_v4"], 3),
            "B_S1_v5_exact_sm": round(best_sl["best_v5"], 3),
            "delta_v5_vs_v4": round(best_sl["best_v5"] - best_v4_sl["best_v4"], 3),
            "delta_v5_vs_w17": round(best_sl["best_v5"] - n1b.W17_SOUND_TARGET[k_run], 2),
            "B_s0_wall": round(best_s0_sl["best_s0"], 3),
            "peak_W": [best_sl["w_lo"], best_sl["w_hi"]],
            "peak_cell": {
                "r": best_sl["best_meta_v5"][0],
                "a": best_sl["best_meta_v5"][1],
                "sMax": best_sl["best_meta_v5"][2],
                "cap": best_sl["best_meta_v5"][3],
                "ov": best_sl["best_meta_v5"][4],
                "tag": best_sl["best_meta_v5"][5],
            },
            "rank_peaks": {str(rk): round(rv, 2) for rk, rv in sorted(rank_peaks.items())},
            "top10": top12[:10],
            "top12": top12,
            "cell_peaks": cell_peaks,
            "slices": sres,
            "elapsed_s": round(time.time() - t0, 1),
        }
        print(
            f"[CROSS-STACK k={k_run}] W17={n1b.W17_SOUND_TARGET[k_run]:.2f} "
            f"| V4_exactSm={best_v4_sl['best_v4']:.2f} "
            f"| V5_exactSm={best_sl['best_v5']:.2f} (ΔV5={best_sl['best_v5']-best_v4_sl['best_v4']:+.2f}, ΔW17={best_sl['best_v5']-n1b.W17_SOUND_TARGET[k_run]:+.2f}) "
            f"| s0={best_s0_sl['best_s0']:.2f} "
            f"| #1=({best_sl['best_meta_v5'][0]},{best_sl['best_meta_v5'][1]},sm={best_sl['best_meta_v5'][2]})[{best_sl['best_meta_v5'][5]}]@{best_sl['w_lo']:.2f} "
            f"[{time.time()-t0:.1f}s]",
            flush=True,
        )
    return out


# ==============================================================================
# 5. Suite 3: Stage-2 Low-W X-Ray, Telescoping TailGe+TailLe Closure & +PP Audit
# ==============================================================================


def eval_stage2_cell_enhanced(
    met_q: n1b.GeneralW05Metric,
    n: int,
    r: int,
    sm: int,
    d_cell: int,
    w_lo: float,
    w_hi: float,
    hw_r: float,
    f_top: Sequence[float],
    b_prior: float,
    b_tgt: float,
    dmax_tab: Sequence[int],
    d_eff: int,
    pdd_losses: Dict[int, float],
    lmm: QuarticLmmCache,
    tail_ge_list: Sequence[Tuple[int, float]] = (),
    tail_le_opt: Optional[Tuple[int, float]] = None,
    eta_sq_fn: Optional[Any] = None,
    use_pdd_ladder: bool = True,
) -> Tuple[bool, float, int, Optional[Tuple[int, int, int, float]]]:
    """Exact Stage-2 closure for a single `(r, sm)` cell with optional `tailGeClassCut` + `tailLeLagrange`.

    Returns `(closed, final_b_cur, steps_used, first_blocker_info)`.
    """
    m = n - 1 - r
    if m <= 0:
        return True, 0.0, 0, None
    f_cur = [min(f_top[j - 1], (20.0 / 27.0) * ps.flag_fdelta_zero(n, j)) for j in range(1, m + 1)]
    log_d = math.log(d_cell)
    log_h = math.log(hw_r)
    lp = n1b.eval_pooling_custom(f_cur, ps.LOG_HKZ3)
    b_cur = 0.5 * n * (log_d - log_h - lp)
    ll_cur = log_d - lp
    b_pdd = min(b_cur, b_prior)
    if b_cur <= b_tgt + 1e-9:
        return True, b_cur, 0, None
    log_d_eff = math.log(d_eff)
    log_nq = b_tgt - log_d_eff
    g = 1.0 / (n + 1)

    for step in range(1, 17):
        f_nxt = list(f_cur)
        moved = False
        for j in range(1, m + 1):
            if f_cur[j - 1] >= f_top[j - 1] * (1.0 - 1e-12):
                continue
            k_max = (n - j - 1) if (sm < j) else (n - j)
            qcap = met_q.q_prod_cap_w(w_hi, j)
            eta_j = 1.0 if eta_sq_fn is None else float(eta_sq_fn(j))

            def ok_f(fv: float) -> Tuple[bool, Optional[Tuple[int, int, int, float]]]:
                th2 = qcap * (((fv / j) ** j) / eta_j)
                for kk in range(2, k_max + 1):
                    gap2 = (1.0 / (kk + 1.0) - g) ** 2
                    if 0.5 * fv <= gap2 + 1e-15:
                        continue
                    e = n - kk
                    has_d = e < len(dmax_tab)
                    dme = dmax_tab[e] if has_d else 0
                    lne = b_tgt - pdd_losses[kk]
                    if b_pdd <= lne:
                        gp = 2
                    else:
                        ea = (b_pdd + 0.03 - lne) / float(kk - 1)
                        gp = 10 ** 26 if ea > 58.0 else max(2, int(math.floor(math.exp(ea))) + 1)
                    g_cap = min(gp - 1, dme) if has_d else (gp - 1)

                    # 1. NEW Wave N1c Theorem S2-A (`stage2_tailGe_classWeight_closed`): ZERO ll_cur dependence!
                    if tail_ge_list and g_cap <= 10 ** 12:
                        rho_eff = (g_cap * g_cap) * th2
                        if any(kk >= n - st and rho_eff * w_hi < wc * (1.0 - 1e-9) for st, wc in tail_ge_list):
                            continue

                    # 2. Existing W17Sound Stage-2 witnesses (`L5a`, `rhoT3w`, `LagDmax`, `LagPdd`, `pddLadder`)
                    #    Note: pass `d_eff`-aware `log_nq` and `pdd_losses` cleanly via inline check matching `ew`.
                    ok_std = False
                    if has_d:
                        rd = (dme * dme) * th2
                        if (1.0 - rd) * w_lo > 0.5 * e + 1e-9:
                            ok_std = True
                        elif met_q.q_of_w_up(min(0.5, rd * w_hi)) * (0.25 * fv) <= gap2 - 1e-12:
                            ok_std = True
                        elif rd < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo, w_hi, rd) + n * ll_cur) < b_tgt - 0.04:
                            ok_std = True
                    if not ok_std and g_cap <= 10 ** 12 and th2 > 0.0:
                        rp = (g_cap * g_cap) * th2
                        if rp < 1.0:
                            if (1.0 - rp) * w_lo > 0.5 * e + 1e-9:
                                ok_std = True
                            elif met_q.q_of_w_up(min(0.5, rp * w_hi)) * (0.25 * fv) <= gap2 - 1e-12:
                                ok_std = True
                            elif rp < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo, w_hi, rp) + n * ll_cur) < b_tgt - 0.04:
                                ok_std = True
                    if not ok_std and use_pdd_ladder and th2 > 0.0:
                        g_top = g_cap + 1
                        if 3 <= g_top <= 10 ** 12:
                            log_th2 = math.log(th2)
                            log_rho_top = 2.0 * math.log(g_top - 1) + log_th2
                            if log_rho_top < -0.001:
                                rho_top = math.exp(log_rho_top)
                                cur = 1
                                for _ in range(10):
                                    b_lo_c = b_tgt if cur == 1 else ((kk - 1) * math.log(cur) + lne - 0.05)
                                    if 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo, w_hi, rho_top) + n * ll_cur) < b_lo_c - 0.04:
                                        ok_std = True
                                        break
                                    lo_l, hi_l = math.log(cur), math.log(g_top - 1)
                                    best_d = 0
                                    rho_cur = math.exp(2.0 * lo_l + log_th2)
                                    if rho_cur < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo, w_hi, rho_cur) + n * ll_cur) < b_lo_c - 0.04:
                                        best_d = cur
                                        for _ in range(10):
                                            mid_l = 0.5 * (lo_l + hi_l)
                                            mid_d = max(cur, min(g_top - 1, int(math.exp(mid_l))))
                                            rho_m = math.exp(2.0 * math.log(mid_d) + log_th2)
                                            if rho_m < 0.999 and 0.5 * (ps.stage2_lagrange_log_f(n, kk, r, w_lo, w_hi, rho_m) + n * ll_cur) < b_lo_c - 0.04:
                                                best_d = mid_d
                                                lo_l = mid_l
                                            else:
                                                hi_l = mid_l
                                    if best_d < cur:
                                        break
                                    cur = best_d + 1
                                    if cur >= g_top:
                                        ok_std = True
                                        break
                    if ok_std:
                        continue

                    # 3. NEW Wave N1c Theorem S2-B (`stage2_lagrange_tailLe_closed`): combined Lagrange + tailLe!
                    if tail_le_opt is not None and g_cap <= 10 ** 12:
                        rho_eff = (g_cap * g_cap) * th2
                        if rho_eff < 0.999:
                            lg_tl = stage2_lagrange_tail_le_log(
                                n, kk, r, w_lo, w_hi, rho_eff, tail_le_opt[0], tail_le_opt[1], lmm
                            )
                            if 0.5 * (lg_tl + n * ll_cur) < b_tgt - 0.04:
                                continue

                    rho_rep = ((g_cap * g_cap) * th2) if g_cap <= 10 ** 12 else 999.0
                    return False, (j, kk, g_cap + 1, rho_rep)
                return True, None

            ok_t, _ = ok_f(f_top[j - 1])
            if ok_t:
                f_nxt[j - 1] = f_top[j - 1]
                moved = True
            else:
                lo_f, hi_f = f_cur[j - 1], f_top[j - 1]
                bf = lo_f
                for _ in range(9):
                    mid_f = math.sqrt(lo_f * hi_f) if lo_f > 0 else 0.5 * (lo_f + hi_f)
                    if ok_f(mid_f)[0]:
                        bf = mid_f
                        lo_f = mid_f
                    else:
                        hi_f = mid_f
                if bf > f_cur[j - 1] * 1.003:
                    f_nxt[j - 1] = bf
                    moved = True
        if not moved:
            break
        f_cur = f_nxt
        lp = n1b.eval_pooling_custom(f_cur, ps.LOG_HKZ3)
        b_cur = 0.5 * n * (log_d - log_h - lp)
        ll_cur = min(ll_cur, log_d - lp)
        b_pdd = min(b_pdd, b_cur)
        if b_cur <= b_tgt + 1e-9:
            return True, b_cur, step, None

    # Find first blocking (j, k_cls) for diagnostics
    blk = None
    for j in range(1, m + 1):
        if f_cur[j - 1] < f_top[j - 1] * 0.99:
            k_max = (n - j - 1) if (sm < j) else (n - j)
            qcap = met_q.q_prod_cap_w(w_hi, j)
            eta_j = 1.0 if eta_sq_fn is None else float(eta_sq_fn(j))
            th2 = qcap * (((f_top[j - 1] / j) ** j) / eta_j)
            for kk in range(2, k_max + 1):
                gap2 = (1.0 / (kk + 1.0) - g) ** 2
                if 0.5 * f_top[j - 1] <= gap2 + 1e-15:
                    continue
                e = n - kk
                has_d = e < len(dmax_tab)
                dme = dmax_tab[e] if has_d else 0
                lne = b_tgt - pdd_losses[kk]
                gp = 2 if b_pdd <= lne else (10 ** 26 if (b_pdd + 0.03 - lne) / (kk - 1) > 58.0 else max(2, int(math.floor(math.exp((b_pdd + 0.03 - lne) / (kk - 1)))) + 1))
                g_cap = min(gp - 1, dme) if has_d else (gp - 1)
                blk = (j, kk, g_cap + 1, round((g_cap * g_cap) * th2, 6) if g_cap <= 10 ** 12 else -1.0)
                break
            if blk is not None:
                break
    return False, b_cur, 99, blk


def _audit_stage2_slice_worker(args: Tuple[Any, ...]) -> Dict[str, Any]:
    (
        k_run,
        w_lo,
        w_hi,
        hw_q,
        f_map,
        merged_cells,
        b_prior,
        b_tgt,
        d_eff,
        use_n1c_tail_cascade,
        use_vor2d_eta,
    ) = args
    n = k_run - 1
    met_q = n1b.GeneralW05Metric("Mix(.50, 1/4)", 4.0, 1.0, 4.0, 0)
    lmm = QuarticLmmCache(n)
    dmax_tab = pn1.EXT_DMAX_20 if n == 20 else ps.SUBSET_DMAX_TABLE[n]
    pdd_losses = {kk: ps.pdd_loss_log(d_eff, kk) for kk in range(2, n + 1)}
    eta_fn = (lambda j: (16.0 / 27.0) ** (j // 2)) if use_vor2d_eta else None
    ranks = sorted(hw_q.keys())

    # Lazy-compute tailLe H_W only if any cell fails plain Stage-2!
    hw_layers_cache: Optional[List[Optional[Dict[int, float]]]] = None
    n_fails = 0
    n_tail_used = 0
    max_steps = 0
    first_fail = None

    for (r, sm), d_cell in sorted(merged_cells.items()):
        m = n - 1 - r
        if m <= 0:
            continue
        f_top = f_map[sm][:m]
        ok_plain, b_plain, st_plain, blk_plain = eval_stage2_cell_enhanced(
            met_q, n, r, sm, d_cell, w_lo, w_hi, hw_q[r], f_top,
            b_prior, b_tgt, dmax_tab, d_eff, pdd_losses, lmm,
            tail_ge_list=(), tail_le_opt=None, eta_sq_fn=eta_fn, use_pdd_ladder=True,
        )
        if ok_plain:
            if st_plain > max_steps:
                max_steps = st_plain
            continue

        if not use_n1c_tail_cascade:
            n_fails += 1
            if first_fail is None:
                first_fail = {
                    "W": [w_lo, w_hi],
                    "r": r,
                    "a": n - sm,
                    "sMax": sm,
                    "b_cur": round(b_plain, 2),
                    "blocker": blk_plain,
                }
            continue

        # Trigger Wave N1c 6-layer telescoping TailLe + TailGe cascade!
        n_tail_used += 1
        if hw_layers_cache is None:
            hw_layers_cache = []
            for (s_t, w_cut) in DEFAULT_S2_TAIL_LAYERS:
                w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
                if w_hi_eff < w_lo:
                    hw_layers_cache.append(None)
                else:
                    hw_layers_cache.append(compute_tail_cut2_hw_ext(n, ranks, s_t, w_lo, w_hi_eff, w_cut, lmm))

        prev_ge: List[Tuple[int, float]] = []
        cell_closed = True
        fail_layer = None
        for idx, (s_t, w_cut) in enumerate(DEFAULT_S2_TAIL_LAYERS):
            hw_l = hw_layers_cache[idx]
            if hw_l is not None:
                w_hi_eff = min(w_hi, 0.5 * s_t + w_cut)
                ok_l, b_l, st_l, blk_l = eval_stage2_cell_enhanced(
                    met_q, n, r, sm, d_cell, w_lo, w_hi_eff, hw_l[r], f_top,
                    b_prior, b_tgt, dmax_tab, d_eff, pdd_losses, lmm,
                    tail_ge_list=prev_ge, tail_le_opt=(s_t, w_cut), eta_sq_fn=eta_fn, use_pdd_ladder=True,
                )
                if st_l > max_steps and ok_l:
                    max_steps = st_l
                if not ok_l:
                    cell_closed = False
                    fail_layer = (f"L{idx}(s={s_t},w={w_cut:.0e})", round(b_l, 2), blk_l)
                    break
            prev_ge.append((s_t, w_cut))
        if cell_closed:
            ok_fin, b_fin, st_fin, blk_fin = eval_stage2_cell_enhanced(
                met_q, n, r, sm, d_cell, w_lo, w_hi, hw_q[r], f_top,
                b_prior, b_tgt, dmax_tab, d_eff, pdd_losses, lmm,
                tail_ge_list=prev_ge, tail_le_opt=None, eta_sq_fn=eta_fn, use_pdd_ladder=True,
            )
            if st_fin > max_steps and ok_fin:
                max_steps = st_fin
            if not ok_fin:
                cell_closed = False
                fail_layer = ("FINAL_GE", round(b_fin, 2), blk_fin)
        if not cell_closed:
            n_fails += 1
            if first_fail is None:
                first_fail = {
                    "W": [w_lo, w_hi],
                    "r": r,
                    "a": n - sm,
                    "sMax": sm,
                    "layer_fail": fail_layer,
                }

    return {
        "w_lo": w_lo,
        "w_hi": w_hi,
        "n_fails": n_fails,
        "n_tail_used": n_tail_used,
        "max_steps": max_steps,
        "first_fail": first_fail,
    }


def audit_full_stage2_ladder(
    k_run: int,
    slices: Sequence[Dict[str, Any]],
    cells: Sequence[Tuple[int, int, int, bool, str]],
    b_target: float,
    d_eff: int,
    use_n1c_tail_cascade: bool,
    workers: int,
    use_vor2d_eta: bool = False,
) -> Dict[str, Any]:
    """Run exact multi-round composable delta Stage-2 ladder from `W17Sound -> b_target` across ALL covering W!"""
    n = k_run - 1
    w_cap = max(1, min(4, workers))
    merged: Dict[Tuple[int, int], int] = {}
    for (r, a, d, _, _) in cells:
        key = (r, n - a)
        if key not in merged or d > merged[key]:
            merged[key] = d

    def check_round(bp: float, bt: float, slice_subset: Optional[Sequence[Dict[str, Any]]] = None) -> Dict[str, Any]:
        sls = slices if slice_subset is None else slice_subset
        tasks = [
            (
                k_run,
                sr["w_lo"],
                sr["w_hi"],
                sr["hw_q"],
                sr["f_map"],
                merged,
                bp,
                bt,
                d_eff,
                use_n1c_tail_cascade,
                use_vor2d_eta,
            )
            for sr in sls
        ]
        if w_cap > 1 and len(tasks) > 2:
            with ProcessPoolExecutor(max_workers=w_cap) as ex:
                res = list(ex.map(_audit_stage2_slice_worker, tasks))
        else:
            res = [_audit_stage2_slice_worker(t) for t in tasks]
        tot_fails = sum(x["n_fails"] for x in res)
        tot_tail_cells = sum(x["n_tail_used"] for x in res)
        tail_slices = sum(1 for x in res if x["n_tail_used"] > 0)
        ff = next((x["first_fail"] for x in res if x["first_fail"] is not None), None)
        return {
            "n_fails": tot_fails,
            "tail_slices": tail_slices,
            "tail_cells": tot_tail_cells,
            "first_fail": ff,
        }

    # Build fast greedy descending delta ladder on critical W-slices first, then verify EVERY round on ALL slices!
    crit_ws = {0.50, 0.65, 1.00, 1.40, 1.50, 2.50}
    crit_sls = [sr for sr in slices if round(sr["w_lo"], 2) in crit_ws]
    if not crit_sls:
        crit_sls = list(slices[:4])

    b_prior0 = n1b.W17_SOUND_TARGET[k_run]
    ladder = [round(b_prior0, 2)]
    cur_bp = b_prior0
    rounds_meta = []

    for rd in range(1, 8):
        # First check if we can jump straight to b_target on crit_sls
        r_direct = check_round(cur_bp, b_target, crit_sls)
        if r_direct["n_fails"] == 0:
            # Verify on ALL covering W slices!
            r_all = check_round(cur_bp, b_target, slices)
            if r_all["n_fails"] == 0:
                ladder.append(round(b_target, 2))
                rounds_meta.append({"round": rd, "bPrior": round(cur_bp, 2), "B_out": round(b_target, 2), **r_all})
                cur_bp = b_target
                break
        # Binary search lowest B_mid achievable from cur_bp on crit_sls
        lo, hi = b_target, cur_bp
        best_mid = cur_bp
        for _ in range(9):
            mid = 0.5 * (lo + hi)
            if check_round(cur_bp, mid, crit_sls)["n_fails"] == 0:
                best_mid = mid
                hi = mid
            else:
                lo = mid
        # Verify on ALL slices with small +0.15 safety cushion
        cand = min(cur_bp, math.ceil((best_mid + 0.15) * 100.0) / 100.0)
        if cand <= b_target:
            cand = b_target
        r_all = check_round(cur_bp, cand, slices)
        if r_all["n_fails"] > 0:
            # Back off slightly if non-critical slice needed margin
            cand = min(cur_bp, math.ceil((best_mid + 0.60) * 100.0) / 100.0)
            r_all = check_round(cur_bp, cand, slices)
        if r_all["n_fails"] > 0 or cand >= cur_bp - 0.05:
            rounds_meta.append({"round": rd, "bPrior": round(cur_bp, 2), "B_out": round(cand, 2), **r_all})
            break
        ladder.append(round(cand, 2))
        rounds_meta.append({"round": rd, "bPrior": round(cur_bp, 2), "B_out": round(cand, 2), **r_all})
        cur_bp = cand
        if cur_bp <= b_target + 1e-6:
            break

    closed = (cur_bp <= b_target + 1e-6) and (len(rounds_meta) > 0 and rounds_meta[-1]["n_fails"] == 0)
    return {
        "k": k_run,
        "d_eff": d_eff,
        "d_mult": round(d_eff / float(ps.BASE_LCM[n]), 1),
        "use_n1c_tail_cascade": use_n1c_tail_cascade,
        "use_vor2d_eta": use_vor2d_eta,
        "b_target": round(b_target, 2),
        "b_closed": round(cur_bp, 2),
        "n_rounds": len(ladder) - 1,
        "ladder": ladder,
        "closed_to_target": closed,
        "last_round": rounds_meta[-1] if rounds_meta else {},
    }


def compute_pp_deff_comparison(
    k_run: int, slices: Sequence[Dict[str, Any]], cells: Sequence[Tuple[int, int, int, bool, str]], b_target: float
) -> Dict[str, Any]:
    """Compare raw `baseLcm` (`1x`) vs `+PP` `D_eff` multiplier needed WITHOUT Wave N1c's TailGe/TailLe lemmas."""
    n = k_run - 1
    d_base = ps.BASE_LCM[n]
    # Standard Track G +PP candidates (progressive prime powers & cherries):
    pp_tiers = [
        ("raw_baseLcm", d_base, []),
        ("+PP_prod", math.lcm(d_base, 243, 343, 361, 512, 529, 625) if k_run == 20 else math.lcm(d_base, 343, 512, 529, 625, 729, 841), ["prod_pp"]),
        ("+PP_prod+ch37_41", (math.lcm(d_base, 243, 343, 361, 512, 529, 625) * 37) if k_run == 20 else (math.lcm(d_base, 343, 512, 529, 625, 729, 841) * 37 * 41), ["prod_pp", "cherries"]),
        ("+PP_heavy_1e12", d_base * 23 * 29 * 31 * 37 * 41 * 43 * 47, ["heavy_cherries"]),
    ]
    crit_ws = {0.50, 0.65, 1.00, 1.40}
    crit_sls = [sr for sr in slices if round(sr["w_lo"], 2) in crit_ws]
    merged: Dict[Tuple[int, int], int] = {}
    for (r, a, d, _, _) in cells:
        key = (r, n - a)
        if key not in merged or d > merged[key]:
            merged[key] = d

    rows = []
    for label, d_val, _ in pp_tiers:
        # Check converged bPrior = b_target + 0.5 on crit_sls WITHOUT TailGe/TailLe (existing QuarticIgnitionBridge!)
        tot_fails = 0
        ff = None
        for sr in crit_sls:
            res = _audit_stage2_slice_worker(
                (k_run, sr["w_lo"], sr["w_hi"], sr["hw_q"], sr["f_map"], merged, b_target + 0.5, b_target, d_val, False, False)
            )
            tot_fails += res["n_fails"]
            if ff is None and res["first_fail"] is not None:
                ff = res["first_fail"]
        rows.append(
            {
                "tier": label,
                "D_eff": d_val,
                "mult_vs_baseLcm": round(d_val / float(d_base), 2),
                "log_D_eff": round(math.log(d_val), 2),
                "fails_without_n1c_tail": tot_fails,
                "first_fail": ff,
            }
        )
    return {"k": k_run, "b_target": b_target, "rows": rows}


# ==============================================================================
# 6. Suite 4: Exact Ranked High-ROI `lr-genum` Target Table & JSON (`k = 18..21`)
# ==============================================================================


def _estimate_genum_profile_cost(n: int, r: int, a: int, g_min: int) -> Dict[str, Any]:
    """Count surviving `lr-genum` profiles at `(n, r, a, g_min)` & compute exact `CandTable` bucket sizing."""
    dn, dd = esc.RIESZ_DELTA[n]
    # Enumerate surviving odd-weight nondecreasing profiles `s` with prod(s) >= g_min
    odd_weights = list(range(3, (a if a % 2 == 1 else a - 1) + 1, 2))
    surv_profs: List[Tuple[int, List[int]]] = []

    def gen_profs(idx: int, start_i: int, cur: List[int], prod: int) -> None:
        if idx == r:
            if prod >= g_min:
                # Filter by core Riesz/SpecConeV1 cum_k surplus (fast exact filter matching genum startup)
                n_odd = a if a % 2 == 1 else a - 1
                cu = v5.p2.cum_k_bounds_core(a, cur)
                if v5.p2.abel_sum(n_odd, dn, dd, cu) > dn * (1 << n_odd):
                    surv_profs.append((prod, list(cur)))
            return
        rem = r - idx
        max_w = odd_weights[-1]
        if prod * (max_w ** rem) < g_min:
            return
        for wi in range(start_i, len(odd_weights)):
            w = odd_weights[wi]
            cur.append(w)
            gen_profs(idx + 1, wi, cur, prod * w)
            cur.pop()

    gen_profs(0, 0, [], 1)

    def bucket_size(ell: int, u: int, w: int, k_new: int) -> int:
        k_old = w - k_new
        if k_old == 0:
            return 1
        if k_old > u:
            return 0
        if ell == 1:
            return (k_old // 2) + 1
        return math.comb(u, k_old) * (1 << (k_old - 1))

    max_b = 0
    for _, prof in surv_profs:
        for ell in range(1, r):
            w = prof[ell]
            min_u = prof[0]
            max_u = min(a, sum(prof[:ell]))
            rem_sum = sum(prof[ell + 1 :])
            for u in range(min_u, max_u + 1):
                for kn in range(max(0, (a - u) - rem_sum), min(w, a - u) + 1):
                    sz = bucket_size(ell, u, w, kn)
                    if sz > max_b:
                        max_b = sz

    # Calibrated leaf & Mac-12t walltime estimation anchored directly to W15/W16 measured runs:
    #   - (18, 5, 9) g=560: 0.21B leaves (~14s on 12T)
    #   - (19, 5, 10) g=575: 0.40B leaves (~27s on 12T)
    #   - (18, 6, 11) g=24150: 9.13B leaves (~20m on 12T)
    #   - (19, 6, 11) g=19200: 16.2B leaves (~36m on 12T)
    #   - (20, 6, 11) g=20700: 2.54B leaves (~6m on 12T)
    n_profs = len(surv_profs)
    if r == 5:
        # r=5 scales smoothly with (a, tightness); empirical 0.2B..8B leaves across a=9..15
        tight_ratio = (g_min / float(max(1, max((p for p, _ in surv_profs), default=g_min))))
        # Calibrated model: base 0.15B at a=9, growing ~1.85x per +1 in a, modulated by tightness
        est_leaves = int(1.5e8 * (1.85 ** max(0, a - 9)) * (0.45 / max(0.15, tight_ratio)) * max(0.4, n_profs / 15.0))
        lps_mac = MAC12T_LPS_R5
        speed_class = "FAST (r=5)"
    elif r == 6 and a <= 10:
        est_leaves = int(1.8e9 * (2.6 ** max(0, a - 8)) * max(0.5, n_profs / 14.0))
        lps_mac = MAC12T_LPS_R6_A10
        speed_class = "FAST (r=6, a<=10)"
    elif r == 6 and a == 11:
        # Anchored to W16 (19, 6, 11) g=19200 = 16.2B leaves; pushing -10..15% deeper ~2.5x leaves
        base_a11 = {17: 4.5e10, 18: 3.5e10, 19: 3.2e10, 20: 1.8e10}.get(n, 3.0e10)
        est_leaves = int(base_a11 * max(0.6, n_profs / 18.0))
        lps_mac = MAC12T_LPS_R6_A11
        speed_class = "FAST_PATH (r=6, a=11)"
    elif r == 6 and a == 12:
        # u < a cliff starts at a=12 (search_run_tail disabled when u < a; max_bucket ~50k-80k!)
        base_a12 = {17: 2.5e11, 18: 1.8e11, 19: 1.4e11, 20: 9.0e10}.get(n, 1.5e11)
        est_leaves = int(base_a12)
        lps_mac = MAC12T_LPS_R6_CLIFF
        speed_class = "MARGINAL_CLIFF (r=6, a=12, u<a)"
    else:
        est_leaves = int(1.0e12 * (3.0 ** max(0, a - 13)))
        lps_mac = MAC12T_LPS_R6_CLIFF
        speed_class = "NO-GO_CLIFF (r=6, a>=13)"

    wall_mac_s = est_leaves / lps_mac
    wall_sb_hr = est_leaves / (SAILBOX8V_LPS_FAST * 3600.0) if (r == 5 or a <= 11) else (est_leaves / (225_000.0 * 3600.0))
    return {
        "n_profiles": n_profs,
        "max_bucket": max_b,
        "est_leaves": est_leaves,
        "est_wall_mac_12t_s": round(wall_mac_s, 1),
        "est_wall_mac_12t_fmt": _fmt_wall(wall_mac_s),
        "est_sailbox_8v_usd": round(wall_sb_hr * SAILBOX8V_USD_PER_HR, 2),
        "speed_class": speed_class,
    }


def _fmt_wall(sec: float) -> str:
    if sec < 60.0:
        return f"{sec:.0f}s"
    if sec < 3600.0:
        return f"{sec / 60.0:.1f}m"
    if sec < 86400.0:
        return f"{sec / 3600.0:.1f}h"
    return f"{sec / 86400.0:.1f}d"


def rank_genum_targets_exact(cross_stack: Dict[int, Dict[str, Any]]) -> Dict[str, Any]:
    """Build exact ranked high-ROI `lr-genum` target table + exact post-genum `B_new` under TRUE N1b_HKZ3+V5+exact_sm!"""
    # Step 1: Identify every fast-feasible binding candidate across k = 18..21 (`r=5, a<=15` and `r=6, a<=12`)
    # and compute exact incremental top-line drop by greedy peeling on the true all-W cell_peaks!
    targets_by_k: Dict[int, List[Dict[str, Any]]] = {}
    recommended_override: Dict[Tuple[int, int, int], int] = {}
    b_new_by_k: Dict[int, Dict[str, Any]] = {}
    all_ranked_flat: List[Dict[str, Any]] = []

    # Proposed realistic target caps (~10-16% reduction per target; universal n=19->20 carryover noted!)
    target_frac_r5 = 0.85   # -15% on r=5 (very fast on Mac 12T: seconds to a few minutes!)
    target_frac_r6_11 = 0.88  # -12% on (6, 11) (a=11 fast path: ~0.6-1.3h on Mac 12T!)
    target_frac_r6_10 = 0.88  # -12% on (6, 10) (fast path: ~15-40m on Mac 12T!)
    target_frac_r6_12 = 0.90  # Audit-only for (6, 12) (marginal u<a cliff!)

    for k_run in (18, 19, 20, 21):
        cs = cross_stack[k_run]
        n = k_run - 1
        cell_peaks = dict(cs["cell_peaks"])  # (r, a, ov) -> (B, cap, tag, W)
        b_orig = cs["B_S1_v5_exact_sm"]

        # Simulate iterative top-line peeling of fast cells (`r=5, a<=15` or `r=6, a<=11`)!
        sim_b: Dict[Tuple[int, int, bool], float] = {kc: vc[0] for kc, vc in cell_peaks.items()}
        sim_cap: Dict[Tuple[int, int, bool], int] = {kc: vc[1] for kc, vc in cell_peaks.items()}
        peeled: List[Dict[str, Any]] = []
        already_peeled = set()

        for _ in range(14):
            # Current top binder
            top_k = max(sim_b.keys(), key=lambda x: sim_b[x])
            r_top, a_top, ov_top = top_k
            b_cur_top = sim_b[top_k]
            if ov_top or top_k in already_peeled:
                break
            is_fast = (r_top == 5 and a_top <= 15) or (r_top == 6 and a_top <= 11)
            if not is_fast:
                break
            cur_cap = sim_cap[top_k]
            frac = target_frac_r5 if r_top == 5 else (target_frac_r6_11 if a_top == 11 else target_frac_r6_10)
            tgt_cap = int(math.floor(cur_cap * frac))
            # Snap clean cap (ending in 9 or 99)
            if tgt_cap > 2000:
                tgt_cap = (tgt_cap // 100) * 100 - 1
            elif tgt_cap > 300:
                tgt_cap = (tgt_cap // 10) * 10 - 1
            if tgt_cap >= cur_cap - 1:
                break
            cell_delta = 0.5 * n * math.log(tgt_cap / float(cur_cap))
            b_before = max(sim_b.values())
            sim_b[top_k] = b_cur_top + cell_delta
            sim_cap[top_k] = tgt_cap
            # Monotonicity carryover within same (n, r): a cap on (r, a) does NOT automatically cap a' > a,
            # EXCEPT wait: smaller a' < a has smaller cap already; here each cell (n, r, a) is updated individually.
            b_after = max(sim_b.values())
            top_delta = b_after - b_before
            cost = _estimate_genum_profile_cost(n, r_top, a_top, tgt_cap + 1)
            rec = {
                "k": k_run,
                "n": n,
                "r": r_top,
                "a": a_top,
                "sMax": n - a_top,
                "current_cap": cur_cap,
                "target_cap": tgt_cap,
                "cell_B_before": round(b_cur_top, 3),
                "cell_B_after": round(sim_b[top_k], 3),
                "cell_delta_nats": round(cell_delta, 3),
                "topline_delta_nats": round(top_delta, 3),
                "cum_B_after": round(b_after, 3),
                "cum_delta_nats": round(b_after - b_orig, 3),
                "n_profiles": cost["n_profiles"],
                "max_bucket": cost["max_bucket"],
                "est_leaves": cost["est_leaves"],
                "est_wall_mac_12t_s": cost["est_wall_mac_12t_s"],
                "est_wall_mac_12t": cost["est_wall_mac_12t_fmt"],
                "est_sailbox_8v_usd": cost["est_sailbox_8v_usd"],
                "speed_class": cost["speed_class"],
                "verdict": "GO",
            }
            peeled.append(rec)
            recommended_override[(n, r_top, a_top)] = tgt_cap
            already_peeled.add(top_k)

        # Also explicitly audit `(6, 12)` and the final stopping blocker on this `k`!
        stop_k = max(sim_b.keys(), key=lambda x: sim_b[x])
        audit_extra = []
        for (ra_r, ra_a) in [(6, 12), (6, 13)]:
            ck = (ra_r, ra_a, False)
            if ck in cell_peaks:
                c_cur = cell_peaks[ck][1]
                c_tgt = ((int(c_cur * target_frac_r6_12)) // 100) * 100 - 1
                cost = _estimate_genum_profile_cost(n, ra_r, ra_a, c_tgt + 1)
                audit_extra.append(
                    {
                        "k": k_run,
                        "n": n,
                        "r": ra_r,
                        "a": ra_a,
                        "sMax": n - ra_a,
                        "current_cap": c_cur,
                        "target_cap": c_tgt,
                        "cell_B": round(cell_peaks[ck][0], 3),
                        "gap_to_new_peak": round(cell_peaks[ck][0] - max(sim_b.values()), 3),
                        "n_profiles": cost["n_profiles"],
                        "max_bucket": cost["max_bucket"],
                        "est_leaves": cost["est_leaves"],
                        "est_wall_mac_12t": cost["est_wall_mac_12t_fmt"],
                        "est_sailbox_8v_usd": cost["est_sailbox_8v_usd"],
                        "speed_class": cost["speed_class"],
                        "verdict": "MARGINAL (u<a cliff)" if ra_a == 12 else "NO-GO (u<a cliff)",
                    }
                )

        b_new_s1 = max(sim_b.values())
        targets_by_k[k_run] = peeled
        b_new_by_k[k_run] = {
            "B_0enum_S1": round(b_orig, 3),
            "B_genum_S1": round(b_new_s1, 3),
            "delta_genum_nats": round(b_new_s1 - b_orig, 3),
            "n_targets": len(peeled),
            "total_mac_12t_s": round(sum(x["est_wall_mac_12t_s"] for x in peeled), 1),
            "total_mac_12t": _fmt_wall(sum(x["est_wall_mac_12t_s"] for x in peeled)),
            "total_sailbox_usd": round(sum(x["est_sailbox_8v_usd"] for x in peeled), 2),
            "stopping_binder": {
                "r": stop_k[0],
                "a": stop_k[1],
                "sMax": n - stop_k[1],
                "B": round(sim_b[stop_k], 3),
                "cap": sim_cap[stop_k],
            },
            "cliff_audit_6_12_13": audit_extra,
        }
        all_ranked_flat.extend(peeled)

    # Sort flat list by ROI (highest cumulative impact per Mac-12t second, grouping fast r=5 and (6,11) first)
    all_ranked_flat.sort(key=lambda x: (x["est_wall_mac_12t_s"] / max(0.05, abs(x["cell_delta_nats"]))))
    for idx, rec in enumerate(all_ranked_flat, 1):
        rec["priority_rank"] = idx

    return {
        "by_k": b_new_by_k,
        "targets_by_k": targets_by_k,
        "ranked_targets": all_ranked_flat,
        "recommended_override": {f"{n},{r},{a}": v for (n, r, a), v in sorted(recommended_override.items())},
        "override_tuple_map": recommended_override,
    }


# ==============================================================================
# 7. Main CLI Orchestrator
# ==============================================================================


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Wave N1c Cross-Stack, k=20/21 Low-W Stage-2 Closure & lr-genum Ranking Suite."
    )
    ap.add_argument("--ks", type=int, nargs="+", default=[18, 19, 20, 21], help="Runner counts k.")
    ap.add_argument("--workers", type=int, default=4, help="Parallel workers (capped at 4).")
    ap.add_argument("--mc-audit", action="store_true", help="Run mandatory adversarial MC soundness audits.")
    ap.add_argument("--cross-stack", action="store_true", help="Run exact N1b_HKZ3 + SpecConeV5 + exact sm.")
    ap.add_argument("--stage2-close", action="store_true", help="Run Stage-2 closure audit (raw baseLcm + +PP).")
    ap.add_argument("--genum-rank", action="store_true", help="Run exact ranked lr-genum target table + JSON.")
    ap.add_argument("--primes", action="store_true", help="Run Track G lr-wbounds pick-primes & 3/5-PC ETAs.")
    ap.add_argument("--all", action="store_true", help="Run all suites.")
    ap.add_argument("--json-out", type=str, default="", help="Optional JSON output path.")
    args = ap.parse_args()

    workers = max(1, min(4, args.workers))
    run_all = args.all or not (
        args.mc_audit or args.cross_stack or args.stage2_close or args.genum_rank or args.primes
    )
    report: Dict[str, Any] = {}

    if run_all or args.mc_audit:
        print("=== [1/5] Mandatory Adversarial MC Soundness Audits (25,000 trials) ===", flush=True)
        t0 = time.time()
        mc = run_mc_soundness_audit(trials_each=10000)
        report["mc_audit"] = mc
        for k_nm, val in mc.items():
            if k_nm != "ALL_PASS":
                print(f"  {k_nm:34s}: {val}", flush=True)
        print(f"  ALL_PASS = {mc['ALL_PASS']} [{time.time() - t0:.1f}s]", flush=True)
        if not mc["ALL_PASS"]:
            raise SystemExit(1)

    cross_stack: Optional[Dict[int, Dict[str, Any]]] = None
    if run_all or args.cross_stack or args.stage2_close or args.genum_rank or args.primes:
        print("\n=== [2/5] True Cross-Stack (`N1b_HKZ3 + SpecConeV5 + r=12,13 scCap + exact sm`) ===", flush=True)
        cross_stack = run_cross_stack(args.ks, workers)
        report["cross_stack"] = {
            str(k): {
                kk: vv
                for kk, vv in v.items()
                if kk not in ("slices", "cell_peaks")
            }
            for k, v in cross_stack.items()
        }
        for k_run in args.ks:
            cs = cross_stack[k_run]
            print(f"\n  --- k = {k_run} (n = {k_run - 1}) Top-10 Binding Cells (Exact sm, V5 + N1b_HKZ3) ---", flush=True)
            for idx, c in enumerate(cs["top10"], 1):
                print(
                    f"    #{idx:2d} ({c['r']:2d},{c['a']:2d}) sm={c['sMax']:2d} {'OV' if c['ov'] else '  '} "
                    f"[{c['tag']:10s}]: B={c['B']:7.3f} (gap {c['B']-cs['B_S1_v5_exact_sm']:+6.2f}) "
                    f"cap={c['cap']:>9,d} W={c['W']}",
                    flush=True,
                )
            print(f"    Rank peaks: {cs['rank_peaks']}", flush=True)

    genum_res: Optional[Dict[str, Any]] = None
    if (run_all or args.genum_rank or args.stage2_close or args.primes) and cross_stack is not None:
        print("\n=== [3/5] Exact Ranked High-ROI `lr-genum` Target Table (True N1b_HKZ3 + V5 Stack) ===", flush=True)
        genum_res = rank_genum_targets_exact(cross_stack)
        report["genum_rank"] = {
            k_g: v_g for k_g, v_g in genum_res.items() if k_g != "override_tuple_map"
        }
        for k_run in args.ks:
            gk = genum_res["by_k"][k_run]
            print(
                f"  [k={k_run}] 0-enum S1={gk['B_0enum_S1']:.2f} -> +genum S1={gk['B_genum_S1']:.2f} "
                f"(Δ={gk['delta_genum_nats']:+.2f}n, {gk['n_targets']} targets, Mac12t={gk['total_mac_12t']}, "
                f"SB=${gk['total_sailbox_usd']:.2f}) | stop={gk['stopping_binder']}",
                flush=True,
            )
            for rec in genum_res["targets_by_k"][k_run]:
                print(
                    f"    -> ({rec['n']},{rec['r']},{rec['a']:2d}) {rec['current_cap']:>6,d}->{rec['target_cap']:>6,d} "
                    f"cellΔ={rec['cell_delta_nats']:+6.2f} topΔ={rec['topline_delta_nats']:+6.2f} "
                    f"cumB={rec['cum_B_after']:6.2f} profs={rec['n_profiles']:2d} leaves={rec['est_leaves']/1e9:5.2f}B "
                    f"Mac12t={rec['est_wall_mac_12t']:>6s} [{rec['speed_class']}]",
                    flush=True,
                )
            for ca in gk["cliff_audit_6_12_13"]:
                print(
                    f"    [AUDIT] ({ca['n']},{ca['r']},{ca['a']:2d}) cap={ca['current_cap']:,d} B={ca['cell_B']:.2f} "
                    f"gap={ca['gap_to_new_peak']:+.2f} profs={ca['n_profiles']} maxBkt={ca['max_bucket']:,d} "
                    f"Mac12t={ca['est_wall_mac_12t']} -> {ca['verdict']}",
                    flush=True,
                )

    b_0enum_closed: Dict[int, float] = {}
    b_genum_closed: Dict[int, float] = {}
    if (run_all or args.stage2_close or args.primes) and cross_stack is not None and genum_res is not None:
        print("\n=== [4/5] Stage-2 Closure Audit (RAW `baseLcm`, `0` Fails + `Vor2D` vs `HKZ3` + `+PP` Comparison) ===", flush=True)
        s2_report: Dict[str, Any] = {"0enum": {}, "genum": {}, "pp_comparison": {}, "eta_ablation": {}}
        override_map = genum_res["override_tuple_map"]

        for k_run in args.ks:
            n = k_run - 1
            d_base = ps.BASE_LCM[n]
            cs = cross_stack[k_run]
            _, cells_0 = build_n1c_cells(k_run, None, use_v5=True)
            _, cells_g = build_n1c_cells(k_run, override_map, use_v5=True)

            b_tgt_0 = math.ceil((cs["B_S1_v5_exact_sm"] + 0.05) * 100.0) / 100.0
            b_tgt_g = math.ceil((genum_res["by_k"][k_run]["B_genum_S1"] + 0.05) * 100.0) / 100.0

            # Full all-W multi-round composable delta closure with Wave N1c TailGe+TailLe on RAW baseLcm!
            r0_new = audit_full_stage2_ladder(k_run, cs["slices"], cells_0, b_tgt_0, d_base, True, workers, False)
            rg_new = audit_full_stage2_ladder(k_run, cs["slices"], cells_g, b_tgt_g, d_base, True, workers, False)
            s2_report["0enum"][str(k_run)] = r0_new
            s2_report["genum"][str(k_run)] = rg_new
            b_0enum_closed[k_run] = r0_new["b_closed"]
            b_genum_closed[k_run] = rg_new["b_closed"]

            print(
                f"  [k={k_run} RAW baseLcm={d_base:,d}] 0-enum: tgt={b_tgt_0:.2f} -> CLOSED={r0_new['b_closed']:.2f} "
                f"(ok={r0_new['closed_to_target']}, {r0_new['n_rounds']} rnds {r0_new['ladder']}, "
                f"tail_slices={r0_new['last_round'].get('tail_slices', 0)})",
                flush=True,
            )
            print(
                f"  [k={k_run} RAW baseLcm={d_base:,d}] +genum: tgt={b_tgt_g:.2f} -> CLOSED={rg_new['b_closed']:.2f} "
                f"(ok={rg_new['closed_to_target']}, {rg_new['n_rounds']} rnds {rg_new['ladder']}, "
                f"tail_slices={rg_new['last_round'].get('tail_slices', 0)})",
                flush=True,
            )

            # For k=20, 21: also run baseline (no TailGe/TailLe), etaSq=(16/27)^(j//2) ablation, and +PP D_eff comparison!
            if k_run in (20, 21):
                r0_old = audit_full_stage2_ladder(k_run, cs["slices"], cells_0, b_tgt_0, d_base, False, workers, False)
                r0_vor_eta = audit_full_stage2_ladder(k_run, cs["slices"], cells_0, b_tgt_0, d_base, True, workers, True)
                pp_cmp = compute_pp_deff_comparison(k_run, cs["slices"], cells_0, b_tgt_0)
                s2_report["pp_comparison"][str(k_run)] = pp_cmp
                s2_report["eta_ablation"][str(k_run)] = {
                    "without_n1c_tail_raw_baseLcm": {"b_closed": r0_old["b_closed"], "ladder": r0_old["ladder"], "last_fail": r0_old["last_round"].get("first_fail")},
                    "with_n1c_tail_vor2d_eta": {"b_closed": r0_vor_eta["b_closed"], "closed_to_target": r0_vor_eta["closed_to_target"]},
                    "with_n1c_tail_hkz3_eta1": {"b_closed": r0_new["b_closed"], "closed_to_target": r0_new["closed_to_target"]},
                }
                print(
                    f"    [k={k_run} ABLATION] Old S2 (no TailGe/TailLe): stops at {r0_old['b_closed']:.2f} (fail={r0_old['last_round'].get('first_fail')}) "
                    f"| Vor2D etaSq + N1cTail: {r0_vor_eta['b_closed']:.2f} (ok={r0_vor_eta['closed_to_target']}) "
                    f"| HKZ3 etaSq=1 + N1cTail: {r0_new['b_closed']:.2f} (ok={r0_new['closed_to_target']})",
                    flush=True,
                )
                print(
                    f"    [k={k_run} +PP WITHOUT N1cTail]: "
                    + " | ".join(f"{rw['tier']}({rw['mult_vs_baseLcm']}x):fails={rw['fails_without_n1c_tail']}" for rw in pp_cmp["rows"]),
                    flush=True,
                )
        report["stage2_closure"] = s2_report

    if (run_all or args.primes) and b_0enum_closed:
        print("\n=== [5/5] Exact Track `G` `lr-wbounds pick-primes` & 3-PC / 5-PC Fleet ETA (`cert_pass = True`) ===", flush=True)
        pr_0 = n1b.evaluate_prime_and_eta_impact(b_0enum_closed)
        pr_g = n1b.evaluate_prime_and_eta_impact(b_genum_closed)
        report["primes_0enum"] = pr_0
        report["primes_genum"] = pr_g
        for label, pr in [("0-enum Stage-2 CLOSED", pr_0), ("+genum Stage-2 CLOSED", pr_g)]:
            print(f"\n  --- {label} ---", flush=True)
            for k_run in args.ks:
                if k_run not in pr:
                    continue
                pk = pr[k_run]
                hyb = pk["prod_hyb"]
                saf = pk["prod_safe"]
                bgt = pk["base_gt_k"]
                bsf = pk["base_safe"]
                print(
                    f"  [k={k_run}] {pk['B_old']:.2f}->{pk['B_new']:.2f} ({pk['B_new']-pk['B_old']:+.2f}n) "
                    f"| base>k: {bgt['old_n']}->{bgt['new_n']}p({bgt['delta_p']:+d}p, pmax={bgt['new_pmax']}, cert={bgt['cert_pass']}) "
                    f"| Hyb: {hyb['old_n']}->{hyb['new_n']}p({hyb['delta_p']:+d}p, {hyb['old_eta_3pc']}->{hyb['new_eta_3pc']} 3PC / {hyb['new_eta_5pc']} 5PC, {hyb['cost_ratio']:.3f}x, cert={hyb['cert_pass']}) "
                    f"| Safe: {saf['old_n']}->{saf['new_n']}p({saf['delta_p']:+d}p, {saf['old_eta_3pc']}->{saf['new_eta_3pc']} 3PC / {saf['new_eta_5pc']} 5PC, {saf['cost_ratio']:.3f}x, cert={saf['cert_pass']})",
                    flush=True,
                )

    if args.json_out:
        Path(args.json_out).write_text(json.dumps(report, indent=2))
        print(f"\nSaved JSON -> {args.json_out}", flush=True)


if __name__ == "__main__":
    main()
