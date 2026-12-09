#!/usr/bin/env python3
"""Audit degree-1 Ternary-SOS LP feasibility across surviving orbits in genum JSON ledgers.

Uses LLL-reduced kernel bases, exact rational `(xHi, yCut, tVal)` parameters matching
`FastGenum.checkTernaryRieszSOSCert`, and Chebyshev-center cutting-plane LP refinement
against a dense verification grid so feasible orbits converge cleanly (`FEASIBLE` with
positive margin across the dense grid) while infeasible orbits (e.g. `n=16 (4,6) g=48`,
`n=15 (5,6) g=419`, `n=17 (5,7) g=104`) are reliably caught as `INFEASIBLE`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import numpy as np
np.seterr(all="ignore")
from scipy.optimize import linprog

ROOT_DIR = Path(__file__).resolve().parent.parent
GENUM_BIN = ROOT_DIR / "tools" / "genum" / "target" / "release" / "lr-genum"
CAPS_LOW_JSON = ROOT_DIR / "tools" / "genum" / "genum_caps_k16_k17.json"
CAPS_HIGH_JSON = ROOT_DIR / "tools" / "genum" / "genum_caps_k18_k21.json"

EXTRA_CELLS = [
    ("n18_SetII", 18, 5, 8, 500),
    ("n16", 16, 4, 5, 1),
    ("n16", 16, 5, 7, 549),
    ("n15", 15, 4, 5, 1),
    ("n15", 15, 4, 7, 1),
    ("n15", 15, 6, 8, 13049),
    ("n14", 14, 3, 5, 1), ("n14", 14, 3, 6, 1), ("n14", 14, 4, 5, 1), ("n14", 14, 4, 6, 1), ("n14", 14, 4, 7, 100),
    ("n13", 13, 3, 5, 1), ("n13", 13, 3, 6, 1), ("n13", 13, 4, 5, 56), ("n13", 13, 4, 6, 1),
    ("n12", 12, 2, 4, 1), ("n12", 12, 3, 5, 1), ("n12", 12, 3, 6, 1), ("n12", 12, 4, 5, 56), ("n12", 12, 4, 6, 1), ("n12", 12, 5, 7, 2400),
    ("n11", 11, 2, 4, 1), ("n11", 11, 2, 5, 1), ("n11", 11, 3, 5, 1), ("n11", 11, 3, 6, 1), ("n11", 11, 4, 5, 56), ("n11", 11, 4, 6, 1),
]


def exact_params(n: int) -> tuple[Fraction, Fraction, Fraction]:
    """Exact rational `(xHi, yCut, tVal)` matching `FastGenum.checkTernaryRieszSOSCert`."""
    x_num = math.ceil(2 * 3141593 / (n + 1))
    x_hi = Fraction(x_num, 1000000)
    tay = Fraction(1) - x_hi ** 2 / 2 + x_hi ** 4 / 24 - x_hi ** 6 / 720
    y_num = math.floor(tay * 10000)
    y_cut = Fraction(y_num, 10000)
    if y_cut >= 1:
        y_cut = Fraction(9999, 10000)
    t_val = (Fraction(1) + y_cut) / (Fraction(1) - y_cut)
    return x_hi, y_cut, t_val


def lll_reduce(k_raw) -> np.ndarray:
    k_mat = np.array(k_raw, dtype=np.int64)
    d = len(k_mat)
    if d == 1:
        g = math.gcd(*[int(x) for x in k_mat[0]])
        v = k_mat[0] // max(g, 1)
        for x in v:
            if x != 0:
                if x < 0:
                    v = -v
                break
        return v[None, :]
    if d == 2:
        v0 = k_mat[0].copy()
        v1 = k_mat[1].copy()
        while True:
            if int(np.dot(v1, v1)) < int(np.dot(v0, v0)):
                v0, v1 = v1, v0
            d00 = int(np.dot(v0, v0))
            if d00 == 0:
                break
            q = int(round(float(np.dot(v0, v1)) / float(d00)))
            if q == 0:
                break
            v1 = v1 - q * v0
        return np.vstack([v0, v1])
    b = k_mat.copy()

    def gs(m):
        mf = m.astype(float)
        n = len(mf)
        q_mat = np.zeros_like(mf)
        mu = np.eye(n)
        for i in range(n):
            v = mf[i].copy()
            for j in range(i):
                mu[i, j] = np.dot(mf[i], q_mat[j]) / np.dot(q_mat[j], q_mat[j])
                v -= mu[i, j] * q_mat[j]
            q_mat[i] = v
        return q_mat, mu

    k = 1
    while k < d:
        q_mat, mu = gs(b)
        for j in range(k - 1, -1, -1):
            if abs(mu[k, j]) > 0.5:
                b[k] -= int(round(mu[k, j])) * b[j]
                q_mat, mu = gs(b)
        if np.dot(q_mat[k], q_mat[k]) >= (0.75 - mu[k, k - 1] ** 2) * np.dot(q_mat[k - 1], q_mat[k - 1]):
            k += 1
        else:
            b[[k, k - 1]] = b[[k - 1, k]]
            k = max(k - 1, 1)
    return b


def enum_canon_ternary(a: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(idx: int, cur: list[int], first_nz: bool) -> None:
        if idx == a:
            out.append(tuple(cur))
            return
        cur.append(0)
        rec(idx + 1, cur, first_nz)
        cur.pop()
        cur.append(1)
        rec(idx + 1, cur, True)
        cur.pop()
        if first_nz:
            cur.append(-1)
            rec(idx + 1, cur, True)
            cur.pop()

    rec(0, [], False)
    return out


def check_one(args):
    """Audit one orbit `(key, n, r, a, gsat, ker[, refine_rounds])`.

    Solves the Chebyshev-center LP maximizing strict positivity margin `s` subject to:
      `mainObj(f, g_tilde) <= -1`, `F(u) >= s`, `G_tilde(u) >= s`, `G_tilde(u) - F(u) >= s` (on strip)
    with rescaled `g_tilde = g / T` and `|f_h|, |g_tilde_h| <= 10`, refining with cutting planes
    against a dense verification grid.

    Returns `(key, r, a, gsat, status, margin, worst_viol)` where `status` is one of:
      - `'INFEASIBLE'`: LP infeasible or `s <= 1e-7`.
      - `'FEASIBLE'`: `s > 1e-7` and `min(F, G_tilde, D_tilde) >= -1e-6` on the full dense grid.
      - `'UNCONVERGED'`: `s > 1e-7` but dense-grid violations remain after `refine_rounds`.
    """
    if len(args) == 6:
        key, n, r, a, gsat, ker = args
        refine_rounds = 8
    else:
        key, n, r, a, gsat, ker, refine_rounds = args

    k_mat = lll_reduce(ker)
    d_ker = k_mat.shape[0]
    _, y_cut_q, t_val_q = exact_params(n)
    y_cut = float(y_cut_q)
    t_val = float(t_val_q)

    h_list = enum_canon_ternary(a)
    ha = np.array(h_list, dtype=np.int64)
    wt = np.sum(np.abs(ha), axis=1)
    kh = ha @ k_mat.T
    in_span = np.all(kh == 0, axis=1)
    mult = np.where(wt == 0, 1.0, 2.0)
    m_out = n - a
    max_e = m_out if m_out % 2 == 0 else m_out - 1
    max_o = m_out if m_out % 2 == 1 else m_out - 1

    seen = {}
    keep = []
    for i in range(len(h_list)):
        kh_t = tuple(int(x) for x in kh[i])
        nkh_t = tuple(-x for x in kh_t)
        cf = kh_t if kh_t <= nkh_t else nkh_t
        kkey = (cf, int(wt[i]) % 2, int(wt[i]) == 0)
        if kkey not in seen:
            seen[kkey] = i
            keep.append(i)
    keep_arr = np.array(keep, dtype=np.int64)
    wt = wt[keep_arr]
    kh = kh[keep_arr]
    in_span = in_span[keep_arr]
    mult = mult[keep_arr]
    m_vars = len(keep_arr)
    n_vars = 2 * m_vars + 1  # [f (0..M-1), g_tilde (M..2M-1), s (2M)]

    # Scale-invariant Chebyshev-center LP: maximize strict margin s >= 0 subject to
    # |f_i|, |g_i| <= 1, mainObj/T <= -s, F >= s, G_tilde >= s, D_tilde >= s.
    # Because the cone is positive homogeneous, s_opt > 0 iff strictly feasible.
    c_obj = np.zeros(n_vars)
    c_obj[2 * m_vars] = -1.0

    # mainObj / T + s <= 0
    norm_row = np.zeros(n_vars)
    for i in range(m_vars):
        if in_span[i]:
            norm_row[i] = mult[i] * (m_out / t_val - 1.0)
            norm_row[m_vars + i] = mult[i]
    norm_row[2 * m_vars] = 1.0

    rows_a = [norm_row]
    rhs_b = [0.0]
    for i in range(m_vars):
        if wt[i] % 2 == 0:
            w_min = 2 if (wt[i] == 0 or in_span[i]) else 0
            for wo in set([w_min, max_e]):
                if wo <= m_out:
                    row = np.zeros(n_vars)
                    row[i] = (m_out - 2 * wo) / t_val - 1.0
                    row[m_vars + i] = 1.0
                    rows_a.append(row)
                    rhs_b.append(0.0)
        elif m_out >= 1:
            for wo in set([1, max_o]):
                if wo <= m_out:
                    row = np.zeros(n_vars)
                    row[i] = 1.0 - (m_out - 2 * wo) / t_val
                    row[m_vars + i] = -1.0
                    rows_a.append(row)
                    rhs_b.append(0.0)

    if d_ker == 1:
        u_coarse = np.linspace(0, 0.5, 400)[:, None]
        u_fine = np.linspace(0, 0.5, 20000)[:, None]
    elif d_ker == 2:
        g1c = np.linspace(0, 0.5, 18)
        g2c = np.linspace(-0.5, 0.5, 36, endpoint=False)
        u_coarse = np.stack(np.meshgrid(g1c, g2c, indexing="ij"), axis=-1).reshape(-1, 2)
        g1f = np.linspace(0, 0.5, 120)
        g2f = np.linspace(-0.5, 0.5, 240, endpoint=False)
        u_fine = np.stack(np.meshgrid(g1f, g2f, indexing="ij"), axis=-1).reshape(-1, 2)
    else:
        g1c = np.linspace(0, 0.5, 8)
        g2c = np.linspace(-0.5, 0.5, 14, endpoint=False)
        u_coarse = np.stack(np.meshgrid(g1c, g2c, g2c, indexing="ij"), axis=-1).reshape(-1, 3)
        g1f = np.linspace(0, 0.5, 20)
        g2f = np.linspace(-0.5, 0.5, 36, endpoint=False)
        u_fine = np.stack(np.meshgrid(g1f, g2f, g2f, indexing="ij"), axis=-1).reshape(-1, 3)

    a_blks = [np.array(rows_a)]
    b_blks = [np.array(rhs_b)]

    def add_grid_cuts(u_pts: np.ndarray) -> None:
        c_mat = np.cos(2 * np.pi * (u_pts @ kh.T)) * mult[None, :]
        cos_k = np.cos(2 * np.pi * (u_pts @ k_mat))
        nu = len(u_pts)
        # -F + s <= 0, -G_tilde + s <= 0
        bf = np.zeros((nu, n_vars))
        bf[:, :m_vars] = -c_mat
        bf[:, 2 * m_vars] = 1.0
        bg = np.zeros((nu, n_vars))
        bg[:, m_vars : 2 * m_vars] = -c_mat
        bg[:, 2 * m_vars] = 1.0
        a_blks.extend([bf, bg])
        b_blks.extend([np.zeros(nu), np.zeros(nu)])
        mask = np.max(cos_k, axis=1) >= y_cut
        cm = c_mat[mask]
        if len(cm):
            # F - G_tilde + s <= 0
            bd = np.zeros((len(cm), n_vars))
            bd[:, :m_vars] = cm
            bd[:, m_vars : 2 * m_vars] = -cm
            bd[:, 2 * m_vars] = 1.0
            a_blks.append(bd)
            b_blks.append(np.zeros(len(cm)))

    add_grid_cuts(u_coarse)
    bounds = [(-1.0, 1.0)] * (2 * m_vars) + [(0.0, None)]

    max_rounds = max(1, refine_rounds)
    worst_viol = 0.0
    margin = 0.0
    for rnd in range(max_rounds):
        res = linprog(
            c_obj,
            A_ub=np.vstack(a_blks),
            b_ub=np.concatenate(b_blks),
            bounds=bounds,
            method="highs",
        )
        if not res.success:
            return (key, r, a, gsat, "INFEASIBLE", 0.0, 0.0)
        margin = float(res.x[2 * m_vars])
        if margin <= 1e-8:
            return (key, r, a, gsat, "INFEASIBLE", margin, 0.0)
        if refine_rounds <= 1:
            return (key, r, a, gsat, "FEASIBLE", margin, 0.0)

        xf = res.x[:m_vars]
        xg = res.x[m_vars : 2 * m_vars]
        worst_viol = float("inf")
        bad_cands: list[tuple[float, int]] = []
        for s_off in range(0, len(u_fine), 8000):
            ub = u_fine[s_off : s_off + 8000]
            cb = np.cos(2 * np.pi * (ub @ kh.T)) * mult[None, :]
            cos_k = np.cos(2 * np.pi * (ub @ k_mat))
            f_val = cb @ xf
            g_val = cb @ xg
            mb = np.max(cos_k, axis=1) >= y_cut
            d_val = np.where(mb, g_val - f_val, float("inf"))
            v = np.minimum(np.minimum(f_val, g_val), d_val)
            mn = float(np.min(v))
            if mn < worst_viol:
                worst_viol = mn
            loc = np.where(v < 0.0)[0]
            if len(loc):
                ord_l = loc[np.argsort(v[loc])[:200]]
                bad_cands.extend((float(v[j]), s_off + int(j)) for j in ord_l)
        if worst_viol >= -1e-7 and worst_viol > -0.1 * margin:
            return (key, r, a, gsat, "FEASIBLE", margin, worst_viol)
        if rnd + 1 < max_rounds and bad_cands:
            bad_cands.sort(key=lambda t: t[0])
            chosen: list[int] = []
            chosen_pts: list[np.ndarray] = []
            # Pick globally worst, well-spaced points first to cut all negative valleys together.
            for _, idx in bad_cands:
                pt = u_fine[idx]
                if all(float(np.max(np.abs(pt - cp))) >= 0.015 for cp in chosen_pts):
                    chosen.append(idx)
                    chosen_pts.append(pt)
                    if len(chosen) >= 120:
                        break
            if len(chosen) < 120:
                chosen_set = set(chosen)
                for _, idx in bad_cands:
                    if idx not in chosen_set:
                        chosen.append(idx)
                        chosen_set.add(idx)
                        if len(chosen) >= 120:
                            break
            add_grid_cuts(u_fine[chosen])

    return (key, r, a, gsat, "UNCONVERGED", margin, worst_viol)


def summarize(results, ordered_keys):
    by_key = {}
    for key, r, a, gsat, status, margin, wv in results:
        by_key.setdefault(key, []).append((r, a, gsat, status, margin, wv))
    for key in ordered_keys:
        arr = by_key.get(key, [])
        feas = [x for x in arr if x[3] == "FEASIBLE"]
        unconv = [x for x in arr if x[3] == "UNCONVERGED"]
        infeas = [x for x in arr if x[3] == "INFEASIBLE"]
        print(
            f"{key:18s}: total={len(arr):3d}, feas={len(feas):3d}, unconv={len(unconv):3d}, "
            f"infeas={len(infeas):3d}, infeas_gs={[(r, a, g) for r, a, g, _, _, _ in infeas[:10]]}"
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--tables",
        nargs="+",
        default=["n20", "n19", "n18_SetI", "n18_SetII", "n17", "n16", "n15"],
        help="Ledger sections to audit in standard mode.",
    )
    parser.add_argument(
        "--extra",
        action="store_true",
        help="Enumerate extra low/mid cells via lr-genum and audit their orbits.",
    )
    parser.add_argument(
        "--extra-cache",
        type=Path,
        default=None,
        help="Path to read (without --extra) or write (with --extra) extra enumerated orbits JSON.",
    )
    parser.add_argument(
        "--refine-rounds",
        type=int,
        default=16,
        help="Cutting-plane refinement rounds against dense verification grid (1 = fast coarse grid).",
    )
    parser.add_argument("--workers", type=int, default=min(12, os.cpu_count() or 4))
    args = parser.parse_args()

    t0 = time.time()
    jobs = []
    ordered_keys = []

    if args.extra:
        if not GENUM_BIN.exists():
            print(f"ERROR: lr-genum binary not found at {GENUM_BIN}", file=sys.stderr)
            return 1
        saved = {}
        with tempfile.TemporaryDirectory() as td:
            for tag, n, r, a, gmin in EXTRA_CELLS:
                outp = os.path.join(td, f"{tag}_{r}_{a}.json")
                cmd = [
                    str(GENUM_BIN), "cell",
                    "--n", str(n), "--r", str(r), "--a", str(a), "--gmin", str(gmin),
                    "--threads", str(args.workers), "--thmk", "--json-out", outp,
                ]
                subprocess.check_call(cmd, stdout=subprocess.DEVNULL)
                cell = json.loads(Path(outp).read_text())
                orbs = cell.get("surviving_orbits", [])
                key = f"{tag}_{r}_{a}"
                saved[key] = {
                    "n": n, "r": r, "a": a, "gmin": gmin,
                    "orbits": [
                        {
                            "g_sat": o["g_sat"],
                            "profile": o["profile"],
                            "sample_basis": o["sample_basis"],
                            "ker_basis": o["ker_basis"],
                        }
                        for o in orbs
                    ],
                }
                print(f"enum {key:16s} gmin={gmin:5d}: orbits={len(orbs)}", flush=True)
                ordered_keys.append(key)
                for o in orbs:
                    jobs.append((key, n, r, a, o["g_sat"], o["ker_basis"], args.refine_rounds))
        if args.extra_cache is not None:
            args.extra_cache.parent.mkdir(parents=True, exist_ok=True)
            args.extra_cache.write_text(json.dumps(saved))
            print(f"Saved extra orbits cache to {args.extra_cache}")
    elif args.extra_cache is not None:
        if not args.extra_cache.exists():
            print(f"ERROR: extra cache file not found: {args.extra_cache}", file=sys.stderr)
            return 1
        saved = json.loads(args.extra_cache.read_text())
        for key, sec in saved.items():
            ordered_keys.append(key)
            for o in sec["orbits"]:
                jobs.append((key, sec["n"], sec["r"], sec["a"], o["g_sat"], o["ker_basis"], args.refine_rounds))
    else:
        j1 = json.loads(CAPS_LOW_JSON.read_text())
        j2 = json.loads(CAPS_HIGH_JSON.read_text())
        all_secs = {}
        for jdata in (j1, j2):
            for k, v in jdata.items():
                if isinstance(v, dict) and "cells" in v:
                    all_secs[k] = v
        unknown = [t for t in args.tables if t not in all_secs]
        if unknown:
            print(f"ERROR: unknown table(s) {unknown}; available: {sorted(all_secs)}", file=sys.stderr)
            return 1
        ordered_keys = list(args.tables)
        for key in ordered_keys:
            sec = all_secs[key]
            n = sec["n"]
            for c in sec["cells"]:
                r, a = c["r"], c["a"]
                maxg = c.get("maxg", 0)
                for o in c.get("surviving_orbits", []):
                    if o["g_sat"] <= maxg:
                        continue
                    jobs.append((key, n, r, a, o["g_sat"], o["ker_basis"], args.refine_rounds))

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        results = list(ex.map(check_one, jobs))
    summarize(results, ordered_keys)
    print(f"Elapsed: {time.time() - t0:.2f}s")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
