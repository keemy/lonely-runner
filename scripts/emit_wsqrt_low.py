#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for `LonelyRunner/Sieve/StagedCellsWSqrt{12,13,14}.lean`.

Emits stacked `Mix(.70, .50)` (`q_sqrt(u) = 1 + (3/7)√u`, `Q_max = 10/7`, `w_max = 7/10`)
+ `HKZ-3 (γ₃³ = 2)` (`checkPoolHKZ3Nat`) + `φ₂` + Stage-2 `PddWaste` / `Dmax` closure
certificates for `k = 12, 13, 14` (`n = 11, 12, 13`), covering both Track `G` (via the
100% sound `mOut > 0` `GenumCapsLow.genumCaps{11,12,13}_clean` tables) and Track `P`
(zero `GenumCaps` dependency; `RelationCapsLow.scCap13` for `n = 13`).

Never modifies `tools/wbounds/` in the repository: copies `tools/wbounds/` into a
temporary scratch build directory, applies the low-`n` `Mix70_50 + HKZ-3` emitter patch,
compiles with `cargo build --release`, and runs the exact BigRat/BigUint solver + verifier.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
WBOUNDS_DIR = REPO_ROOT / "tools" / "wbounds"
GENUM_CAPS_LOW_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsLow.lean"
GENUM_VERIFIED_LOW_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumVerifiedLow.lean"
RELCAPS_LOW_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "RelationCapsLow.lean"
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"


def parse_lean_cap_list(lean_path: Path, def_name: str) -> List[Tuple[int, int, int]]:
    """Parse `def <def_name> : List CellCapEntry := [...]` from a Lean file."""
    txt = lean_path.read_text()
    m = re.search(
        rf"def\s+{re.escape(def_name)}\s*:\s*List\s+(?:GenumCaps\.)?CellCapEntry\s*:=\s*\[(.*?)\]",
        txt,
        re.S,
    )
    if not m:
        raise ValueError(f"Could not find `def {def_name}` in {lean_path}")
    body = m.group(1)
    entries: List[Tuple[int, int, int]] = []
    for cm in re.finditer(
        r"\{\s*r\s*:=\s*(\d+)\s*,\s*a\s*:=\s*(\d+)\s*,\s*maxg\s*:=\s*(\d+)\s*\}",
        body,
    ):
        entries.append((int(cm.group(1)), int(cm.group(2)), int(cm.group(3))))
    if not entries:
        raise ValueError(f"Parsed 0 entries for `{def_name}` in {lean_path}")
    return entries


def build_caps_json_payload(extra_caps_path: Path | None = None) -> Dict[str, object]:
    """Assemble exact cap tables from Lean sources for Rust consumption."""
    payload: Dict[str, object] = {}
    for n in (11, 12, 13):
        clean_entries = parse_lean_cap_list(GENUM_CAPS_LOW_LEAN, f"genumCaps{n}_clean")
        legacy_entries = parse_lean_cap_list(GENUM_CAPS_LOW_LEAN, f"genumCaps{n}")
        payload[f"n{n}_clean"] = {
            "cells": [{"r": r, "a": a, "maxg": mg} for (r, a, mg) in clean_entries]
        }
        payload[f"n{n}_legacy"] = {
            "cells": [{"r": r, "a": a, "maxg": mg} for (r, a, mg) in legacy_entries]
        }
    verif11 = parse_lean_cap_list(GENUM_VERIFIED_LOW_LEAN, "genumCaps11_verified")
    payload["n11_verified"] = {
        "cells": [{"r": r, "a": a, "maxg": mg} for (r, a, mg) in verif11]
    }
    if extra_caps_path is not None:
        extra = json.loads(extra_caps_path.read_text())
        for n in (11, 12, 13):
            key = f"n{n}"
            if key in extra:
                cells = extra[key]["cells"] if isinstance(extra[key], dict) and "cells" in extra[key] else extra[key]
                payload[f"n{n}_extra"] = {"cells": cells}
    return payload


def build_rust_patch() -> str:
    """Return Rust source appended to `staged_lin.rs` for low-`n` `Mix70_50 + HKZ-3` solving & Lean emission."""
    return r"""
// ==============================================================================
// Low-n (k = 12, 13, 14; n = 11, 12, 13) Stacked Mix(.70, .50) + HKZ-3 Emitter
// ==============================================================================

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

fn reduce_u64(n: u64, d: u64) -> (u64, u64) {
    if n == 0 {
        return (0, 1);
    }
    let g = gcd_u64(n, d);
    (n / g, d / g)
}

fn big_pow_u64(base: u64, exp: u32) -> BigUint {
    BigUint::from_u64(base).pow(exp)
}

/// Exact mirror of `SqrtMetricW.checkBotGridOkSqrtPos` / `checkBotGridOkSqrtNeg` (`t = √u`).
fn check_bot_grid_ok_wsqrt_t(gd: &GridDataTwoSided) -> bool {
    if gd.grid.is_empty() {
        return false;
    }
    let n = gd.n as u32;
    let b_num = gd.b_num;
    let b_den = gd.b_den;
    let cb_num = gd.cb_num;
    let cb_den = gd.cb_den;
    let ci_num = gd.ci_num;
    let ci_den = gd.ci_den;
    if b_den == 0 || b_num < b_den || cb_num == 0 || cb_den == 0 || ci_num == 0 || ci_den == 0 {
        return false;
    }
    let g0 = &gd.grid[0];
    if gd.is_pos {
        if big_pow_u64(ci_num, 10).mul(&big_pow_u64(b_num, 7))
            > big_pow_u64(ci_den, 10).mul(&big_pow_u64(b_den, 7))
        {
            return false;
        }
        if big_pow_u64(cb_num, n)
            .mul(&big_pow_u64(g0.a_num, 4))
            .mul(&big_pow_u64(g0.r_num, n))
            > big_pow_u64(cb_den, n)
                .mul(&big_pow_u64(g0.a_den, 4))
                .mul(&big_pow_u64(g0.r_den, n))
        {
            return false;
        }
    } else {
        if big_pow_u64(cb_num, n).mul(&big_pow_u64(g0.a_num, 4))
            > big_pow_u64(cb_den, n).mul(&big_pow_u64(g0.a_den, 4))
        {
            return false;
        }
        if big_pow_u64(ci_num, n).mul(&big_pow_u64(g0.a_num, 4))
            > big_pow_u64(ci_den, n).mul(&big_pow_u64(g0.a_den, 4))
        {
            return false;
        }
    }
    for g in &gd.grid {
        if g.a_num == 0 || g.a_num > g.a_den || g.w_den == 0 || g.r_num == 0 || g.r_den == 0 {
            return false;
        }
        let t2 = (g.a_num as u128) * (g.a_num as u128);
        let d3 = (g.a_den as u128) * (g.a_den as u128) * (g.a_den as u128);
        let qn = 7u128 * (g.a_den as u128) + 3u128 * (g.a_num as u128);
        let lhs_w = BigUint::from_u128(7).mul(&BigUint::from_u128(t2)).mul(&BigUint::from_u128(t2)).mul_u64(g.w_den);
        let rhs_w = BigUint::from_u64(g.w_num).mul(&BigUint::from_u128(d3)).mul(&BigUint::from_u128(qn));
        if gd.is_pos {
            if lhs_w > rhs_w {
                return false;
            }
            let e_lhs = big_pow_u64(b_num, g.w_num as u32).mul(&big_pow_u64(g.r_den, g.w_den as u32));
            let e_rhs = big_pow_u64(g.r_num, g.w_den as u32).mul(&big_pow_u64(b_den, g.w_num as u32));
            if e_lhs > e_rhs {
                return false;
            }
        } else {
            if rhs_w > lhs_w {
                return false;
            }
            let e_lhs = big_pow_u64(g.r_num, g.w_den as u32).mul(&big_pow_u64(b_den, g.w_num as u32));
            let e_rhs = big_pow_u64(b_num, g.w_num as u32).mul(&big_pow_u64(g.r_den, g.w_den as u32));
            if e_lhs > e_rhs {
                return false;
            }
        }
    }
    let last = gd.grid.last().unwrap();
    if last.a_num != last.a_den {
        return false;
    }
    for win in gd.grid.windows(2) {
        let g1 = &win[0];
        let g2 = &win[1];
        if (g1.a_num as u128) * (g2.a_den as u128) >= (g2.a_num as u128) * (g1.a_den as u128) {
            return false;
        }
        let q1n = 7 * g1.a_den + 3 * g1.a_num;
        let q1d = 7 * g1.a_den;
        if gd.is_pos {
            let lhs = big_pow_u64(cb_num, n)
                .mul(&big_pow_u64(g2.a_num, 4))
                .mul(&big_pow_u64(g2.r_num, n))
                .mul(&big_pow_u64(q1d, n));
            let rhs = big_pow_u64(cb_den, n)
                .mul(&big_pow_u64(g2.a_den, 4))
                .mul(&big_pow_u64(g2.r_den, n))
                .mul(&big_pow_u64(q1n, n));
            if lhs > rhs {
                return false;
            }
        } else {
            let lhs1 = big_pow_u64(cb_num, n)
                .mul(&big_pow_u64(g2.a_num, 4))
                .mul(&big_pow_u64(g1.r_den, n))
                .mul(&big_pow_u64(q1d, n));
            let rhs1 = big_pow_u64(cb_den, n)
                .mul(&big_pow_u64(g2.a_den, 4))
                .mul(&big_pow_u64(g1.r_num, n))
                .mul(&big_pow_u64(q1n, n));
            if lhs1 > rhs1 {
                return false;
            }
            let lhs2 = big_pow_u64(ci_num, n)
                .mul(&big_pow_u64(g2.a_num, 4))
                .mul(&big_pow_u64(g1.r_den, n));
            let rhs2 = big_pow_u64(ci_den, n)
                .mul(&big_pow_u64(g2.a_den, 4))
                .mul(&big_pow_u64(g1.r_num, n));
            if lhs2 > rhs2 {
                return false;
            }
        }
    }
    true
}

/// Build exact `t = √u` two-sided grid matching `SqrtMetricW.checkBotGridOkSqrt{Pos,Neg}`.
fn build_grid_wsqrt_t(
    n: usize,
    ctag: &str,
    is_pos: bool,
    base_rat: &BigRat,
    target_g: usize,
) -> GridDataTwoSided {
    let b_num = base_rat.num.to_u64().unwrap();
    let b_den = base_rat.den.to_u64().unwrap();
    let b_f = (b_num as f64) / (b_den as f64);
    let lam = if is_pos { b_f.ln() } else { -b_f.ln() };

    let w_of_t = |t: f64| -> f64 { (7.0 * t.powi(4)) / (7.0 + 3.0 * t) };
    let q_of_t = |t: f64| -> f64 { 1.0 + (3.0 / 7.0) * t };
    let g_out_of_t = |t: f64| -> f64 { q_of_t(t) * (-lam * w_of_t(t)).exp() / t.powf(4.0 / (n as f64)) };
    let g_in_of_t = |t: f64| -> f64 { (-lam * w_of_t(t)).exp() / t.powf(4.0 / (n as f64)) };

    let mut cb_cont = f64::INFINITY;
    let mut ci_cont = f64::INFINITY;
    let steps = 20000usize;
    for i in 1..=steps {
        let t = (i as f64) / (steps as f64);
        let go = g_out_of_t(t);
        if go < cb_cont {
            cb_cont = go;
        }
        let gi = g_in_of_t(t);
        if gi < ci_cont {
            ci_cont = gi;
        }
    }
    if is_pos {
        ci_cont = b_f.powf(-0.7);
    }

    let t_den_grid: u64 = 4096;
    let w_scale: u64 = 4000;
    let r_scale: u64 = 50000;
    let c_scale: u64 = 50000;

    let make_pt = |tn_raw: u64| -> crate::schur_w::GridPt {
        let (t_num, t_den) = reduce_u64(tn_raw, t_den_grid);
        let t_f = (t_num as f64) / (t_den as f64);
        let w_f = w_of_t(t_f);
        let t2 = (t_num as u128) * (t_num as u128);
        let d3 = (t_den as u128) * (t_den as u128) * (t_den as u128);
        let qn = 7u128 * (t_den as u128) + 3u128 * (t_num as u128);
        let mut wn_raw = if is_pos {
            ((w_f * (w_scale as f64)).ceil() as u64).max(1)
        } else {
            ((w_f * (w_scale as f64)).floor() as u64).max(1)
        };
        loop {
            let (wn, wd) = reduce_u64(wn_raw, w_scale);
            let lhs_w = BigUint::from_u128(7).mul(&BigUint::from_u128(t2)).mul(&BigUint::from_u128(t2)).mul_u64(wd);
            let rhs_w = BigUint::from_u64(wn).mul(&BigUint::from_u128(d3)).mul(&BigUint::from_u128(qn));
            let ok = if is_pos { lhs_w <= rhs_w } else { rhs_w <= lhs_w };
            if ok {
                break;
            }
            if is_pos {
                wn_raw += 1;
            } else {
                wn_raw = wn_raw.saturating_sub(1);
                if wn_raw == 0 {
                    break;
                }
            }
        }
        let (w_num, w_den) = reduce_u64(wn_raw, w_scale);
        let r_f = b_f.powf((w_num as f64) / (w_den as f64));
        let mut rn_raw = if is_pos {
            ((r_f * (r_scale as f64)).ceil() as u64).max(1)
        } else {
            ((r_f * (r_scale as f64)).floor() as u64).max(1)
        };
        loop {
            let (rn, rd) = reduce_u64(rn_raw, r_scale);
            let ok = if is_pos {
                big_pow_u64(b_num, w_num as u32).mul(&big_pow_u64(rd, w_den as u32))
                    <= big_pow_u64(rn, w_den as u32).mul(&big_pow_u64(b_den, w_num as u32))
            } else {
                big_pow_u64(rn, w_den as u32).mul(&big_pow_u64(b_den, w_num as u32))
                    <= big_pow_u64(b_num, w_num as u32).mul(&big_pow_u64(rd, w_den as u32))
            };
            if ok {
                return crate::schur_w::GridPt {
                    a_num: t_num,
                    a_den: t_den,
                    w_num,
                    w_den,
                    r_num: rn,
                    r_den: rd,
                };
            }
            if is_pos {
                rn_raw += 1;
            } else {
                rn_raw -= 1;
            }
        }
    };

    let try_build = |alpha: f64| -> Option<GridDataTwoSided> {
        let cb_f = cb_cont * alpha;
        let ci_f = if is_pos { ci_cont } else { ci_cont * alpha };
        let max_c = if is_pos { cb_f } else { cb_f.max(ci_f) };
        let mut t0_n = ((max_c.powf(-(n as f64) / 4.0) * (t_den_grid as f64)).floor() as u64).clamp(1, t_den_grid - 1);
        while t0_n > 1 {
            let p0 = make_pt(t0_n);
            let t0 = (p0.a_num as f64) / (p0.a_den as f64);
            let r0 = (p0.r_num as f64) / (p0.r_den as f64);
            let ok = if is_pos {
                cb_f * t0.powf(4.0 / (n as f64)) * r0 <= 0.99995
            } else {
                cb_f * t0.powf(4.0 / (n as f64)) <= 0.99995 && ci_f * t0.powf(4.0 / (n as f64)) <= 0.99995
            };
            if ok {
                break;
            }
            t0_n -= 1;
        }
        let mut pts = Vec::with_capacity(target_g + 2);
        pts.push(make_pt(t0_n));
        let mut cur_n = t0_n;
        while cur_n < t_den_grid {
            if pts.len() >= target_g {
                return None;
            }
            let g1 = pts.last().unwrap().clone();
            let t1 = (g1.a_num as f64) / (g1.a_den as f64);
            let q1 = q_of_t(t1);
            let r1 = (g1.r_num as f64) / (g1.r_den as f64);
            let mut lo = cur_n + 1;
            let mut hi = t_den_grid;
            let mut best_next = None;
            while lo <= hi {
                let mid = (lo + hi) / 2;
                let g2 = make_pt(mid);
                let t2 = (g2.a_num as f64) / (g2.a_den as f64);
                let r2 = (g2.r_num as f64) / (g2.r_den as f64);
                let ok = if is_pos {
                    cb_f * t2.powf(4.0 / (n as f64)) * r2 <= q1 * 0.99995
                } else {
                    cb_f * t2.powf(4.0 / (n as f64)) / r1 <= q1 * 0.99995
                        && ci_f * t2.powf(4.0 / (n as f64)) / r1 <= 0.99995
                };
                if ok {
                    best_next = Some((mid, g2));
                    lo = mid + 1;
                } else {
                    if mid == cur_n + 1 {
                        break;
                    }
                    hi = mid - 1;
                }
            }
            let (nxt_n, nxt_pt) = best_next?;
            pts.push(nxt_pt);
            cur_n = nxt_n;
        }

        let mut cb_raw = ((cb_f * (c_scale as f64)).floor() as u64).max(1);
        let mut ci_raw = ((ci_f * (c_scale as f64)).floor() as u64).max(1);
        if is_pos {
            loop {
                let (cn, cd) = reduce_u64(ci_raw, c_scale);
                if big_pow_u64(cn, 10).mul(&big_pow_u64(b_num, 7))
                    <= big_pow_u64(cd, 10).mul(&big_pow_u64(b_den, 7))
                {
                    break;
                }
                ci_raw -= 1;
            }
        }
        loop {
            let (cbn, cbd) = reduce_u64(cb_raw, c_scale);
            let (cin, cid) = reduce_u64(ci_raw, c_scale);
            let gd = GridDataTwoSided {
                metric: Metric::Mix70_50,
                n,
                ctag: ctag.to_string(),
                is_pos,
                b_num,
                b_den,
                cb_num: cbn,
                cb_den: cbd,
                ci_num: cin,
                ci_den: cid,
                grid: pts.clone(),
            };
            if check_bot_grid_ok_wsqrt_t(&gd) {
                return Some(gd);
            }
            let mut dec_ci = false;
            if !is_pos {
                let g0 = &pts[0];
                if big_pow_u64(cin, n as u32).mul(&big_pow_u64(g0.a_num, 4))
                    > big_pow_u64(cid, n as u32).mul(&big_pow_u64(g0.a_den, 4))
                {
                    dec_ci = true;
                }
                for win in pts.windows(2) {
                    let g1 = &win[0];
                    let g2 = &win[1];
                    if big_pow_u64(cin, n as u32)
                        .mul(&big_pow_u64(g2.a_num, 4))
                        .mul(&big_pow_u64(g1.r_den, n as u32))
                        > big_pow_u64(cid, n as u32)
                            .mul(&big_pow_u64(g2.a_den, 4))
                            .mul(&big_pow_u64(g1.r_num, n as u32))
                    {
                        dec_ci = true;
                        break;
                    }
                }
            }
            if dec_ci {
                if ci_raw <= 1 {
                    return None;
                }
                ci_raw -= 1;
            } else {
                if cb_raw <= 1 {
                    return None;
                }
                cb_raw -= 1;
            }
        }
    };

    let mut lo = 0.90f64;
    let mut hi = 0.9998f64;
    let mut best: Option<GridDataTwoSided> = None;
    for _ in 0..16 {
        let mid = 0.5 * (lo + hi);
        if let Some(gd) = try_build(mid) {
            best = Some(gd);
            lo = mid;
        } else {
            hi = mid;
        }
    }
    best.unwrap_or_else(|| try_build(0.80).expect("failed to build wsqrt t-grid"))
}

fn build_two_sided_grids_wsqrt_t(n: usize, target_g: usize, workers: usize) -> Vec<GridDataTwoSided> {
    let bases = crate::schur_w::two_sided_bases_for_metric(Metric::Mix70_50);
    let w = workers.max(1).min(bases.len().max(1));
    let mut res: Vec<Option<GridDataTwoSided>> = vec![None; bases.len()];
    let next_idx = std::sync::atomic::AtomicUsize::new(0);
    let mux = std::sync::Mutex::new(&mut res);
    thread::scope(|s| {
        for _ in 0..w {
            s.spawn(|| loop {
                let idx = next_idx.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if idx >= bases.len() {
                    break;
                }
                let (ref tag, is_pos, ref br) = bases[idx];
                let gd = build_grid_wsqrt_t(n, tag, is_pos, br, target_g);
                assert!(check_bot_grid_ok_wsqrt_t(&gd));
                mux.lock().unwrap()[idx] = Some(gd);
            });
        }
    });
    res.into_iter().flatten().collect()
}

/// Exact bit-for-bit Rust mirror of `SqrtMetricW.checkCellBlockWSqrt` (`t = √u`, pure `BigUint`).
fn check_cell_block_wsqrt_t(
    n: u128,
    k: u128,
    rho: u128,
    j: u128,
    m_grid: u128,
    wl_num: u128,
    wl_den: u128,
    wh_num: u128,
    wh_den: u128,
    r_num: u128,
    d_num: u128,
    is_case_a: bool,
    lo: u128,
    hi: u128,
) -> bool {
    let n1 = n + 1;
    let rhs1 = rho * n1 - 2 * k;
    let rhs_sq = BigUint::from_u128(rhs1 * rhs1).mul(&BigUint::from_u128(d_num * d_num));
    let lhs0 = BigUint::from_u128(4 * r_num * r_num);
    let q_den = 7 * m_grid;
    let m3 = m_grid * m_grid * m_grid;
    let qa_den = 7 * m_grid + 3 * lo;
    let qb_num = 7 * m_grid + 3 * hi;
    let lo2 = lo * lo;
    let hi2 = hi * hi;
    let wa_num = 7 * lo2 * lo2;
    let wa_den = m3 * qa_den;
    let wb_num = 7 * hi2 * hi2;
    let wb_den = m3 * qb_num;

    let (feas, wfa_num, wfa_den, qfb_num, qfb_den) = if is_case_a {
        if k == 1 {
            let f = 7 * wh_den <= 10 * wh_num && 10 * wl_num <= 7 * n * wl_den;
            (f, 7u128, 10u128, 10u128, 7u128)
        } else {
            let wfa_n = 7 * wa_den + 10 * (k - 1) * wa_num;
            let wfa_d = 10 * wa_den;
            let wfb_n = 7 * wb_den + 10 * (k - 1) * wb_num;
            let wfb_d = 10 * wb_den;
            let tb_n = wfb_n + 7 * (n - k) * wb_den;
            let qfb_n = 10 * m_grid + (k - 1) * qb_num;
            let f = BigUint::from_u128(wfa_n).mul(&BigUint::from_u128(wh_den))
                <= BigUint::from_u128(wh_num).mul(&BigUint::from_u128(wfa_d))
                && BigUint::from_u128(wl_num).mul(&BigUint::from_u128(wfb_d))
                    <= BigUint::from_u128(tb_n).mul(&BigUint::from_u128(wl_den));
            (f, wfa_n, wfa_d, qfb_n, q_den)
        }
    } else {
        let wfa_n = k * wa_num;
        let wfa_d = wa_den;
        let wfa_p = 10 * wfa_n + 7 * wfa_d;
        let wfa_pd = 10 * wfa_d;
        let tb_n = 10 * k * wb_num + 7 * (n - k) * wb_den;
        let tb_d = 10 * wb_den;
        let f = BigUint::from_u128(wfa_p).mul(&BigUint::from_u128(wh_den))
            <= BigUint::from_u128(wh_num).mul(&BigUint::from_u128(wfa_pd))
            && BigUint::from_u128(wl_num).mul(&BigUint::from_u128(tb_d))
                <= BigUint::from_u128(tb_n).mul(&BigUint::from_u128(wl_den));
        (f, wfa_n, wfa_d, k * qb_num, q_den)
    };
    if !feas {
        return true;
    }
    if rho == j + 1 {
        return lhs0.mul(&BigUint::from_u128(qfb_num * j))
            <= rhs_sq.mul(&BigUint::from_u128(qfb_den));
    }
    let tail_n = BigUint::from_u128(10)
        .mul(&BigUint::from_u128(wfa_num))
        .add(&BigUint::from_u128(7 * (n - k)).mul(&BigUint::from_u128(wfa_den)));
    let tail_d = BigUint::from_u128(10).mul(&BigUint::from_u128(wfa_den));
    let (den_n, den_d) = if BigUint::from_u128(wh_num).mul(&tail_d)
        <= tail_n.mul(&BigUint::from_u128(wh_den))
    {
        (BigUint::from_u128(wh_num), BigUint::from_u128(wh_den))
    } else {
        (tail_n, tail_d)
    };
    let g_num = BigUint::from_u128(wfa_num).mul(&den_d);
    let g_den = BigUint::from_u128(wfa_den).mul(&den_n);
    let rho_gden = BigUint::from_u128(rho).mul(&g_den);
    if rho_gden <= g_num {
        return true;
    }
    let diff_n = rho_gden.sub(&g_num);
    lhs0.mul(&BigUint::from_u128(qfb_num)).mul(&diff_n)
        <= rhs_sq.mul(&BigUint::from_u128(qfb_den)).mul(&g_den)
}

fn check_cell_dyadic_wsqrt_t(
    n: u128,
    k: u128,
    rho: u128,
    j: u128,
    m_grid: u128,
    wl_num: u128,
    wl_den: u128,
    wh_num: u128,
    wh_den: u128,
    r_num: u128,
    d_num: u128,
    is_case_a: bool,
    fuel: usize,
    lo: u128,
    hi: u128,
) -> bool {
    if fuel == 0 {
        return false;
    }
    if hi <= lo {
        return true;
    }
    if check_cell_block_wsqrt_t(
        n, k, rho, j, m_grid, wl_num, wl_den, wh_num, wh_den, r_num, d_num, is_case_a, lo, hi,
    ) {
        return true;
    }
    if hi <= lo + 1 {
        return false;
    }
    let mid = (lo + hi) / 2;
    check_cell_dyadic_wsqrt_t(
        n, k, rho, j, m_grid, wl_num, wl_den, wh_num, wh_den, r_num, d_num, is_case_a, fuel - 1,
        lo, mid,
    ) && check_cell_dyadic_wsqrt_t(
        n, k, rho, j, m_grid, wl_num, wl_den, wh_num, wh_den, r_num, d_num, is_case_a, fuel - 1,
        mid, hi,
    )
}

fn check_within_nat_wsqrt_t(
    q_den: u128,
    n: u128,
    j: u128,
    k: u128,
    rho: u128,
    a: u128,
    m_grid: u128,
    wl_num: u128,
    wl_den: u128,
    wh_num: u128,
    wh_den: u128,
) -> bool {
    let r_num = q_den * j + a;
    let n1 = n + 1;
    if 2 * k > rho * n1 || r_num + 2 * q_den >= q_den * n1 {
        return false;
    }
    let d_num = q_den * n1 - r_num;
    let rhs1 = rho * n1 - 2 * k;
    let rhs_sq = BigUint::from_u128(rhs1 * rhs1).mul(&BigUint::from_u128(d_num * d_num));
    let lhs0 = BigUint::from_u128(4 * r_num * r_num);
    let rmin = rho.min(j);
    if lhs0.mul(&BigUint::from_u128(10 * k * rmin)) <= rhs_sq.mul(&BigUint::from_u128(7)) {
        return true;
    }
    if k == n {
        return false;
    }
    let ok_a = if k == 1 {
        check_cell_block_wsqrt_t(
            n, 1, rho, j, m_grid, wl_num, wl_den, wh_num, wh_den, r_num, d_num, true, 0, 1,
        )
    } else {
        check_cell_dyadic_wsqrt_t(
            n, k, rho, j, m_grid, wl_num, wl_den, wh_num, wh_den, r_num, d_num, true, 12, 0,
            m_grid,
        )
    };
    if !ok_a {
        return false;
    }
    check_cell_dyadic_wsqrt_t(
        n, k, rho, j, m_grid, wl_num, wl_den, wh_num, wh_den, r_num, d_num, false, 12, 0, m_grid,
    )
}

fn rpp_all_ok_wsqrt_t(
    q_den: usize,
    rho_min: usize,
    n: usize,
    j: usize,
    s: usize,
    a: usize,
    m_grid: usize,
    wl: Q128,
    wh: Q128,
) -> bool {
    let q = q_den as u128;
    let nn = n as u128;
    let jj = j as u128;
    let aa = a as u128;
    let mm = m_grid as u128;
    let wln = wl.num as u128;
    let wld = wl.den as u128;
    let whn = wh.num as u128;
    let whd = wh.den as u128;
    let r_num = q * jj + aa;
    let n1 = nn + 1;
    if r_num + 2 * q >= q * n1 {
        return false;
    }
    let d_num = q * n1 - r_num;
    if s >= 1 {
        let lhs = BigUint::from_u128(40).mul(&BigUint::from_u128(r_num * r_num));
        let rhs = BigUint::from_u128(7 * (nn - 1) * (nn - 1)).mul(&BigUint::from_u128(d_num * d_num));
        if lhs > rhs {
            return false;
        }
    }
    if !check_within_nat_wsqrt_t(
        q, nn, jj, (n - s) as u128, (j - s + 1) as u128, aa, mm, wln, wld, whn, whd,
    ) {
        return false;
    }
    if j + 1 >= s + rho_min {
        for rho in rho_min..=(j - s + 1) {
            let k_hi = (n + rho).saturating_sub(j + 2);
            for k in 1..=k_hi {
                if !check_within_nat_wsqrt_t(
                    q, nn, jj, k as u128, rho as u128, aa, mm, wln, wld, whn, whd,
                ) {
                    return false;
                }
            }
        }
    }
    true
}

/// Exact `t = √u` R++ slice computer guaranteed 100% bit-for-bit identical to `SqrtMetricW.rppPassTableFastWSqrtQ`.
fn compute_slice_wsqrt_t(
    n: usize,
    rho_min: usize,
    m_grid: usize,
    w_lo: Q128,
    w_hi: Q128,
    shift_den: usize,
) -> Vec<RppRow> {
    let est_rows = compute_slice_metric(Metric::Mix70_50, n, rho_min, m_grid, w_lo, w_hi, shift_den, true);
    let mut out = Vec::with_capacity(est_rows.len());
    for (nn, j, s, a_est) in est_rows {
        let a_max = shift_den * (n - j) - (shift_den + 1);
        let mut a = a_est.min(a_max);
        if rpp_all_ok_wsqrt_t(shift_den, rho_min, n, j, s, a, m_grid, w_lo, w_hi) {
            while a < a_max
                && rpp_all_ok_wsqrt_t(shift_den, rho_min, n, j, s, a + 1, m_grid, w_lo, w_hi)
            {
                a += 1;
            }
        } else {
            while a > 0 && !rpp_all_ok_wsqrt_t(shift_den, rho_min, n, j, s, a, m_grid, w_lo, w_hi) {
                a -= 1;
            }
        }
        assert!(rpp_all_ok_wsqrt_t(shift_den, rho_min, n, j, s, a, m_grid, w_lo, w_hi));
        out.push((nn, j, s, a));
    }
    out
}

fn low_w_grid_for_n(n: usize) -> Vec<Q128> {
    let w_min = Q128::new(7, 10);
    let cap = Q128::new(7 * n as i128, 10);
    let mut g: Vec<Q128> = Vec::new();
    g.push(w_min);
    // 1/20 steps across [0.70, 2.60] for crisp coverage of low-n peak region
    for num in 14..=52i128 {
        let q = Q128::new(num, 20);
        if q >= w_min && q <= cap {
            g.push(q);
        }
    }
    // 1/10 steps across [2.6, 3.5]
    for num in 26..=35i128 {
        let q = Q128::new(num, 10);
        if q >= w_min && q <= cap {
            g.push(q);
        }
    }
    for &(a, b) in &[(4, 1), (9, 2), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1)] {
        let q = Q128::new(a, b);
        if q >= w_min && q <= cap {
            g.push(q);
        }
    }
    g.push(cap);
    g.sort();
    g.dedup();
    g
}

fn solve_r0_from_r1(
    metric: Metric,
    n: usize,
    w_lo: Q128,
    w_hi: Q128,
    grids: &[GridDataTwoSided],
) -> SchurWTwoSidedEntry {
    // At r = 0, speedWeightSqrt(u 0) = speedWeightSqrt(1) = 10/7, so H_0 = (10/7) * H_1
    // derived directly from direct_W_sqrt_{pos,neg}_of_grid at r = 1.
    let e1 = solve_two_sided_best(metric, n, 1, w_lo, w_hi, grids);
    let h0 = e1.h_val.mul(&BigRat::from_i128(10, 7));
    SchurWTwoSidedEntry {
        n,
        r: 0,
        w_lo,
        w_hi,
        h_val: h0,
        ctag: e1.ctag,
        is_pos: e1.is_pos,
        kind: e1.kind,
    }
}

fn build_low_dp_cells(n: usize) -> (usize, usize, Vec<(usize, usize, usize)>) {
    let (mr_lo, mr_hi) = match n {
        11 => (2, 7),
        12 => (2, 8),
        13 => (3, 8),
        _ => panic!("build_low_dp_cells expects n in 11..=13, got {}", n),
    };
    let mut v = Vec::new();
    for r in mr_lo..=mr_hi {
        for a_supp in (r + 1)..=n {
            let mp = if r == mr_hi {
                g_full(r, a_supp) as usize
            } else {
                (max_surviving_prod_dp(n, r, a_supp) as u128).min(g_full(r, a_supp)) as usize
            };
            if mp > 0 {
                v.push((r, a_supp, mp));
            }
        }
    }
    (mr_lo, mr_hi, v)
}

fn build_low_cell_specs(
    n: usize,
    use_r0_only: bool,
    dp_cells: &[(usize, usize, usize)],
    h_map: &BTreeMap<usize, BigRat>,
    sc_caps: &BTreeMap<(usize, usize), usize>,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
) -> Vec<CellSpec> {
    if use_r0_only {
        return vec![CellSpec {
            r: 0,
            a_supp: n,
            d_cell: 1,
            h_r: h_map[&0].clone(),
            last_f_floor: BigRat::zero(),
        }];
    }
    // For n <= 13, rieszDelta < 5.13, so NO Tier-B q14 clearance-floor or dc.min(81) shortcuts apply!
    let mut out = Vec::new();
    for &(r, a_supp, dc_dp) in dp_cells {
        let mut dc = dc_dp;
        if let Some(&sc) = sc_caps.get(&(r, a_supp)) {
            dc = dc.min(sc);
        }
        if let Some(gm) = gmap {
            if let Some(&gcap) = gm.get(&(r, a_supp)) {
                if gcap == 0 {
                    continue;
                }
                dc = dc.min(gcap);
            }
        }
        if dc == 0 {
            continue;
        }
        out.push(CellSpec {
            r,
            a_supp,
            d_cell: dc,
            h_r: h_map[&r].clone(),
            last_f_floor: BigRat::zero(),
        });
    }
    out
}

fn solve_track_div_low_wsqrt(
    n: usize,
    use_r0_only: bool,
    mr_lo: usize,
    mr_hi: usize,
    max_j: usize,
    shift_den: usize,
    m_grid: usize,
    track_name: &str,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
    div_label: &str,
    d_val: u128,
    base_ints: &[(Q128, Q128)],
    grids: &[GridDataTwoSided],
    dp_cells: &[(usize, usize, usize)],
    sc_caps: &BTreeMap<(usize, usize), usize>,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    rpp_cache: &Mutex<HashMap<(Q128, Q128), Vec<usize>>>,
    schur_cache: &Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>>,
    workers: usize,
) -> LinTrackDivResult {
    let metric = Metric::Mix70_50;
    let use_hkz3 = true;
    let facs = factorize_d(d_val);
    assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
    let eh = EvalHelpersLin::new(n);
    let m_f = mn_rat.to_f64();
    let d_big = BigUint::from_u128(d_val);
    let q_max_q = metric.q_max_q128();
    let q_max_b = metric.q_max_big();

    let mut pdd_logs = vec![0.0f64; n + 1];
    for k in 2..=n {
        let bon = pdd_bonus_list(&facs, k as u32);
        pdd_logs[k] = (d_val as f64).ln() - bon.log_f64();
    }

    let get_rpp = |wl: Q128, wh: Q128| -> Vec<usize> {
        {
            let guard = rpp_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {
                return v.clone();
            }
        }
        let rows = compute_slice_wsqrt_t(n, 2, m_grid, wl, wh, shift_den);
        let avec = rpp_avec_from_rows(n, max_j, &rows);
        rpp_cache.lock().unwrap().insert((wl, wh), avec.clone());
        avec
    };

    let get_schur = |wl: Q128, wh: Q128| -> Vec<SchurWTwoSidedEntry> {
        if use_r0_only {
            return vec![solve_r0_from_r1(metric, n, wl, wh, grids)];
        }
        {
            let guard = schur_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {
                return v.clone();
            }
        }
        let ents: Vec<SchurWTwoSidedEntry> = (mr_lo..=mr_hi)
            .map(|r| solve_two_sided_best(metric, n, r, wl, wh, grids))
            .collect();
        schur_cache.lock().unwrap().insert((wl, wh), ents.clone());
        ents
    };

    let make_cf = |wl: Q128, wh: Q128| -> (Vec<SchurWTwoSidedEntry>, Vec<CellSpec>, Vec<CellFloatLin>) {
        let ents = get_schur(wl, wh);
        let h_map: BTreeMap<usize, BigRat> = ents.iter().map(|e| (e.r, e.h_val.clone())).collect();
        let specs = build_low_cell_specs(n, use_r0_only, dp_cells, &h_map, sc_caps, gmap);
        let cf: Vec<CellFloatLin> = specs
            .iter()
            .map(|s| CellFloatLin {
                r: s.r,
                a_supp: s.a_supp,
                d_cell: s.d_cell,
                h_f: s.h_r.to_f64(),
                floor_f: s.last_f_floor.to_f64(),
            })
            .collect();
        (ents, specs, cf)
    };

    // 1. Evaluate fine-grid R++ floor & minimum Stage-2 closed target
    let mut b_rppw_only_f = -1e9f64;
    let mut fine_data: Vec<(Q128, Q128, Vec<usize>, Vec<CellFloatLin>)> = Vec::with_capacity(base_ints.len());
    for &(wl, wh) in base_ints {
        let a_cap = get_rpp(wl, wh);
        let (_, _, cf) = make_cf(wl, wh);
        let (b, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, use_hkz3);
        if b > b_rppw_only_f {
            b_rppw_only_f = b;
        }
        fine_data.push((wl, wh, a_cap, cf));
    }

    let pmin_list = pmin_lists_for_n(n, true);

    let solve_iv = |cf: &[CellFloatLin],
                    a_cap: &[usize],
                    btgt: f64,
                    pdtgt: f64|
     -> (bool, f64, Vec<(f64, bool, Vec<Vec<usize>>)>) {
        let (ok1, bf1, b_pb, pb_ch, pd_ch) = solve_interval_pb_pd(
            metric, n, max_j, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f, dmax_tab, &eh,
            use_hkz3,
        );
        if ok1 {
            return (true, bf1, vec![(b_pb, true, pb_ch), (btgt, false, pd_ch)]);
        }
        let (ok2, bf2, ladder) = solve_interval_ladder(
            metric, n, max_j, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f, dmax_tab, &eh,
            use_hkz3,
        );
        let mapped = ladder.into_iter().map(|(bm, ch)| (bm, false, ch)).collect();
        (ok2, bf2, mapped)
    };

    let all_close_fine = |btgt: f64, pdtgt: f64| -> bool {
        fine_data
            .iter()
            .all(|(_, _, a_cap, cf)| solve_iv(cf, a_cap, btgt, pdtgt).0)
    };

    let b_plan_indep = if all_close_fine(b_rppw_only_f + 0.02, b_rppw_only_f + 0.02) {
        b_rppw_only_f
    } else {
        let mut lo = b_rppw_only_f;
        let mut hi = b_rppw_only_f + 80.0;
        for _ in 0..18 {
            let mid = 0.5 * (lo + hi);
            if all_close_fine(mid, mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        hi
    };

    let (b_plan, pd_min_needed) = if b_plan_indep > b_rppw_only_f + 0.02
        && all_close_fine(b_rppw_only_f + 0.02, b_plan_indep)
    {
        let mut lo = b_rppw_only_f + 0.02;
        let mut hi = b_plan_indep;
        for _ in 0..16 {
            let mid = 0.5 * (lo + hi);
            if all_close_fine(b_rppw_only_f + 0.02, mid) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
        (b_rppw_only_f, hi + 0.06)
    } else {
        (b_plan_indep, b_plan_indep)
    };

    // 2. Build prime-list variants covering `max(b_tgt_rat, pd_min_needed)`
    let cushion = 0.05f64;
    let b_tgt_rat = BigRat::from_i128(((b_plan + cushion) * 10000.0).ceil() as i128, 10000);
    let b_tgt_f = b_tgt_rat.to_f64();
    let b_prime_rat = BigRat::from_i128(
        ((b_tgt_f.max(pd_min_needed + 0.05)) * 10000.0).ceil() as i128,
        10000,
    );

    let mut prime_variants = Vec::new();
    for (pl_name, p_start) in &pmin_list {
        let (primes, log_n, margin, cert_sub) =
            knapsack_prime_list(n + 1, &b_prime_rat, d_val, *p_start, &[], &[]);
        assert!(verify_log_bound_cert_sub(&b_tgt_rat, &d_big, &primes, &cert_sub));
        prime_variants.push(LinPrimeVariant {
            name: pl_name.clone(),
            p_min: *p_start,
            primes,
            log_n,
            margin,
            cert_sub,
        });
    }
    let primary_primes = &prime_variants[0].primes;
    let pd_tgt_f = (prime_variants[0].log_n - 0.03).max(b_tgt_f - 0.01);

    // 3. Greedy interval coarsening preserving `b_tgt_f`
    let mut merged_ints: Vec<(Q128, Q128)> = Vec::new();
    let mut idx = 0usize;
    while idx < base_ints.len() {
        let wl = base_ints[idx].0;
        let mut best_end = idx;
        for end in (idx + 1)..base_ints.len() {
            let wh = base_ints[end].1;
            let a_cap = get_rpp(wl, wh);
            let (_, _, cf) = make_cf(wl, wh);
            let (b_rpp_m, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, use_hkz3);
            if b_rpp_m > b_tgt_f - 0.015 {
                break;
            }
            let (ok, bfin, _) = solve_iv(&cf, &a_cap, b_tgt_f - 0.008, pd_tgt_f);
            if ok && bfin <= b_tgt_f - 0.015 {
                best_end = end;
            } else {
                break;
            }
        }
        merged_ints.push((wl, base_ints[best_end].1));
        idx = best_end + 1;
    }

    // 4. Construct exact BigRat/BigUint Stage-2 certificates per merged interval (parallel)
    let mut intervals_opt: Vec<Option<LinIntervalRecord>> = vec![None; merged_ints.len()];
    let iv_mutex = Mutex::new(&mut intervals_opt);
    let next_iv = std::sync::atomic::AtomicUsize::new(0);
    let n_w = workers.max(1).min(merged_ints.len().max(1));

    thread::scope(|s| {
        for _ in 0..n_w {
            s.spawn(|| loop {
                let iv_idx = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if iv_idx >= merged_ints.len() {
                    break;
                }
                let (wl, wh) = merged_ints[iv_idx];
                let a_cap = get_rpp(wl, wh);
                let (schur_entries, specs, cf) = make_cf(wl, wh);
                let (ok, _, raw_rounds) = solve_iv(&cf, &a_cap, b_tgt_f - 0.005, pd_tgt_f);
                assert!(
                    ok && !raw_rounds.is_empty(),
                    "Merged interval [{}/{}, {}/{}] failed to close at B_tgt={:.4}",
                    wl.num, wl.den, wh.num, wh.den, b_tgt_f
                );

                let mut rounds_out: Vec<LinRoundRecord> = Vec::new();
                let mut prev_round_b = BigRat::from_int(1_000_000);
                for (r_idx, (b_mid_f, is_pb_only, chain)) in raw_rounds.iter().enumerate() {
                    let is_last = r_idx + 1 == raw_rounds.len();
                    let b_mid_rat = if is_last {
                        b_tgt_rat.clone()
                    } else {
                        BigRat::from_i128(((*b_mid_f + 0.03) * 10000.0).ceil() as i128, 10000)
                    };
                    let b_prior_in = if r_idx == 0 {
                        let c0: Vec<LinCellRecord> = specs
                            .iter()
                            .map(|sp| evaluate_cell_exact_lin(n, sp, &chain[0], shift_den, use_hkz3))
                            .collect();
                        c0.iter().map(|c| c.cell.b_prime.clone()).max().unwrap()
                    } else {
                        prev_round_b.clone()
                    };

                    let mut prev_cells: Vec<LinCellRecord> = specs
                        .iter()
                        .map(|sp| evaluate_cell_exact_lin(n, sp, &chain[0], shift_den, use_hkz3))
                        .collect();
                    let mut cur_b_prior = b_prior_in.clone();
                    let mut stages = Vec::new();

                    for st_idx in 0..(chain.len() - 1) {
                        let a_prev = &chain[st_idx];
                        let a_next = &chain[st_idx + 1];
                        let b_prev_max = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                        if b_prev_max < cur_b_prior {
                            cur_b_prior = b_prev_max;
                        }
                        let lam_list = compute_lam_map_from_lin_cells(&prev_cells);
                        assert!(check_lin_cell_lambda(&lam_list, &prev_cells));

                        let mut dmax_wits = Vec::new();
                        let mut skip_jk = Vec::new();
                        for j in 1..=max_j {
                            let a = a_next[j - 1];
                            if a <= a_prev[j - 1] {
                                continue;
                            }
                            for k in 2..=(n - j) {
                                if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {
                                    continue;
                                }
                                let e = n - k;
                                if e < dmax_tab.len() {
                                    if let Some(dw) = try_build_dmax_witness_qmax(
                                        &q_max_b, n, j, k, a, shift_den, dmax_tab[e], mn_rat,
                                        &lam_list, &b_mid_rat,
                                    ) {
                                        skip_jk.push((j, k));
                                        dmax_wits.push(dw);
                                    }
                                }
                            }
                        }
                        let pd_wits = if *is_pb_only {
                            Vec::new()
                        } else {
                            build_pd_witnesses_for_stage_qmax(
                                metric,
                                n,
                                max_j,
                                shift_den,
                                a_prev,
                                a_next,
                                &cur_b_prior,
                                &lam_list,
                                primary_primes,
                                &facs,
                                mn_rat,
                                &skip_jk,
                            )
                        };
                        stages.push(LinStageRecord {
                            stage: st_idx,
                            a_prev: a_prev[..max_j].to_vec(),
                            a_next: a_next[..max_j].to_vec(),
                            b_prior: cur_b_prior.clone(),
                            lam_list,
                            cells_prev: prev_cells,
                            dmax_witnesses: dmax_wits,
                            pd_witnesses: pd_wits,
                        });
                        prev_cells = specs
                            .iter()
                            .map(|sp| evaluate_cell_exact_lin(n, sp, a_next, shift_den, use_hkz3))
                            .collect();
                    }

                    let b_rd_fin = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                    assert!(
                        b_rd_fin <= b_mid_rat,
                        "Round {} on [{}/{}, {}/{}] failed: B_fin={:.4} > B_mid={:.4}",
                        r_idx, wl.num, wl.den, wh.num, wh.den, b_rd_fin.to_f64(), b_mid_rat.to_f64()
                    );
                    prev_round_b = b_mid_rat.clone();
                    rounds_out.push(LinRoundRecord {
                        round: r_idx,
                        b_mid: b_mid_rat,
                        b_prior_in,
                        stages,
                        cells_final: prev_cells,
                    });
                }

                let last_round = rounds_out.last().unwrap();
                let b_iv = last_round
                    .cells_final
                    .iter()
                    .map(|c| c.cell.b_prime.clone())
                    .max()
                    .unwrap();
                assert!(b_iv <= b_tgt_rat);
                let a_final = raw_rounds.last().unwrap().2.last().unwrap()[..max_j].to_vec();
                let cells_fin = last_round.cells_final.clone();
                let rec = LinIntervalRecord {
                    w_lo: wl,
                    w_hi: wh,
                    a_final,
                    b_scen: b_iv,
                    schur_entries,
                    rounds: rounds_out,
                    cells: cells_fin,
                };
                iv_mutex.lock().unwrap()[iv_idx] = Some(rec);
            });
        }
    });

    let intervals: Vec<LinIntervalRecord> = intervals_opt.into_iter().map(|x| x.unwrap()).collect();
    let b_scen_max = intervals
        .iter()
        .map(|iv| iv.b_scen.clone())
        .max()
        .unwrap_or_else(BigRat::zero);

    let td = LinTrackDivResult {
        n,
        track_name: track_name.to_string(),
        div_label: div_label.to_string(),
        divisor_d: d_val,
        facs,
        b_rppw_only_f,
        b_scen: b_scen_max,
        b_target: b_tgt_rat,
        intervals,
        prime_variants,
    };

    // Exact BigRat/BigUint self-verification (handling r = 0 Schur entries via r = 1 check)
    verify_low_track_div_exact(shift_den, mn_rat, grids, &td);
    td
}

fn verify_low_track_div_exact(
    shift_den: usize,
    mn_rat: &BigRat,
    grids: &[GridDataTwoSided],
    td: &LinTrackDivResult,
) {
    let metric = Metric::Mix70_50;
    let n = td.n;
    let q_max_q = metric.q_max_q128();
    let q_max_b = metric.q_max_big();
    let grid_map: HashMap<&str, &GridDataTwoSided> =
        grids.iter().map(|g| (g.ctag.as_str(), g)).collect();
    let d_big = BigUint::from_u128(td.divisor_d);
    assert!(check_dvd_facs(&d_big, &td.facs));
    let iv_pairs: Vec<(Q128, Q128)> = td.intervals.iter().map(|iv| (iv.w_lo, iv.w_hi)).collect();
    assert!(check_w_cover_metric(metric, n, &iv_pairs));
    assert!(td.b_scen <= td.b_target);

    for pv in &td.prime_variants {
        assert!(verify_log_bound_cert_sub(
            &td.b_target,
            &d_big,
            &pv.primes,
            &pv.cert_sub
        ));
    }
    let mut n_q = BigUint::one();
    for &p in &td.prime_variants[0].primes {
        n_q = n_q.mul_u64(p);
    }

    for iv in &td.intervals {
        for se in &iv.schur_entries {
            let gd = grid_map[se.ctag.as_str()];
            assert!(check_bot_grid_ok_wsqrt_t(gd));
            if se.r == 0 {
                let se1 = SchurWTwoSidedEntry {
                    n: se.n,
                    r: 1,
                    w_lo: se.w_lo,
                    w_hi: se.w_hi,
                    h_val: se.h_val.mul(&BigRat::from_i128(7, 10)),
                    ctag: se.ctag.clone(),
                    is_pos: se.is_pos,
                    kind: se.kind.clone(),
                };
                assert!(check_two_sided_entry_tail(gd, &se1));
            } else {
                assert!(check_two_sided_entry_tail(gd, se));
            }
        }
        assert!(!iv.rounds.is_empty());
        let mut expected_prior_in: Option<BigRat> = None;
        for rd in &iv.rounds {
            if let Some(ref exp_p) = expected_prior_in {
                assert!(exp_p <= &rd.b_prior_in);
            }
            for c in &rd.cells_final {
                assert!(check_lin_cell_final(n, c, &rd.b_mid));
            }
            let mut running_prior = rd.b_prior_in.clone();
            for st in &rd.stages {
                let b_prev_max = st.cells_prev.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                if b_prev_max < running_prior {
                    running_prior = b_prev_max;
                }
                assert!(running_prior <= st.b_prior);
                for c in &st.cells_prev {
                    assert!(check_lin_cell_final(n, c, &c.cell.b_prime));
                }
                assert!(check_lin_cell_lambda(&st.lam_list, &st.cells_prev));
                let mut covered: BTreeSet<(usize, usize)> = BTreeSet::new();
                for dw in &st.dmax_witnesses {
                    assert!(verify_dmax_witness_qmax(
                        &q_max_b, n, dw.j, dw.k, dw.dmax, mn_rat, &dw.f_q, &dw.eta_sq,
                        &st.lam_list, &rd.b_mid, &dw.u_cert
                    ));
                    covered.insert((dw.j, dw.k));
                }
                for pw in &st.pd_witnesses {
                    assert!(verify_pd_witness_qmax(
                        &q_max_b, n, pw.j, pw.k, pw.a, shift_den, &st.b_prior, mn_rat,
                        &st.lam_list, &n_q, &td.facs, &pw.g_p, &pw.u_cert, &pw.pd_cert
                    ));
                    covered.insert((pw.j, pw.k));
                }
                for j in 1..=st.a_next.len() {
                    let a = st.a_next[j - 1];
                    if a <= st.a_prev[j - 1] {
                        continue;
                    }
                    for k in 2..=(n - j) {
                        if !t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {
                            assert!(
                                covered.contains(&(j, k)),
                                "Uncovered (j={}, k={}) at round {} stage {} n={}",
                                j, k, rd.round, st.stage, n
                            );
                        }
                    }
                }
            }
            expected_prior_in = Some(rd.b_mid.clone());
        }
        assert_eq!(iv.rounds.last().unwrap().b_mid, td.b_target);
        for c in &iv.cells {
            assert!(check_lin_cell_final(n, c, &td.b_scen));
        }
    }
}

fn emit_rpp_wsqrt_slices_section(
    slices: &[(usize, Q128, Q128, Vec<RppRow>)],
    m_grid: usize,
    rho_min: usize,
    shift_den: usize,
) -> String {
    let mut out = Vec::new();
    out.push(format!(
        "/-! ## §2b  Kernel-Verified `RppAllOKWSqrtQ` Shift Slices (`{} slices`, `M = {}`, `Q = {}`, `ρ_min = {}`) -/",
        slices.len(),
        m_grid,
        shift_den,
        rho_min
    ));
    out.push(String::new());
    out.push("section RppSqrtSlices".to_string());
    out.push(String::new());
    for (sidx, (n, w_lo, w_hi, rows)) in slices.iter().enumerate() {
        let lp = w_lo.num;
        let lq = w_lo.den;
        let hp = w_hi.num;
        let hq = w_hi.den;
        let wl_q = fmt_q128(*w_lo);
        let wh_q = fmt_q128(*w_hi);
        let tbl_name = format!("rppWSqrt_{}_s{}", n, sidx);
        let thm_name = format!("{}_pass", tbl_name);

        let mut by_j: BTreeMap<usize, Vec<RppRow>> = BTreeMap::new();
        for &row in rows {
            by_j.entry(row.1).or_default().push(row);
        }
        let mut chunks: Vec<Vec<RppRow>> = Vec::new();
        for (_j, jrows) in by_j {
            for sub in jrows.chunks(12) {
                chunks.push(sub.to_vec());
            }
        }
        let mut chunk_names = Vec::new();
        let mut chunk_thms = Vec::new();
        for (cidx, chunk) in chunks.iter().enumerate() {
            let cname = format!("{}_c{}", tbl_name, cidx);
            let cthm = format!("{}_pass", cname);
            chunk_names.push(cname.clone());
            chunk_thms.push(cthm.clone());
            out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", cname));
            let mut lines_t = Vec::new();
            for row_chunk in chunk.chunks(6) {
                let s: Vec<String> = row_chunk
                    .iter()
                    .map(|&(a, b, c, d)| format!("({}, {}, {}, {})", a, b, c, d))
                    .collect();
                lines_t.push(s.join(", "));
            }
            out.push(format!("  [{}]", lines_t.join(",\n   ")));
            out.push(String::new());
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!("theorem {} :", cthm));
            out.push(format!(
                "    ∀ e ∈ {}, RppAllOKWSqrtQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
                cname, shift_den, rho_min, m_grid, wl_q, wh_q
            ));
            out.push(format!(
                "  have h := rppPassTableFastWSqrtQ_sound {} {} {} {} {} {} {} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
                shift_den, rho_min, m_grid, lp, lq, hp, hq, cname
            ));
            out.push(format!(
                "  rwa [show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num, show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num] at h",
                lp, lq, wl_q, hp, hq, wh_q
            ));
            out.push(String::new());
        }
        out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", tbl_name));
        out.push(format!("  [{}].flatten", chunk_names.join(", ")));
        out.push(String::new());
        out.push(format!("theorem {} :", thm_name));
        out.push(format!(
            "    ∀ e ∈ {}, RppAllOKWSqrtQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
            tbl_name, shift_den, rho_min, m_grid, wl_q, wh_q
        ));
        out.push("  intro e he".to_string());
        out.push(format!(
            "  simp only [{}, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he",
            tbl_name
        ));
        out.push("  rcases he with ⟨l, hl, hel⟩".to_string());
        let rfls = vec!["rfl"; chunk_thms.len()].join(" | ");
        out.push(format!("  rcases hl with {}", rfls));
        for cthm in &chunk_thms {
            out.push(format!("  · exact {} e hel", cthm));
        }
        out.push(String::new());
    }
    out.push("end RppSqrtSlices".to_string());
    out.push(String::new());
    out.join("\n")
}

pub fn emit_staged_cells_wsqrt_low_lean(
    n: usize,
    shift_den: usize,
    m_grid: usize,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    grids: &[GridDataTwoSided],
    rpp_slices: &[(usize, Q128, Q128, Vec<RppRow>)],
    cap_entries: &[(usize, usize, usize)],
    tracks: &[LinTrackDivResult],
) -> String {
    let k = n + 1;
    let mod_name = format!("LonelyRunner.StagedCellsWSqrt{}", k);
    let cap_table_expr = format!("GenumCapsLow.genumCaps{}_clean", n);

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.SqrtMetricW".to_string());
    out.push("public import LonelyRunner.Sieve.GenumCapsLow".to_string());
    if n == 13 {
        out.push("public import LonelyRunner.Sieve.RelationCapsLow".to_string());
    }
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push(format!(
        "# Pure-Kernel Stacked `Mix(.70, .50)` (`q(u) = 1 + (3/7)√u`) + `HKZ-3 (γ₃³ = 2)` Certificates (`k = {}`, `n = {}`)",
        k, n
    ));
    out.push(String::new());
    out.push(format!(
        "Generated deterministically by `scripts/emit_wsqrt_low.py --n {}`.",
        n
    ));
    out.push("Stacks sharp sqrt-metric Breakthrough #2 (`q_sqrt(u) = 1 + (3/7)√u`, `Q_max = 10/7`, `w_max = 7/10`,".to_string());
    out.push("exact `t = √u` two-sided `λ < 0` `H_W` dual, `W_lo`/`u₀ = 1` `R++` split), Breakthrough #3".to_string());
    out.push("(`Hkz3Pooling` `γ₃³ = 2` DP `checkPoolHKZ3Nat`), and `Q_max = 10/7` `PddWaste` / `Dmax` Stage-2 closure.".to_string());
    out.push(format!(
        "Track `G` uses the 100% sound `mOut > 0` cap table `{}` (with exact `rfl` audits),",
        cap_table_expr
    ));
    out.push("and Track `P` uses zero `GenumCaps` dependency.".to_string());
    out.push("All proofs are purely kernel-checked (`decide +kernel`), with zero `sorry`, zero `native_decide`,".to_string());
    out.push("and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {}", mod_name));
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner.Staged".to_string());
    out.push("open LonelyRunner.PddWaste".to_string());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    out.push("open LonelyRunner.Hkz3Pooling".to_string());
    out.push("open LonelyRunner.GenumCapsExtra".to_string());
    out.push("open LonelyRunner.SqrtMetricW".to_string());
    out.push("open LonelyRunner.GenumCapsLow".to_string());
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());

    // Collect only the grids actually referenced by our emitted tracks
    let mut used_ctags: BTreeSet<String> = BTreeSet::new();
    for td in tracks {
        for iv in &td.intervals {
            for se in &iv.schur_entries {
                used_ctags.insert(se.ctag.clone());
            }
        }
    }

    // §1 Sharp M_n constant & exact algebraic proof (u^2 / (1 + (3/7)√u)^n ≤ (7/10)^n for n ≤ 13)
    out.push(format!(
        "/-! ## §1  Exact Rational `M_{}` Bound for `q_sqrt(u) = 1 + (3/7)√u` (`sup = (7/10)^{}`) -/",
        n, n
    ));
    out.push(String::new());
    out.push(format!("def sharpMSqrt_{} : ℚ := {}", n, fmt_rat_big(mn_rat)));
    out.push(String::new());
    out.push(format!(
        "theorem sharpMSqrt_{}_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeightSqrt x) ^ {} ≤ (sharpMSqrt_{} : ℝ) := by",
        n, n, n
    ));
    out.push("  intro x hx0 hx1".to_string());
    out.push("  set t : ℝ := Real.sqrt x".to_string());
    out.push("  have ht0 : 0 < t := Real.sqrt_pos.mpr hx0".to_string());
    out.push("  have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr hx1".to_string());
    out.push("  have htsq : t ^ 2 = x := Real.sq_sqrt hx0.le".to_string());
    out.push("  have hq_pos : 0 < speedWeightSqrt x := by".to_string());
    out.push("    unfold speedWeightSqrt; positivity".to_string());
    out.push("  have ham : t ^ ((4 : ℝ) / ({n} : ℝ)) * (1 : ℝ) ^ ((({n} : ℝ) - 4) / ({n} : ℝ)) ≤ ((4 : ℝ) / ({n} : ℝ)) * t + ((({n} : ℝ) - 4) / ({n} : ℝ)) * 1 := by".replace("{n}", &n.to_string()));
    out.push(format!(
        "    exact Real.geom_mean_le_arith_mean2_weighted (by norm_num) (by norm_num) ht0.le (by norm_num) (by norm_num : (4 : ℝ) / ({} : ℝ) + (({} : ℝ) - 4) / ({} : ℝ) = 1)",
        n, n, n
    ));
    out.push("  rw [Real.one_rpow, mul_one, mul_one] at ham".to_string());
    out.push(format!(
        "  have hlin : ((4 : ℝ) / ({} : ℝ)) * t + (({} : ℝ) - 4) / ({} : ℝ) ≤ (7 / 10 : ℝ) * speedWeightSqrt x := by",
        n, n, n
    ));
    out.push("    unfold speedWeightSqrt; have hst : Real.sqrt x = t := rfl; rw [hst]; linarith".to_string());
    out.push(format!(
        "  have hstep : t ^ ((4 : ℝ) / ({} : ℝ)) ≤ (7 / 10 : ℝ) * speedWeightSqrt x := ham.trans hlin",
        n
    ));
    out.push(format!(
        "  have hpow : (t ^ ((4 : ℝ) / ({} : ℝ))) ^ {} ≤ ((7 / 10 : ℝ) * speedWeightSqrt x) ^ {} := by",
        n, n, n
    ));
    out.push("    exact pow_le_pow_left₀ (Real.rpow_nonneg ht0.le _) hstep _".to_string());
    out.push(format!(
        "  have hlhs : (t ^ ((4 : ℝ) / ({} : ℝ))) ^ {} = x ^ 2 := by",
        n, n
    ));
    out.push(format!(
        "    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, show ((4 : ℝ) / ({} : ℝ)) * (({} : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]",
        n, n
    ));
    out.push("    calc t ^ 4 = (t ^ 2) ^ 2 := by ring".to_string());
    out.push("      _ = x ^ 2 := by rw [htsq]".to_string());
    out.push("  rw [hlhs, mul_pow] at hpow".to_string());
    out.push(format!(
        "  have h1 : x ^ 2 / (speedWeightSqrt x) ^ {} ≤ (7 / 10 : ℝ) ^ {} := (div_le_iff₀ (pow_pos hq_pos {})).mpr hpow",
        n, n, n
    ));
    out.push(format!(
        "  have h2 : (7 / 10 : ℝ) ^ {} ≤ (sharpMSqrt_{} : ℝ) := by unfold sharpMSqrt_{}; norm_num",
        n, n, n
    ));
    out.push("  exact h1.trans h2".to_string());
    out.push(String::new());

    let dmax_s: Vec<String> = dmax_tab.iter().map(|d| d.to_string()).collect();
    out.push(format!("def dmaxTabSqrt_{} : List ℕ := [{}]", n, dmax_s.join(", ")));
    out.push(String::new());

    // §2 Two-sided t = √u exponential grids (only those actually used!)
    out.push("/-! ## §2  Two-Sided (`λ ≥ 0` and `λ < 0`) `t = √u` Exponential Grids -/".to_string());
    out.push(String::new());
    out.push("section Grids".to_string());
    out.push(String::new());
    let grid_map: HashMap<&str, &GridDataTwoSided> =
        grids.iter().map(|g| (g.ctag.as_str(), g)).collect();
    for gd in grids {
        if !used_ctags.contains(&gd.ctag) {
            continue;
        }
        let gname = format!("sqrtGrid_{}_{}", n, gd.ctag);
        let ok_name = format!("sqrtGridOk_{}_{}", n, gd.ctag);
        out.push(format!("def {} : List SqrtGridPt := [", gname));
        let pts: Vec<String> = gd
            .grid
            .iter()
            .map(|p| {
                format!(
                    "  ⟨{}, {}, {}, {}, {}, {}⟩",
                    p.a_num, p.a_den, p.w_num, p.w_den, p.r_num, p.r_den
                )
            })
            .collect();
        out.push(pts.join(",\n"));
        out.push("]".to_string());
        out.push(String::new());
        let fn_name = if gd.is_pos {
            "checkBotGridOkSqrtPos"
        } else {
            "checkBotGridOkSqrtNeg"
        };
        out.push("set_option maxHeartbeats 800000 in".to_string());
        out.push(format!(
            "theorem {} : {} {} {} {} {} {} {} {} {} = true := by",
            ok_name, fn_name, n, gd.b_num, gd.b_den, gd.cb_num, gd.cb_den, gd.ci_num, gd.ci_den, gname
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
    }
    out.push("end Grids".to_string());
    out.push(String::new());

    // §2b R++ slices
    out.push(emit_rpp_wsqrt_slices_section(rpp_slices, m_grid, 2, shift_den));

    // §2c Exact Cap-Table Audits (`GenumCapsLow.genumCaps{n}_clean`)
    out.push(format!(
        "/-! ## §2c  Exact Cap-Table Audits (`{}`) -/",
        cap_table_expr
    ));
    out.push(String::new());
    out.push("section CapAudits".to_string());
    out.push(String::new());
    for &(r, a, mg) in cap_entries {
        out.push(format!(
            "theorem capAudit_{}_r{}_a{} : GenumCaps.cellMaxg? {} {} {} = some {} := rfl",
            n, r, a, cap_table_expr, r, a, mg
        ));
    }
    if n == 13 && tracks.iter().any(|t| t.track_name == "G_deg2") {
        out.push(String::new());
        out.push("/-- Tightened degree-2 `mOut > 0` cap table for `n = 13` (`(3,5): 39 → 24`, `(4,5): 55 → 0`). -/".to_string());
        out.push("def genumCaps13_deg2 : List GenumCaps.CellCapEntry :=".to_string());
        out.push("  GenumCapsLow.genumCaps13_clean.map fun e =>".to_string());
        out.push("    if e.r == 3 && e.a == 5 then { e with maxg := 24 }".to_string());
        out.push("    else if e.r == 4 && e.a == 5 then { e with maxg := 0 }".to_string());
        out.push("    else e".to_string());
        out.push(String::new());
        out.push("theorem capAudit_13_deg2_r3_a5 : GenumCaps.cellMaxg? genumCaps13_deg2 3 5 = some 24 := rfl".to_string());
        out.push("theorem capAudit_13_deg2_r4_a5 : GenumCaps.cellMaxg? genumCaps13_deg2 4 5 = some 0 := rfl".to_string());
    }
    out.push(String::new());
    out.push("end CapAudits".to_string());
    out.push(String::new());

    // §3..§4 Track sections
    for td in tracks {
        let is_g = td.track_name == "G" || td.track_name == "G_deg2";
        let track_cap_expr = if td.track_name == "G_deg2" {
            "genumCaps13_deg2".to_string()
        } else {
            cap_table_expr.clone()
        };
        let slug = format!("{}_{}_{}", n, td.track_name, td.div_label);
        out.push(format!(
            "/-! ## Track `{}` / Divisor `{}` (`B_scen = {:.4}`, `B_target = {:.4}`, `{} intervals`) -/",
            td.track_name,
            td.div_label,
            td.b_scen.to_f64(),
            td.b_target.to_f64(),
            td.intervals.len()
        ));
        out.push(String::new());
        out.push(format!("section Track_{}", slug));
        out.push(String::new());

        out.push(format!("def B_scen_{} : ℚ := {}", slug, fmt_rat_big(&td.b_scen)));
        out.push(format!("def B_target_{} : ℚ := {}", slug, fmt_rat_big(&td.b_target)));
        out.push(format!(
            "theorem B_scen_le_target_{} : B_scen_{} ≤ B_target_{} := by decide +kernel",
            slug, slug, slug
        ));
        out.push(String::new());

        let facs_s: Vec<String> = td
            .facs
            .iter()
            .map(|(p, e)| format!("({}, {})", p, e))
            .collect();
        out.push(format!("def facs_{} : List (ℕ × ℕ) := [{}]", slug, facs_s.join(", ")));
        out.push(format!(
            "theorem facs_{}_ok : PddWaste.checkDvdFacs {} facs_{} = true := by decide +kernel",
            slug, td.divisor_d, slug
        ));
        out.push(String::new());

        for pv in &td.prime_variants {
            let pslug = format!("{}_{}", slug, pv.name);
            let p_str: Vec<String> = pv.primes.iter().map(|p| p.to_string()).collect();
            let (mc, kc, cc, dc, ref nc) = pv.cert_sub;
            out.push(format!("def primes_{} : List ℕ := [{}]", pslug, p_str.join(", ")));
            out.push(format!("def modulus_{} : ℕ := {}", pslug, nc));
            out.push(format!(
                "theorem primes_{}_primeCert_ok : checkPrimeCert {} B_target_{} primes_{} {} {} {} {} modulus_{} = true := by",
                pslug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug
            ));
            out.push("  decide +kernel".to_string());
            out.push(String::new());
        }
        let primary_pslug = format!("{}_{}", slug, td.prime_variants[0].name);
        let primary_nq: BigUint = td.prime_variants[0]
            .primes
            .iter()
            .fold(BigUint::one(), |acc, &p| acc.mul_u64(p));
        out.push(format!("def NQ_{} : ℕ := {}", slug, primary_nq));
        out.push(format!(
            "theorem NQ_{}_eq : (∏ q ∈ primes_{}.toFinset, q) = NQ_{} := by decide +kernel",
            slug, primary_pslug, slug
        ));
        out.push(String::new());

        let bn_idx = td
            .intervals
            .iter()
            .enumerate()
            .max_by(|(_, a), (_, b)| a.b_scen.cmp(&b.b_scen))
            .map(|(idx, _)| idx)
            .unwrap_or(0);
        let mut iv_defs: Vec<(Q128, Q128, String, String)> = Vec::new();
        for (iidx, iv) in td.intervals.iter().enumerate() {
            let islug = format!("{}_i{}", slug, iidx);
            let wl_s = fmt_q128(iv.w_lo);
            let wh_s = fmt_q128(iv.w_hi);

            for se in &iv.schur_entries {
                let gd = grid_map[se.ctag.as_str()];
                let ok_name = format!("sqrtGridOk_{}_{}", n, se.ctag);
                let h_s = fmt_rat_big(&se.h_val);
                let sthm = format!("schurSqrt_{}_r{}", islug, se.r);
                if se.r == 0 {
                    let h1_rat = se.h_val.mul(&BigRat::from_i128(7, 10));
                    let h1_s = fmt_rat_big(&h1_rat);
                    match se.kind {
                        CertKindTwoSided::DirectW { fac_num, fac_den } => {
                            out.push(format!("theorem {} :", sthm));
                            out.push(format!(
                                "    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →",
                                n
                            ));
                            out.push(format!(
                                "      (({} : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (({} : ℚ) : ℝ) →",
                                wl_s, wh_s
                            ));
                            out.push(format!(
                                "      (({} : ℚ) : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / (({} : ℕ) : ℝ)) ≤",
                                h_s, n, n
                            ));
                            out.push(format!(
                                "        totalWSqrt u * ∏ i : Fin {}, speedWeightSqrt (u i) := by",
                                n
                            ));
                            if gd.is_pos {
                                out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                                out.push(format!(
                                    "  have h1 := direct_W_sqrt_pos_of_grid (n := {}) (r := 1) (by omega) (by omega) (by omega) (W_lo := {}) (H_val := {}) (R_lo_num := {}) (R_lo_den := {}) {} (by decide +kernel) u hu0 hu hWlo",
                                    n, wl_s, h1_s, fac_num, fac_den, ok_name
                                ));
                            } else {
                                out.push("  intro u hu0 hu hWlo hWhi".to_string());
                                out.push(format!(
                                    "  have h1 := direct_W_sqrt_neg_of_grid (n := {}) (r := 1) (by omega) (by omega) (by omega) (W_lo := {}) (W_hi := {}) (H_val := {}) (e_min_num := {}) (e_min_den := {}) {} (by decide +kernel) u hu0 hu hWlo hWhi",
                                    n, wl_s, wh_s, h1_s, fac_num, fac_den, ok_name
                                ));
                            }
                            out.push(format!(
                                "  have hprod : ∏ i : Fin {}, speedWeightSqrt (u i) = (10 / 7 : ℝ) * ∏ j : Fin {}, speedWeightSqrt (u ⟨1 + j.1, by omega⟩) := by",
                                n, n - 1
                            ));
                            out.push("    rw [Fin.prod_univ_succ]".to_string());
                            out.push("    have hq0 : speedWeightSqrt (u 0) = (10 / 7 : ℝ) := by rw [hu0]; unfold speedWeightSqrt; norm_num".to_string());
                            out.push("    rw [hq0]; congr 1; apply Finset.prod_congr rfl; intro j _; congr 2; ext; simp [Nat.add_comm]".to_string());
                            out.push("  rw [hprod]".to_string());
                            out.push("  have hmul := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 10 / 7)".to_string());
                            out.push(format!(
                                "  have hc : (({} : ℚ) : ℝ) = (10 / 7 : ℝ) * (({} : ℚ) : ℝ) := by norm_num",
                                h_s, h1_s
                            ));
                            out.push("  rw [hc]; linarith".to_string());
                            out.push(String::new());
                        }
                        _ => panic!("r = 0 only supports DirectW"),
                    }
                } else {
                    match se.kind {
                        CertKindTwoSided::DirectW { fac_num, fac_den } => {
                            out.push(format!("theorem {} :", sthm));
                            out.push(format!(
                                "    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →",
                                n
                            ));
                            out.push(format!(
                                "      (({} : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (({} : ℚ) : ℝ) →",
                                wl_s, wh_s
                            ));
                            out.push(format!(
                                "      (({} : ℚ) : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / (({} : ℕ) : ℝ)) ≤",
                                h_s, n, n
                            ));
                            out.push(format!(
                                "        totalWSqrt u * ∏ j : Fin {}, speedWeightSqrt (u ⟨{} + j.1, by omega⟩) := by",
                                n - se.r,
                                se.r
                            ));
                            if gd.is_pos {
                                out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                                out.push(format!(
                                    "  exact direct_W_sqrt_pos_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (H_val := {}) (R_lo_num := {}) (R_lo_den := {}) {} (by decide +kernel) u hu0 hu hWlo",
                                    n, se.r, wl_s, h_s, fac_num, fac_den, ok_name
                                ));
                            } else {
                                out.push("  intro u hu0 hu hWlo hWhi".to_string());
                                out.push(format!(
                                    "  exact direct_W_sqrt_neg_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (W_hi := {}) (H_val := {}) (e_min_num := {}) (e_min_den := {}) {} (by decide +kernel) u hu0 hu hWlo hWhi",
                                    n, se.r, wl_s, wh_s, h_s, fac_num, fac_den, ok_name
                                ));
                            }
                            out.push(String::new());
                        }
                        CertKindTwoSided::SchurWJensen {
                            u0_num,
                            u0_den,
                            s2_num,
                            s2_den,
                            r_end_num,
                            r_end_den,
                        } => {
                            out.push(format!("theorem {} :", sthm));
                            out.push(format!(
                                "    ∀ (u : Fin {} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →",
                                n
                            ));
                            out.push(format!(
                                "      (({} : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (({} : ℚ) : ℝ) →",
                                wl_s, wh_s
                            ));
                            out.push(format!(
                                "      (({} : ℚ) : ℝ) * (∏ i : Fin {}, u i) ^ ((2 : ℝ) / (({} : ℕ) : ℝ)) ≤",
                                h_s, n, n
                            ));
                            out.push(format!(
                                "        (∑ i : Fin {}, u i ^ 2) * ∏ j : Fin {}, speedWeightSqrt (u ⟨{} + 1 + j.1, by omega⟩) := by",
                                n,
                                n - 1 - se.r,
                                se.r
                            ));
                            if gd.is_pos {
                                out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                                out.push(format!(
                                    "  exact schur_W_jensen_sqrt_pos_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (H_val := {}) (t0Num := {}) (t0Den := {}) (s2_lo_num := {}) (s2_lo_den := {}) (R_lo_num := {}) (R_lo_den := {}) {} (by decide +kernel) u hu0 hu hWlo",
                                    n, se.r, wl_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                                ));
                            } else {
                                out.push("  intro u hu0 hu hWlo hWhi".to_string());
                                out.push(format!(
                                    "  exact schur_W_jensen_sqrt_neg_of_grid (n := {}) (r := {}) (by omega) (by omega) (by omega) (W_lo := {}) (W_hi := {}) (H_val := {}) (t0Num := {}) (t0Den := {}) (s2_lo_num := {}) (s2_lo_den := {}) (R_hi_num := {}) (R_hi_den := {}) {} (by decide +kernel) u hu0 hu hWlo hWhi",
                                    n, se.r, wl_s, wh_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                                ));
                            }
                            out.push(String::new());
                        }
                    }
                }
            }

            let cname = format!("cells_{}", islug);
            let cok = format!("{}_ok", cname);
            iv_defs.push((iv.w_lo, iv.w_hi, cname.clone(), cok.clone()));
            out.push(format!("def {} : List CellRowHkz3 := [", cname));
            let crows: Vec<String> = iv.cells.iter().map(fmt_cell_row_lean).collect();
            out.push(crows.join(",\n"));
            out.push("]".to_string());
            out.push(String::new());
            emit_pred_list_split(
                &mut out,
                &cok,
                &cname,
                &format!("checkCellRowHkz3 {} B_scen_{}", n, slug),
                iv.cells.len(),
                12,
            );

            if iidx == bn_idx {
                if let Some(rd) = iv.rounds.last() {
                    if let Some(st) = rd.stages.last() {
                        let sslug = format!("{}_s{}", islug, st.stage);
                        let pc_name = format!("prevCells_{}", sslug);
                        let bp_name = format!("bPrior_{}", sslug);
                        let lam_name = format!("lamList_{}", sslug);
                        out.push(format!("def {} : ℚ := {}", bp_name, fmt_rat_big(&st.b_prior)));
                        out.push(format!("def {} : List CellRowHkz3 := [", pc_name));
                        let pcrows: Vec<String> = st.cells_prev.iter().map(fmt_cell_row_lean).collect();
                        out.push(pcrows.join(",\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{}_ok", pc_name),
                            &pc_name,
                            &format!("checkCellRowHkz3 {} {}", n, bp_name),
                            st.cells_prev.len(),
                            12,
                        );
                        let lams_s: Vec<String> = st
                            .lam_list
                            .iter()
                            .map(|(r, q)| format!("({}, {})", r, fmt_rat_big(q)))
                            .collect();
                        out.push(format!("def {} : List (ℕ × ℚ) := [{}]", lam_name, lams_s.join(", ")));
                        emit_pred_list_split(
                            &mut out,
                            &format!("{}_ok", lam_name),
                            &pc_name,
                            &format!("checkCellRowLamHkz3 {}", lam_name),
                            st.cells_prev.len(),
                            14,
                        );
                        if !st.dmax_witnesses.is_empty() {
                            let dw_name = format!("dmaxW_{}", sslug);
                            out.push(format!("def {} : List GcdShiftGen.DmaxWitness := [", dw_name));
                            let dwrows: Vec<String> = st.dmax_witnesses.iter().map(fmt_dmax_wit_lean).collect();
                            out.push(dwrows.join(",\n"));
                            out.push("]".to_string());
                            out.push(String::new());
                            emit_pred_list_split(
                                &mut out,
                                &format!("{}_ok", dw_name),
                                &dw_name,
                                &format!(
                                    "checkDmaxWitnessCellRowLinQ {} {} dmaxTabSqrt_{} sharpMSqrt_{} B_target_{} {}",
                                    shift_den, n, n, n, slug, lam_name
                                ),
                                st.dmax_witnesses.len(),
                                12,
                            );
                        }
                        if !st.pd_witnesses.is_empty() {
                            let pw_name = format!("pdW_{}", sslug);
                            out.push(format!("def {} : List PddWitnessLin := [", pw_name));
                            let pwrows: Vec<String> = st.pd_witnesses.iter().map(fmt_pd_wit_lean).collect();
                            out.push(pwrows.join(",\n"));
                            out.push("]".to_string());
                            out.push(String::new());
                            emit_pred_list_split(
                                &mut out,
                                &format!("{}_ok", pw_name),
                                &pw_name,
                                &format!(
                                    "checkPddWitnessRowLinQ {} {} {} sharpMSqrt_{} {} NQ_{} facs_{}",
                                    shift_den, n, bp_name, n, lam_name, slug, slug
                                ),
                                st.pd_witnesses.len(),
                                8,
                            );
                        }
                    }
                }
            }
        }

        let tab_name = format!("tables_{}", slug);
        out.push(format!("def {} : List WIntervalCellsLinHkz3 := [", tab_name));
        for (idx, (wl, wh, cname, _)) in iv_defs.iter().enumerate() {
            let comma = if idx + 1 < iv_defs.len() { "," } else { "" };
            out.push(format!("  ⟨{}, {}, {}⟩{}", fmt_q128(*wl), fmt_q128(*wh), cname, comma));
        }
        out.push("]".to_string());
        out.push(String::new());
        out.push(format!("theorem {}_cover :", tab_name));
        out.push(format!(
            "    checkWCoverLin {} ({}.map fun t => (t.lo, t.hi)) = true := by",
            n, tab_name
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
        out.push(format!("theorem {}_all_ok :", tab_name));
        out.push(format!(
            "    ∀ t ∈ {}, t.rows.all (checkCellRowHkz3 {} B_scen_{}) = true := by",
            tab_name, n, slug
        ));
        out.push("  intro t ht".to_string());
        out.push(format!(
            "  simp only [{}, List.mem_cons, List.not_mem_nil, or_false] at ht",
            tab_name
        ));
        let rfls = vec!["rfl"; iv_defs.len()].join(" | ");
        out.push(format!("  rcases ht with {}", rfls));
        for (_, _, _, cok) in &iv_defs {
            out.push(format!("  · exact {}", cok));
        }
        out.push(String::new());

        for pv in &td.prime_variants {
            let pslug = format!("{}_{}", slug, pv.name);
            let (mc, kc, cc, dc, _) = pv.cert_sub;
            out.push(format!(
                "/-- End-to-end `LonelyRunnerPosInt {}` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` Stage-2-CLOSED endpoint for `{}/{}/{}`",
                n, td.track_name, td.div_label, pv.name
            ));
            if is_g {
                out.push(format!(
                    "(`D = {}`, `B_scen = {:.4}`, `B_target = {:.4}`, `{}` primes in `[{}..{}]`), cleanly parameterized on `GenumCaps.HasRelationCellCaps {} {}`. -/",
                    td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(),
                    pv.primes[0], pv.primes.last().unwrap(), n, track_cap_expr
                ));
            } else {
                out.push(format!(
                    "(`D = {}`, `B_scen = {:.4}`, `B_target = {:.4}`, `{}` primes in `[{}..{}]`). -/",
                    td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(),
                    pv.primes[0], pv.primes.last().unwrap()
                ));
            }
            out.push(format!("theorem lonelyRunnerPosInt_WSqrtHkz_{}", pslug));
            if is_g {
                out.push(format!(
                    "    (hgen : GenumCaps.HasRelationCellCaps {} {})",
                    n, track_cap_expr
                ));
            }
            out.push(format!(
                "    (hD : ∀ v : Fin {} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {} ∣ speedProd v)",
                n, td.divisor_d
            ));
            out.push(format!(
                "    (hq : ∀ v : Fin {} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_{}.toFinset, q ∣ speedProd v)",
                n, pslug
            ));
            out.push("    (S₂ : WIntervalCellsLinHkz3 → ℕ)".to_string());
            out.push("    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : { c : CellRowHkz3 // c ∈ t.rows }, Fin c.1.m → ℚ)".to_string());
            out.push("    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)".to_string());
            out.push(format!(
                "    (hcell₂ : ∀ t ∈ {}, ∀ v : Fin {} → ℕ, ∀ k₀ : Fin {}, (∀ i, v i ≤ v k₀) →",
                tab_name, n, n
            ));
            out.push("      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →".to_string());
            out.push("      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →".to_string());
            out.push("      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →".to_string());
            out.push(format!("      (∀ q ∈ primes_{}.toFinset, q ∣ speedProd v) →", pslug));
            out.push("      ∃ (c : { c : CellRowHkz3 // c ∈ t.rows }) (tSum : Fin c.1.m → ℝ),".to_string());
            out.push("        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧".to_string());
            out.push("        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧".to_string());
            out.push(format!(
                "        (∀ s < S₂ t, (B_target_{} : ℝ) ≤ Real.log (speedProd v : ℝ) →",
                slug
            ));
            out.push("          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →".to_string());
            out.push("          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :".to_string());
            out.push(format!(
                "    LonelyRunnerPosInt {} ((1 : ℝ) / ({} + 1)) := by",
                n, n
            ));
            if is_g {
                out.push("  let _ := hgen".to_string());
            }
            out.push(format!(
                "  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) {} B_target_{} B_scen_{} {} B_target_{} primes_{} {} {} {} {} modulus_{} primes_{}_primeCert_ok le_rfl B_scen_le_target_{} {}_cover {}_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂",
                tab_name, slug, slug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug, pslug, slug, tab_name, tab_name
            ));
            out.push(String::new());
        }

        out.push(format!("end Track_{}", slug));
        out.push(String::new());
    }

    out.push(format!("end {}", mod_name));
    out.push(String::new());
    out.join("\n")
}

pub fn run_cli_build_wsqrt_low(args: &[String]) {
    let mut ns: Vec<usize> = vec![11, 12, 13];
    let mut workers = 6usize;
    let mut probe_variants = false;
    let mut emit_lean_dir: Option<String> = None;
    let mut caps_json_path: Option<String> = None;
    let mut relcaps_path = "LonelyRunner/Sieve/RelationCapsLow.lean".to_string();
    let mut out_summary_path: Option<String> = None;
    let mut track_p_r0_low = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--n" => {
                ns.clear();
                i += 1;
                while i < args.len() && !args[i].starts_with("--") {
                    ns.push(args[i].parse().unwrap());
                    i += 1;
                }
            }
            "--workers" => {
                workers = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--probe-variants" => {
                probe_variants = true;
                i += 1;
            }
            "--track-p-r0" => {
                track_p_r0_low = true;
                i += 1;
            }
            "--emit-lean-dir" => {
                emit_lean_dir = Some(args[i + 1].clone());
                i += 2;
            }
            "--caps-json" => {
                caps_json_path = Some(args[i + 1].clone());
                i += 2;
            }
            "--relcaps-lean" => {
                relcaps_path = args[i + 1].clone();
                i += 2;
            }
            "--out-summary" => {
                out_summary_path = Some(args[i + 1].clone());
                i += 2;
            }
            other => panic!("Unknown arg for build-wsqrt-low: {}", other),
        }
    }

    let metric = Metric::Mix70_50;
    let shift_den = 256usize;
    let m_grid = 512usize;
    let caps_json = parse_json(&fs::read_to_string(caps_json_path.as_ref().unwrap()).unwrap()).unwrap();
    let sc_caps_all = parse_sc_caps_lean(Path::new(&relcaps_path), &ns);

    let parse_gmap = |key: &str| -> Option<(Vec<(usize, usize, usize)>, BTreeMap<(usize, usize), usize>)> {
        let node = caps_json.get(key)?;
        let mut entries = Vec::new();
        let mut m = BTreeMap::new();
        for c in node.get_req("cells").as_array().unwrap() {
            let r = c.get_req("r").as_usize().unwrap();
            let a = c.get_req("a").as_usize().unwrap();
            let mg = c.get_req("maxg").as_usize().unwrap();
            entries.push((r, a, mg));
            m.insert((r, a), mg);
        }
        Some((entries, m))
    };

    let mut summary_lines: Vec<String> = Vec::new();

    for &n in &ns {
        let t0 = Instant::now();
        let mn_rat = metric.sharp_m_bracket(n);
        let dmax_tab = exact_d_max_table(n);
        let max_j = n - 2;
        let d_val = base_lcm(n);
        let grid_pts = low_w_grid_for_n(n);
        let base_ints: Vec<(Q128, Q128)> = grid_pts.windows(2).map(|w| (w[0], w[1])).collect();

        let grids = build_two_sided_grids_wsqrt_t(n, 40, workers);
        let (mr_lo, mr_hi, dp_cells) = build_low_dp_cells(n);
        let sc_caps_n = sc_caps_all.get(&n).cloned().unwrap_or_default();

        let rpp_cache: Mutex<HashMap<(Q128, Q128), Vec<usize>>> = Mutex::new(HashMap::new());
        let schur_cache: Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>> =
            Mutex::new(HashMap::new());

        // Pre-populate base_ints caches in parallel
        {
            let w = workers.max(1).min(base_ints.len().max(1));
            let next_i = std::sync::atomic::AtomicUsize::new(0);
            thread::scope(|s| {
                for _ in 0..w {
                    s.spawn(|| loop {
                        let idx = next_i.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= base_ints.len() {
                            break;
                        }
                        let (wl, wh) = base_ints[idx];
                        let rows = compute_slice_wsqrt_t(n, 2, m_grid, wl, wh, shift_den);
                        let avec = rpp_avec_from_rows(n, max_j, &rows);
                        rpp_cache.lock().unwrap().insert((wl, wh), avec);
                        let ents: Vec<SchurWTwoSidedEntry> = (mr_lo..=mr_hi)
                            .map(|r| solve_two_sided_best(metric, n, r, wl, wh, &grids))
                            .collect();
                        schur_cache.lock().unwrap().insert((wl, wh), ents);
                    });
                }
            });
        }

        let (clean_entries, clean_gmap) = parse_gmap(&format!("n{}_clean", n)).unwrap();

        if probe_variants {
            let mut probes: Vec<(String, bool, Option<BTreeMap<(usize, usize), usize>>)> = Vec::new();
            probes.push(("G_clean".into(), false, Some(clean_gmap.clone())));
            if let Some((_, leg_gm)) = parse_gmap(&format!("n{}_legacy", n)) {
                probes.push(("G_legacy".into(), false, Some(leg_gm)));
            }
            if n == 11 {
                if let Some((_, ver_gm)) = parse_gmap("n11_verified") {
                    probes.push(("G_verif15".into(), false, Some(ver_gm)));
                }
            }
            if n <= 12 {
                probes.push(("P_r0".into(), true, None));
                probes.push(("P_mr".into(), false, None));
            } else {
                probes.push(("P_mr".into(), false, None));
            }
            for (label, r0_flag, gm_opt) in probes {
                let td = solve_track_div_low_wsqrt(
                    n, r0_flag, mr_lo, mr_hi, max_j, shift_den, m_grid, &label, gm_opt.as_ref(),
                    "baseLcm", d_val, &base_ints, &grids, &dp_cells, &sc_caps_n, &mn_rat,
                    &dmax_tab, &rpp_cache, &schur_cache, workers,
                );
                let p0 = &td.prime_variants[0];
                let mut worst_cell = (0usize, 0usize, 0usize, 0.0f64, Q128::new(0, 1), Q128::new(0, 1));
                for iv in &td.intervals {
                    for c in &iv.cells {
                        let bf = c.cell.b_prime.to_f64();
                        if bf > worst_cell.3 {
                            worst_cell = (c.cell.r, c.cell.a_supp, c.cell.d_cell, bf, iv.w_lo, iv.w_hi);
                        }
                    }
                }
                let line = format!(
                    "[PROBE n={:2} k={:2} {:9}] rppW={:8.4} scen={:8.4} tgt={:8.4} ints={:2} p0={} [{}..{}] | bn=(r={},a={},d={})@{:.4} on [{}/{},{}/{}]",
                    n, n + 1, label, td.b_rppw_only_f, td.b_scen.to_f64(), td.b_target.to_f64(),
                    td.intervals.len(), p0.primes.len(), p0.primes[0], p0.primes.last().unwrap(),
                    worst_cell.0, worst_cell.1, worst_cell.2, worst_cell.3,
                    worst_cell.4.num, worst_cell.4.den, worst_cell.5.num, worst_cell.5.den
                );
                println!("{}", line);
                summary_lines.push(line);
            }
            continue;
        }

        let td_g = solve_track_div_low_wsqrt(
            n, false, mr_lo, mr_hi, max_j, shift_den, m_grid, "G", Some(&clean_gmap),
            "baseLcm", d_val, &base_ints, &grids, &dp_cells, &sc_caps_n, &mn_rat,
            &dmax_tab, &rpp_cache, &schur_cache, workers,
        );
        let p_use_r0 = if n <= 12 { track_p_r0_low } else { false };
        let td_p = solve_track_div_low_wsqrt(
            n, p_use_r0, mr_lo, mr_hi, max_j, shift_den, m_grid, "P", None,
            "baseLcm", d_val, &base_ints, &grids, &dp_cells, &sc_caps_n, &mn_rat,
            &dmax_tab, &rpp_cache, &schur_cache, workers,
        );

        let mut tracks = vec![td_g];
        if n == 13 {
            let mut deg2_gmap = clean_gmap.clone();
            deg2_gmap.insert((3, 5), 24);
            deg2_gmap.insert((4, 5), 0);
            let td_g_deg2 = solve_track_div_low_wsqrt(
                n, false, mr_lo, mr_hi, max_j, shift_den, m_grid, "G_deg2", Some(&deg2_gmap),
                "baseLcm", d_val, &base_ints, &grids, &dp_cells, &sc_caps_n, &mn_rat,
                &dmax_tab, &rpp_cache, &schur_cache, workers,
            );
            tracks.push(td_g_deg2);
        }
        tracks.push(td_p);
        for td in &tracks {
            let p_desc: Vec<String> = td
                .prime_variants
                .iter()
                .map(|pv| {
                    format!(
                        "{}:{}p[{}..{}](ln={:.4})",
                        pv.name,
                        pv.primes.len(),
                        pv.primes[0],
                        pv.primes.last().unwrap(),
                        pv.log_n
                    )
                })
                .collect();
            let line = format!(
                "[WSqrt+HKZ3 n={:2} k={:2} {:1} baseLcm] rppW={:8.4} scen={:8.4} tgt={:8.4} ints={:2} | {}",
                n,
                n + 1,
                td.track_name,
                td.b_rppw_only_f,
                td.b_scen.to_f64(),
                td.b_target.to_f64(),
                td.intervals.len(),
                p_desc.join(" | ")
            );
            println!("{}", line);
            summary_lines.push(line);
        }

        if let Some(ref lean_dir) = emit_lean_dir {
            let mut iv_set: BTreeSet<(Q128, Q128)> = BTreeSet::new();
            for td in &tracks {
                for iv in &td.intervals {
                    iv_set.insert((iv.w_lo, iv.w_hi));
                }
            }
            let iv_list: Vec<(Q128, Q128)> = iv_set.into_iter().collect();
            let mut rpp_slices: Vec<(usize, Q128, Q128, Vec<RppRow>)> = Vec::with_capacity(iv_list.len());
            for (wl, wh) in iv_list {
                let rows = compute_slice_wsqrt_t(n, 2, m_grid, wl, wh, shift_den);
                rpp_slices.push((n, wl, wh, rows));
            }
            let lean_src = emit_staged_cells_wsqrt_low_lean(
                n,
                shift_den,
                m_grid,
                &mn_rat,
                &dmax_tab,
                &grids,
                &rpp_slices,
                &clean_entries,
                &tracks,
            );
            let out_path = Path::new(lean_dir).join(format!("StagedCellsWSqrt{}.lean", n + 1));
            let nlines = lean_src.lines().count();
            fs::write(&out_path, lean_src).unwrap();
            println!(
                "[EMIT] Wrote {} ({} lines, {} R++ slices, {:.1}s)",
                out_path.display(),
                nlines,
                rpp_slices.len(),
                t0.elapsed().as_secs_f64()
            );
        }
    }

    if let Some(ref sp) = out_summary_path {
        fs::write(sp, summary_lines.join("\n") + "\n").unwrap();
    }
}
"""


def compile_temp_wbounds(tmp_dir: Path) -> Path:
    """Copy `tools/wbounds` to `tmp_dir`, patch `staged_lin.rs` + `main.rs`, and build release binary."""
    dst = tmp_dir / "wbounds"
    shutil.copytree(
        WBOUNDS_DIR,
        dst,
        ignore=shutil.ignore_patterns("target", ".git"),
    )
    staged_lin_rs = dst / "src" / "staged_lin.rs"
    staged_lin_rs.write_text(staged_lin_rs.read_text() + "\n" + build_rust_patch())

    main_rs = dst / "src" / "main.rs"
    main_txt = main_rs.read_text()
    anchor = '"build-w" => staged_w::run_cli_build(&args[2..], false),'
    if anchor not in main_txt:
        raise RuntimeError(f"Could not find `{anchor}` in main.rs")
    replacement = (
        '"build-wsqrt-low" => staged_lin::run_cli_build_wsqrt_low(&args[2..]),\n'
        '        ' + anchor
    )
    main_rs.write_text(main_txt.replace(anchor, replacement, 1))

    cargo_bin = shutil.which("cargo") or str(Path.home() / ".cargo" / "bin" / "cargo")
    env = os.environ.copy()
    cargo_dir = str(Path(cargo_bin).parent)
    if cargo_dir not in env.get("PATH", ""):
        env["PATH"] = f"{cargo_dir}:{env.get('PATH', '')}"

    res = subprocess.run(
        [cargo_bin, "build", "--release"],
        cwd=dst,
        env=env,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        print(res.stderr)
        raise subprocess.CalledProcessError(res.returncode, res.args, res.stdout, res.stderr)
    return dst / "target" / "release" / "lr-wbounds"


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Deterministic pure-kernel emitter for StagedCellsWSqrt{12,13,14}.lean"
    )
    parser.add_argument(
        "--n",
        type=int,
        nargs="+",
        default=[11, 12, 13],
        help="Dimensions n to process (default: 11 12 13 -> k = 12 13 14)",
    )
    parser.add_argument("--workers", type=int, default=6, help="Worker threads (default: 6)")
    parser.add_argument(
        "--probe-variants",
        action="store_true",
        help="Probe Track G (clean/legacy/verified) and Track P (r=0 vs MR) without emitting Lean",
    )
    parser.add_argument(
        "--track-p-r0",
        action="store_true",
        help="Use r=0 instead of multi-rank r=2..7/8 for n=11,12 Track P",
    )
    parser.add_argument(
        "--emit-lean-dir",
        type=Path,
        default=SIEVE_DIR,
        help="Output directory for StagedCellsWSqrt{12,13,14}.lean",
    )
    parser.add_argument(
        "--extra-caps",
        type=Path,
        default=None,
        help="Optional extra caps JSON",
    )
    parser.add_argument(
        "--out-summary",
        type=Path,
        default=None,
        help="Optional path to save summary table",
    )
    args = parser.parse_args()

    t_start = time.time()
    payload = build_caps_json_payload(args.extra_caps)

    with tempfile.TemporaryDirectory(prefix="wsqrt_low_") as td:
        tmp = Path(td)
        caps_json = tmp / "caps_low.json"
        caps_json.write_text(json.dumps(payload, indent=2))

        print("[emit_wsqrt_low] Building patched lr-wbounds in scratch dir...")
        bin_path = compile_temp_wbounds(tmp)
        print(f"[emit_wsqrt_low] Built in {time.time() - t_start:.1f}s")

        cmd = [
            str(bin_path),
            "build-wsqrt-low",
            "--n",
            *[str(n) for n in args.n],
            "--workers",
            str(args.workers),
            "--caps-json",
            str(caps_json),
            "--relcaps-lean",
            str(RELCAPS_LOW_LEAN),
        ]
        if args.probe_variants:
            cmd.append("--probe-variants")
        else:
            cmd.extend(["--emit-lean-dir", str(args.emit_lean_dir)])
        if args.track_p_r0:
            cmd.append("--track-p-r0")
        if args.out_summary is not None:
            cmd.extend(["--out-summary", str(args.out_summary)])

        subprocess.run(cmd, cwd=REPO_ROOT, check=True)


if __name__ == "__main__":
    main()
