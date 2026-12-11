#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for Campaign A Wave 15 back-port (`k = 12..17`, `n = 11..16`):
`LonelyRunner/Sieve/StagedCellsW15Sharp{12..17}.lean`.

Stacks ALL universal Wave 12-14 zero-enumeration analytic breakthroughs onto `k = 12..17`:
  1. `CubeSharpCore.lean` (`Mix(.60, 1/3)` cube-root speed-weight metric `q_cube(u) = 1 + (2/3) u^{1/3}`,
     `Q_max = 5/3`, `w_max = 3/5`, universal `M_n = 531441 (n - 6)^(n - 6) / n^n`):
     - Lever 2B: Sharp `R++` `k = n` concavity fix (`phiUpNWCubeQ` / `rppPassTableFastWCubeSharpQ_sound`),
     - Lever 2A: Exact 1-variable calculus `H_W` (`CubeCalcPosCert` / `CubeCalcNegCert`,
                 `direct_W_cube_{pos,neg}_of_calc`, `schur_W_jensen_cube_{pos,neg}_of_calc`),
     - Lever 5C: `W`-coupled `PddWaste` / `Dmax` (`rankPrefPowN_W` / `checkDmaxWitnessCellRowCubeSharpQ` /
                 `checkPddWitnessRowCubeSharpQ`),
     - Lever 2C/D: `M = 2048, Q = 1024`, adaptive `1/80` `W`-slices around the peak with greedy coarsening,
     - `Voronoi2DPooling` (`ρ = 1` PAV lower envelope + exact `L^L` for `1 <= L <= 8` + `HKZ-3` for `9 <= L <= 16`).
  2. `RelationCapsSpecCone.lean` (`scCapCone{12..16}` for `k = 13..17`, combined with `GenumCapsDeg2Low`
     via pointwise `min`), plus pure-Euclidean `RelationRankTierB` floors (`w = 1/2 <= 3/5 = 1/Q_max`)
     for `k = 16, 17` (`n = 15, 16`).
  3. Standard Track `G` `baseLcm` endpoints for `k = 13..17` (`n = 12..16`) and zero-`GenumCaps`
     standard Track `P` `baseLcm` endpoints for `k = 12` (`n = 11`), matching all `StagedCellsWSqrt{12..17}.lean`
     `p_gt_k` and production `p_ge_*` / `B*` endpoints.

Never modifies `tools/wbounds/` or any frozen file in the repository: compiles a temporary scratch
copy of `tools/wbounds/` inside `tempfile.TemporaryDirectory`. Python 3.9+ clean.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
WBOUNDS_DIR = REPO_ROOT / "tools" / "wbounds"
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
GENUM_CAPS_LOW_LEAN = SIEVE_DIR / "GenumCapsLow.lean"
SPEC_CONE_LEAN = SIEVE_DIR / "RelationCapsSpecCone.lean"

sys.path.insert(0, str(REPO_ROOT / "scripts"))
import emit_cube_sharp as ecs  # noqa: E402


# Exact `GenumCapsDeg2Low` tables (matching `LonelyRunner/Sieve/GenumCapsDeg2Low.lean` bit-for-bit)
EXTRA_CAPS_BY_N: Dict[int, List[Tuple[int, int, int]]] = {
    11: [(4, 9, 1029)],
    12: [(4, 10, 729)],
    13: [(4, 11, 828), (5, 8, 2940)],
    14: [(5, 9, 2999), (5, 10, 3999)],
    15: [(6, 9, 29999)],
    16: [],
}

DEG2_OVERRIDES_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    11: {(3, 6): 49, (4, 6): 349},
    12: {(3, 6): 45, (4, 6): 225},
    13: {(3, 5): 24, (4, 5): 0, (4, 6): 225},
    14: {(3, 6): 0, (4, 6): 133, (4, 7): 179},
    15: {(4, 7): 0},
    16: {(4, 6): 48, (5, 6): 0},
}

EXPECTED_DEG2_COUNTS: Dict[int, int] = {
    11: 21,
    12: 26,
    13: 20,
    14: 26,
    15: 22,
    16: 27,
}


def parse_cell_cap_list(lean_path: Path, def_name: str) -> List[Tuple[int, int, int]]:
    """Parse `def <def_name> : List CellCapEntry := [...]` from a Lean module."""
    txt = lean_path.read_text()
    pat = re.compile(
        rf"def {re.escape(def_name)}\s*:\s*List\s+(?:GenumCaps\.)?CellCapEntry\s*:=\s*\[(.*?)\]",
        re.S,
    )
    m = pat.search(txt)
    if m is None:
        raise ValueError(f"Could not find {def_name} in {lean_path}")
    entries: List[Tuple[int, int, int]] = []
    for em in re.finditer(
        r"\{\s*r\s*:=\s*(\d+)\s*,\s*a\s*:=\s*(\d+)\s*,\s*maxg\s*:=\s*(\d+)\s*\}",
        m.group(1),
    ):
        entries.append((int(em.group(1)), int(em.group(2)), int(em.group(3))))
    return entries


def load_deg2_caps_for_n(n: int) -> List[Tuple[int, int, int]]:
    """Load exact `GenumCapsDeg2Low.genumCaps{n}_deg2` entries matching Lean bit-for-bit."""
    entries = parse_cell_cap_list(GENUM_CAPS_LOW_LEAN, f"genumCaps{n}_clean")
    entries.extend(EXTRA_CAPS_BY_N[n])
    ovs = DEG2_OVERRIDES_BY_N[n]
    merged: List[Tuple[int, int, int]] = [(r, a, ovs.get((r, a), mg)) for (r, a, mg) in entries]
    assert len(merged) == EXPECTED_DEG2_COUNTS[n], (
        f"Expected {EXPECTED_DEG2_COUNTS[n]} deg2 caps for n={n}, got {len(merged)}"
    )
    return merged


def parse_sc_cap_cone(n: int) -> List[Tuple[int, int, int]]:
    """Parse exact `RelationCapsSpecCone.scCapCone{n}` entries directly from Lean."""
    if n < 12:
        return []
    txt = SPEC_CONE_LEAN.read_text()
    m = re.search(
        rf"def scCapCone{n}\s*\(r a : ℕ\) : ℕ :=\s*match r with(.*?)\|\s*_ => 0",
        txt,
        re.S,
    )
    if m is None:
        raise ValueError(f"scCapCone{n} not found in {SPEC_CONE_LEAN}")
    out: List[Tuple[int, int, int]] = []
    for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a\s*\[(.*?)\]", m.group(1)):
        r = int(rm.group(1))
        for am in re.finditer(r"\((\d+),\s*(\d+)\)", rm.group(2)):
            out.append((r, int(am.group(1)), int(am.group(2))))
    if not out:
        raise ValueError(f"Parsed 0 entries for scCapCone{n}")
    return out


def _fmt_rat_lean(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} : ℚ) / {q.denominator}"


def _fmt_neg_cert_lean(c: Dict[str, object]) -> str:
    return (
        f"⟨{_fmt_rat_lean(c['muLo'])}, {_fmt_rat_lean(c['muHi'])}, {c['kMu']}, "
        f"{_fmt_rat_lean(c['tbL'])}, {_fmt_rat_lean(c['tbR'])}, {c['kB']}, "
        f"{_fmt_rat_lean(c['tiL'])}, {_fmt_rat_lean(c['tiR'])}, {c['kI']}⟩"
    )


def _fmt_pos_cert_lean(c: Dict[str, object]) -> str:
    mode = "true" if c["isMonoDec"] else "false"
    return (
        f"⟨{_fmt_rat_lean(c['lamLo'])}, {_fmt_rat_lean(c['lamHi'])}, {c['kLam']}, "
        f"{mode}, {_fmt_rat_lean(c['tL'])}, {_fmt_rat_lean(c['tR'])}, {c['kB']}⟩"
    )


def synthesize_calc_table_for_n(
    n: int,
) -> List[Tuple[str, bool, int, int, int, int, int, int, str]]:
    """Synthesize and exact-verify all `CubeCalcNegCert` & `CubeCalcPosCert` base rows for `n`.
    Returns list of `(ctag, is_pos, b_num, b_den, cb_num, cb_den, ci_num, ci_den, lean_cert_expr)`.
    """
    rows: List[Tuple[str, bool, int, int, int, int, int, int, str]] = []
    for d_num, d_den in ecs.CALC_NEG_BASES:
        cb_n, cb_d, ci_n, ci_d, cert = ecs.synthesize_calc_neg_cert(n, d_num, d_den)
        tag = f"n{int(round(100.0 * d_num / d_den))}"
        rows.append((tag, False, d_num, d_den, cb_n, cb_d, ci_n, ci_d, _fmt_neg_cert_lean(cert)))
    for c_num, c_den in ecs.CALC_POS_BASES:
        cb_n, cb_d, ci_n, ci_d, cert = ecs.synthesize_calc_pos_cert(n, c_num, c_den)
        tag = f"p{int(round(100.0 * c_num / c_den))}"
        rows.append((tag, True, c_num, c_den, cb_n, cb_d, ci_n, ci_d, _fmt_pos_cert_lean(cert)))
    return rows


# ==============================================================================
# Scratch `tools/wbounds` Rust Patches (Zero Edits to Repo `tools/wbounds/`)
# ==============================================================================


def patch_metric_rs(src: str) -> str:
    """Add `Metric::Mix60_33` with adaptive `1/80` `W`-grid around `[1.05, 1.85]`."""
    replacements = [
        (
            "    Mix70_50,\n}",
            "    Mix70_50,\n    Mix60_33,\n}",
        ),
        (
            '            "mix70_50" | "sqrt" => Metric::Mix70_50,',
            '            "mix70_50" | "sqrt" => Metric::Mix70_50,\n'
            '            "mix60_33" | "cube" | "cuberoot" => Metric::Mix60_33,',
        ),
        (
            '            Metric::Mix70_50 => "mix70_50",',
            '            Metric::Mix70_50 => "mix70_50",\n'
            '            Metric::Mix60_33 => "mix60_33",',
        ),
        (
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(10, 7),",
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(10, 7),\n"
            "            Metric::Mix60_33 => Q128::new(5, 3),",
        ),
        (
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(7, 10),",
            "            Metric::Mix70_100 | Metric::Mix70_50 => Q128::new(7, 10),\n"
            "            Metric::Mix60_33 => Q128::new(3, 5),",
        ),
        (
            "            Metric::Mix70_50 => 1.0 + (3.0 / 7.0) * u.sqrt(),",
            "            Metric::Mix70_50 => 1.0 + (3.0 / 7.0) * u.sqrt(),\n"
            "            Metric::Mix60_33 => 1.0 + (2.0 / 3.0) * u.cbrt(),",
        ),
        (
            "                (q_lo, q_hi)\n            }\n        }\n    }",
            "                (q_lo, q_hi)\n            }\n"
            "            Metric::Mix60_33 => {\n"
            '                panic!("Mix60_33 uses exact calculus certs directly")\n'
            "            }\n"
            "        }\n    }",
        ),
        (
            "                assert!(exact <= cand);\n                cand\n            }\n        }\n    }",
            "                assert!(exact <= cand);\n                cand\n            }\n"
            "            Metric::Mix60_33 => {\n"
            "                assert!(n >= 7, \"Mix60_33 sharp_m_bracket requires n >= 7\");\n"
            "                let num = BigUint::from_u64(531441)\n"
            "                    .mul(&BigUint::from_u64((n - 6) as u64).pow((n - 6) as u32));\n"
            "                let den = BigUint::from_u64(n as u64).pow(n as u32);\n"
            "                let exact = BigRat::from_big(false, num, den);\n"
            "                let hi = exact.mul(&BigRat::from_i128(1_000_001, 1_000_000));\n"
            "                let cand = BigRat::simplest_in_interval(&exact, &hi);\n"
            "                assert!(exact <= cand);\n"
            "                cand\n"
            "            }\n"
            "        }\n    }",
        ),
        (
            "                Some((alpha, beta))\n            }\n        }\n    }",
            "                Some((alpha, beta))\n            }\n"
            "            Metric::Mix60_33 => {\n"
            "                let c = BigRat::from_i128(2, 3);\n"
            "                let ct = c.mul(p);\n"
            "                let q0 = BigRat::one().add(&ct);\n"
            "                let den = BigRat::from_int(6).add(&BigRat::from_int(5).mul(&ct));\n"
            "                let alpha = BigRat::from_int(6).mul(&q0.mul(&q0)).div(&den);\n"
            "                let beta = c.mul(&p.pow(7)).div(&den);\n"
            "                Some((alpha, beta))\n"
            "            }\n"
            "        }\n    }",
        ),
        (
            "                g.dedup();\n                g\n            }\n        }\n    }",
            "                g.dedup();\n                g\n            }\n"
            "            Metric::Mix60_33 => {\n"
            "                let w_min = Q128::new(3, 5);\n"
            "                let cap = Q128::new(3 * n as i128, 5);\n"
            "                let mut g: Vec<Q128> = Vec::new();\n"
            "                g.push(w_min);\n"
            "                for num in 6..=32i128 {\n"
            "                    let q = Q128::new(num, 10);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                for num in 16..=52i128 {\n"
            "                    let q = Q128::new(num, 20);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                if fine_w {\n"
            "                    for num in 34..=104i128 {\n"
            "                        let q = Q128::new(num, 40);\n"
            "                        if q >= w_min && q <= cap {\n"
            "                            g.push(q);\n"
            "                        }\n"
            "                    }\n"
            "                    // Adaptive 1/80 W-refinement across peak region [1.05, 1.85]\n"
            "                    for num in 84..=148i128 {\n"
            "                        let q = Q128::new(num, 80);\n"
            "                        if q >= w_min && q <= cap {\n"
            "                            g.push(q);\n"
            "                        }\n"
            "                    }\n"
            "                }\n"
            "                for &(a, b) in &[(7, 2), (4, 1), (9, 2), (5, 1), (6, 1), (7, 1), (9, 1)] {\n"
            "                    let q = Q128::new(a, b);\n"
            "                    if q >= w_min && q <= cap {\n"
            "                        g.push(q);\n"
            "                    }\n"
            "                }\n"
            "                g.push(cap);\n"
            "                g.sort();\n"
            "                g.dedup();\n"
            "                g\n"
            "            }\n"
            "        }\n    }",
        ),
    ]
    out = src
    for old, new in replacements:
        assert old in out, f"metric.rs patch anchor not found:\n{old}"
        out = out.replace(old, new, 1)
    return out


def patch_staged_lin_vor2d(src: str) -> str:
    """Upgrade scratch `staged_lin.rs` pooling from `HKZ-3` to `Voronoi2DPooling.vor2dCert16` +
    optimal `ρ = 1` PAV lower envelope (`ρ ∈ {1.0, 0.98, 0.95, 0.90, 0.85, 0.793}` + raw)."""
    old_cert = """pub fn hkz3_cert_c16(l: usize) -> (u128, u64) {
    match l {
        1 => (1, 1),
        2 => (49, 12),
        3 => (35_823, 1_250),
        4 => (738_717, 2_500),
        5 => (1_028_879, 250),
        6 => (749_338_867, 10_000),
        7 => (1_737_500, 1),
        8 => (50_767_708, 1),
        9 => (1_852_559_191, 1),
        10 => (84_149_659_974, 1),
        11 => (4_746_203_859_144, 1),
        12 => (332_274_225_323_762, 1),
        13 => (28_875_843_235_296_767, 1),
        14 => (3_117_595_285_750_683_081, 1),
        15 => (418_587_598_521_110_169_008u128, 1),
        16 => (69_978_243_607_628_398_543_942u128, 1),
        _ => panic!("hkz3_cert_c16 out of range L={}", l),
    }
}"""
    new_cert = """/// Exact denominator-free `Voronoi2DPooling.vor2dCert16` table:
/// `L^L` for `1 <= L <= 8` and `hkz3CertNum16 (L - 1)` for `9 <= L <= 16` (denominator `1`).
pub fn hkz3_cert_c16(l: usize) -> (u128, u64) {
    match l {
        1 => (1, 1),
        2 => (4, 1),
        3 => (27, 1),
        4 => (256, 1),
        5 => (3_125, 1),
        6 => (46_656, 1),
        7 => (823_543, 1),
        8 => (16_777_216, 1),
        9 => (1_852_559_191, 1),
        10 => (84_149_659_974, 1),
        11 => (4_746_203_859_144, 1),
        12 => (332_274_225_323_762, 1),
        13 => (28_875_843_235_296_767, 1),
        14 => (3_117_595_285_750_683_081, 1),
        15 => (418_587_598_521_110_169_008u128, 1),
        16 => (69_978_243_607_628_398_543_942u128, 1),
        _ => panic!("vor2d_cert_c16 out of range L={}", l),
    }
}"""
    assert old_cert in src, "staged_lin.rs hkz3_cert_c16 anchor not found"
    out = src.replace(old_cert, new_cert, 1)

    old_pav = """fn pav_geom_793_f64(fs_in: &[f64]) -> Vec<f64> {
    let m = fs_in.len();
    let mut f = fs_in.to_vec();
    for j in (0..m.saturating_sub(1)).rev() {
        if f[j + 1] < f[j] {
            f[j] = f[j + 1];
        }
    }
    let r = 1000.0f64 / 793.0f64;
    let w: Vec<f64> = (0..m).map(|i| r.powi(i as i32)).collect();
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(m);
    for j in 0..m {
        let db = if j > 0 { f[j] - f[j - 1] } else { f[j] };
        blocks.push((db, w[j], j, j));
        while blocks.len() >= 2 {
            let len = blocks.len();
            if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                let b2 = blocks.pop().unwrap();
                let b1 = blocks.pop().unwrap();
                blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
            } else {
                break;
            }
        }
    }
    let mut g = Vec::with_capacity(m);
    let mut acc = 0.0f64;
    for &(db, sw, s, e) in &blocks {
        let y = db / sw;
        for i in s..=e {
            acc += y * w[i];
            g.push(acc);
        }
    }
    g
}"""
    new_pav = """fn pav_geom_rho_f64(fs_in: &[f64], rho: f64) -> Vec<f64> {
    let m = fs_in.len();
    let mut f = fs_in.to_vec();
    for j in (0..m.saturating_sub(1)).rev() {
        if f[j + 1] < f[j] {
            f[j] = f[j + 1];
        }
    }
    let r = 1.0f64 / rho;
    let w: Vec<f64> = (0..m).map(|i| r.powi(i as i32)).collect();
    let mut blocks: Vec<(f64, f64, usize, usize)> = Vec::with_capacity(m);
    for j in 0..m {
        let db = if j > 0 { f[j] - f[j - 1] } else { f[j] };
        blocks.push((db, w[j], j, j));
        while blocks.len() >= 2 {
            let len = blocks.len();
            if blocks[len - 2].0 / blocks[len - 2].1 > blocks[len - 1].0 / blocks[len - 1].1 {
                let b2 = blocks.pop().unwrap();
                let b1 = blocks.pop().unwrap();
                blocks.push((b1.0 + b2.0, b1.1 + b2.1, b1.2, b2.3));
            } else {
                break;
            }
        }
    }
    let mut g = Vec::with_capacity(m);
    let mut acc = 0.0f64;
    for &(db, sw, s, e) in &blocks {
        let y = db / sw;
        for i in s..=e {
            acc += y * w[i];
            g.push(acc);
        }
    }
    g
}

fn pav_geom_793_f64(fs_in: &[f64]) -> Vec<f64> {
    pav_geom_rho_f64(fs_in, 1.0)
}"""
    assert old_pav in out, "staged_lin.rs pav_geom_793_f64 anchor not found"
    out = out.replace(old_pav, new_pav, 1)

    old_dp = """pub fn hkz3_dp_nat(fs: &[BigRat]) -> Hkz3PoolCert {
    let m = fs.len();
    assert!(m >= 1 && m <= 16, "hkz3_dp_nat requires 1 <= m <= 16, got {}", m);
    let scale_rat = BigRat::from_int(HKZ3_SCALE as i128);
    let fs_raw_cap: Vec<u64> = fs
        .iter()
        .map(|f| f.mul(&scale_rat).floor_nonneg().to_u64().expect("fs_nat fits in u64"))
        .collect();

    // Candidate 1: sound PAV(0.793) lower envelope clamped to `<= fs_raw_cap`
    let fs_f: Vec<f64> = fs.iter().map(|f| f.to_f64()).collect();
    let g_pav = pav_geom_793_f64(&fs_f);
    let mut fs_nat_pav: Vec<u64> = (0..m)
        .map(|j| {
            let v = (g_pav[j] * (HKZ3_SCALE as f64)).floor().max(1.0) as u64;
            v.min(fs_raw_cap[j])
        })
        .collect();
    for j in (0..m - 1).rev() {
        if fs_nat_pav[j] >= fs_nat_pav[j + 1] {
            assert!(fs_nat_pav[j + 1] > 0, "fs_nat_pav underflow at j={}", j);
            fs_nat_pav[j] = fs_nat_pav[j + 1] - 1;
        }
    }
    assert!(fs_nat_pav[0] > 0);
    for j in 0..m {
        assert!(BigRat::from_i128(fs_nat_pav[j] as i128, HKZ3_SCALE as i128) <= fs[j]);
    }
    let cert_pav = hkz3_dp_nat_from_fs_nat(fs_nat_pav);

    // Candidate 2: raw floored `fs_raw_cap` (if strictly increasing); keep whichever yields higher `ps_nat[m-1]`
    let mut fs_nat_raw = fs_raw_cap.clone();
    let mut raw_ok = true;
    for j in (0..m - 1).rev() {
        if fs_nat_raw[j] >= fs_nat_raw[j + 1] {
            if fs_nat_raw[j + 1] <= 1 {
                raw_ok = false;
                break;
            }
            fs_nat_raw[j] = fs_nat_raw[j + 1] - 1;
        }
    }
    if raw_ok && fs_nat_raw[0] > 0 {
        let cert_raw = hkz3_dp_nat_from_fs_nat(fs_nat_raw);
        if cert_raw.ps_nat[m - 1] > cert_pav.ps_nat[m - 1] {
            return cert_raw;
        }
    }
    cert_pav
}"""
    new_dp = """pub fn hkz3_dp_nat(fs: &[BigRat]) -> Hkz3PoolCert {
    let m = fs.len();
    assert!(m >= 1 && m <= 16, "vor2d_dp_nat requires 1 <= m <= 16, got {}", m);
    let scale_rat = BigRat::from_int(HKZ3_SCALE as i128);
    let fs_raw_cap: Vec<u64> = fs
        .iter()
        .map(|f| f.mul(&scale_rat).floor_nonneg().to_u64().expect("fs_nat fits in u64"))
        .collect();
    let fs_f: Vec<f64> = fs.iter().map(|f| f.to_f64()).collect();

    let mut cands: Vec<Vec<u64>> = Vec::with_capacity(7);
    for &rho in &[1.0f64, 0.98, 0.95, 0.90, 0.85, 0.793] {
        let g = pav_geom_rho_f64(&fs_f, rho);
        let fn_vec: Vec<u64> = (0..m)
            .map(|j| {
                let v = (g[j] * (HKZ3_SCALE as f64)).floor().max(1.0) as u64;
                v.min(fs_raw_cap[j])
            })
            .collect();
        cands.push(fn_vec);
    }
    cands.push(fs_raw_cap.clone());

    let mut best: Option<Hkz3PoolCert> = None;
    for mut fn_vec in cands {
        let mut ok = true;
        for j in (0..m - 1).rev() {
            if fn_vec[j] >= fn_vec[j + 1] {
                if fn_vec[j + 1] <= 1 {
                    ok = false;
                    break;
                }
                fn_vec[j] = fn_vec[j + 1] - 1;
            }
        }
        if !ok || fn_vec[0] == 0 {
            continue;
        }
        let mut le_ok = true;
        for j in 0..m {
            if BigRat::from_i128(fn_vec[j] as i128, HKZ3_SCALE as i128) > fs[j] {
                le_ok = false;
                break;
            }
        }
        if !le_ok {
            continue;
        }
        let cert = hkz3_dp_nat_from_fs_nat(fn_vec);
        let better = match &best {
            None => true,
            Some(cur) => cert.ps_nat[m - 1] > cur.ps_nat[m - 1],
        };
        if better {
            best = Some(cert);
        }
    }
    best.expect("vor2d_dp_nat failed to find valid candidate")
}"""
    assert old_dp in out, "staged_lin.rs hkz3_dp_nat anchor not found"
    out = out.replace(old_dp, new_dp, 1)
    return out


RPP_CUBE_SHARP_PATCH = r"""
/// Exact pure-`Nat` mirror of `CubeSharpCore.findTCeilWCube` (15-step binary search).
pub fn find_t_ceil_w_cube(m_grid: usize, w_num: u128, w_den: u128) -> usize {
    if 3 * w_den <= 5 * w_num {
        return m_grid;
    }
    let m_u = m_grid as u128;
    let m2 = m_u * m_u;
    let m5 = m2 * m2 * m_u;
    let mut lo = 0usize;
    let mut hi = m_grid;
    for _ in 0..15 {
        if hi <= lo {
            return hi;
        }
        let mid = (lo + hi) / 2;
        let mid_u = mid as u128;
        let mid3 = mid_u * mid_u * mid_u;
        let lhs = BigUint::from_u128(w_num)
            .mul(&BigUint::from_u128(m5))
            .mul(&BigUint::from_u128(3 * m_u + 2 * mid_u));
        let rhs = BigUint::from_u128(3)
            .mul(&BigUint::from_u128(mid3))
            .mul(&BigUint::from_u128(mid3))
            .mul(&BigUint::from_u128(w_den));
        if lhs <= rhs {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    hi
}

/// Exact pure-rational `t = m / M` radical table matching `CubeSharpCore.rppRadWCubeSharpQ`
/// (`k = n` concavity fix via `phiUpNWCubeQ` + exact `t = m/M` dyadic `k < n`).
pub fn precompute_rpp_rad_w_cube_sharp(
    n: usize,
    m_grid: usize,
    w_lo: Q128,
    w_hi: Q128,
) -> HashMap<(usize, usize, usize), (u128, u128)> {
    let mut cache = HashMap::new();
    if n < 3 || m_grid == 0 || w_hi.num <= 0 {
        return cache;
    }
    let lp = w_lo.num.max(0) as u128;
    let lq = w_lo.den as u128;
    let hp = w_hi.num as u128;
    let hq = w_hi.den as u128;
    let m_u = m_grid as u128;
    let m2 = m_u * m_u;
    let m5 = m2 * m2 * m_u;
    let qm_n = 5u128;
    let qm_d = 3u128;
    let wm_n = 3u128;
    let wm_d = 5u128;

    let mut q_pts: Vec<(u128, u128)> = Vec::with_capacity(m_grid + 1);
    let mut w_pts: Vec<(u128, u128)> = Vec::with_capacity(m_grid + 1);
    for m in 0..=m_grid {
        let mu = m as u128;
        let qn = 3 * m_u + 2 * mu;
        let qd = 3 * m_u;
        q_pts.push(reduce_u128(qn, qd));
        let m3 = mu * mu * mu;
        w_pts.push(reduce_u128(3 * m3 * m3, m5 * qn));
    }

    #[derive(Clone, Copy)]
    struct CellPreT {
        qf_n: u128,
        qf_d: u128,
        gw_n: u128,
        gw_d: u128,
        qf_f: f64,
        gw_f: f64,
    }

    #[inline]
    fn add_frac(n1: u128, d1: u128, n2: u128, d2: u128) -> (u128, u128) {
        let g = gcd_u128(d1, d2);
        let d1g = d1 / g;
        let d2g = d2 / g;
        let num = n1
            .checked_mul(d2g)
            .expect("add_frac n1*d2g")
            .checked_add(n2.checked_mul(d1g).expect("add_frac n2*d1g"))
            .expect("add_frac sum");
        let den = d1g.checked_mul(d2).expect("add_frac den");
        reduce_u128(num, den)
    }

    #[inline]
    fn compute_gw(wn: u128, wd: u128, nk_u: u128, wm_n: u128, wm_d: u128, hp: u128, hq: u128) -> (u128, u128) {
        let (tn, td) = add_frac(wn, wd, nk_u * wm_n, wm_d);
        if !frac_gt_u128(hp, hq, tn, td) {
            let g1 = gcd_u128(wn, hp);
            let g2 = gcd_u128(hq, wd);
            reduce_u128(
                (wn / g1).checked_mul(hq / g2).expect("compute_gw num1"),
                (wd / g2).checked_mul(hp / g1).expect("compute_gw den1"),
            )
        } else {
            let g1 = gcd_u128(wn, tn);
            let g2 = gcd_u128(td, wd);
            reduce_u128(
                (wn / g1).checked_mul(td / g2).expect("compute_gw num2"),
                (wd / g2).checked_mul(tn / g1).expect("compute_gw den2"),
            )
        }
    }

    let mut phi_by_k_rho: Vec<Vec<(u128, u128)>> = vec![vec![(0, 1); n + 1]; n];
    let mut phi_jplus1_by_k: Vec<(u128, u128)> = vec![(0, 1); n];

    for k in 1..n {
        let k_u = k as u128;
        let nk_u = (n - k) as u128;
        let mut pre: Vec<CellPreT> = Vec::with_capacity(2 * m_grid + 1);

        // Case A: k0 in F
        if k == 1 {
            let (tail_n, tail_d) = reduce_u128((n as u128) * wm_n, wm_d);
            if !frac_gt_u128(wm_n, wm_d, hp, hq) && !frac_gt_u128(lp, lq, tail_n, tail_d) {
                let (gw_n, gw_d) = compute_gw(wm_n, wm_d, nk_u, wm_n, wm_d, hp, hq);
                pre.push(CellPreT {
                    qf_n: qm_n,
                    qf_d: qm_d,
                    gw_n,
                    gw_d,
                    qf_f: qm_n as f64 / qm_d as f64,
                    gw_f: gw_n as f64 / gw_d as f64,
                });
            }
        } else {
            let k1_u = (k - 1) as u128;
            for m in 0..m_grid {
                let (wfa_n, wfa_d) = add_frac(wm_n, wm_d, k1_u * w_pts[m].0, w_pts[m].1);
                if frac_gt_u128(wfa_n, wfa_d, hp, hq) {
                    break;
                }
                let (wfb_n, wfb_d) = add_frac(wm_n, wm_d, k1_u * w_pts[m + 1].0, w_pts[m + 1].1);
                let (tb_n, tb_d) = add_frac(wfb_n, wfb_d, nk_u * wm_n, wm_d);
                if frac_gt_u128(lp, lq, tb_n, tb_d) {
                    continue;
                }
                let (gw_n, gw_d) = compute_gw(wfa_n, wfa_d, nk_u, wm_n, wm_d, hp, hq);
                let (qf_n, qf_d) = add_frac(qm_n, qm_d, k1_u * q_pts[m + 1].0, q_pts[m + 1].1);
                pre.push(CellPreT {
                    qf_n,
                    qf_d,
                    gw_n,
                    gw_d,
                    qf_f: qf_n as f64 / qf_d as f64,
                    gw_f: gw_n as f64 / gw_d as f64,
                });
            }
        }

        // Case B: k0 not in F
        for m in 0..m_grid {
            let (wfa_n, wfa_d) = reduce_u128(k_u * w_pts[m].0, w_pts[m].1);
            let (wfa_p_n, wfa_p_d) = add_frac(wfa_n, wfa_d, wm_n, wm_d);
            if frac_gt_u128(wfa_p_n, wfa_p_d, hp, hq) {
                break;
            }
            let (wfb_n, wfb_d) = reduce_u128(k_u * w_pts[m + 1].0, w_pts[m + 1].1);
            let (tb_n, tb_d) = add_frac(wfb_n, wfb_d, nk_u * wm_n, wm_d);
            if frac_gt_u128(lp, lq, tb_n, tb_d) {
                continue;
            }
            let (gw_n, gw_d) = compute_gw(wfa_n, wfa_d, nk_u, wm_n, wm_d, hp, hq);
            let (qf_n, qf_d) = reduce_u128(k_u * q_pts[m + 1].0, q_pts[m + 1].1);
            pre.push(CellPreT {
                qf_n,
                qf_d,
                gw_n,
                gw_d,
                qf_f: qf_n as f64 / qf_d as f64,
                gw_f: gw_n as f64 / gw_d as f64,
            });
        }

        if pre.is_empty() {
            continue;
        }
        let mut max_qf_n = 0u128;
        let mut max_qf_d = 1u128;
        for c in &pre {
            if frac_gt_u128(c.qf_n, c.qf_d, max_qf_n, max_qf_d) {
                max_qf_n = c.qf_n;
                max_qf_d = c.qf_d;
            }
        }
        phi_jplus1_by_k[k] = (max_qf_n, max_qf_d);

        for rho in 2..n {
            let rho_u = rho as u128;
            let rho_f = rho as f64;
            let mut max_f = 0.0f64;
            for c in &pre {
                let v = c.qf_f * (rho_f - c.gw_f);
                if v > max_f {
                    max_f = v;
                }
            }
            let thresh = max_f * (1.0 - 1e-9);
            let mut best_n = 0u128;
            let mut best_d = 1u128;
            for c in &pre {
                let v = c.qf_f * (rho_f - c.gw_f);
                if v >= thresh {
                    let diff_n = rho_u
                        .checked_mul(c.gw_d)
                        .expect("rho*gw_d")
                        .checked_sub(c.gw_n)
                        .expect("diff_n");
                    let g1 = gcd_u128(c.qf_n, c.gw_d);
                    let g2 = gcd_u128(diff_n, c.qf_d);
                    let cn = (c.qf_n / g1).checked_mul(diff_n / g2).expect("cn");
                    let cd = (c.qf_d / g2).checked_mul(c.gw_d / g1).expect("cd");
                    if frac_gt_u128(cn, cd, best_n, best_d) {
                        best_n = cn;
                        best_d = cd;
                    }
                }
            }
            phi_by_k_rho[k][rho] = reduce_u128(best_n, best_d);
        }
    }

    // Lever 2B: exact `phiUpNWCubeQ` numerator `qn_num / (3 * M)` matching `CubeSharpCore.checkWithinNatWCubeSharp`
    let qn_num: u128 = if 5 * hp <= 3 * hq {
        (3 * (n as u128) + 2) * m_u
    } else {
        let m_ceil = find_t_ceil_w_cube(m_grid, 5 * hp - 3 * hq, 5 * hq * ((n - 1) as u128)) as u128;
        5 * m_u + ((n - 1) as u128) * (3 * m_u + 2 * m_ceil)
    };
    let qn_den: u128 = 3 * m_u;

    for j in 1..(n - 1) {
        let j_u = j as u128;
        for rho in 2..=(j + 1) {
            let rmin = rho.min(j) as u128;
            let rmin_n = (rho - 1).min(j) as u128;
            for k in 1..=n {
                if !(k + j + 2 <= n + rho || k + j >= n) {
                    continue;
                }
                let (cap_n, cap_d) = reduce_u128(qm_n * (k as u128) * rmin, qm_d);
                let rad = if k == n {
                    let (pn, pd) = reduce_u128(qn_num * rmin_n, qn_den);
                    if frac_gt_u128(pn, pd, cap_n, cap_d) { (cap_n, cap_d) } else { (pn, pd) }
                } else if rho == j + 1 {
                    let (qfn, qfd) = phi_jplus1_by_k[k];
                    let (pn, pd) = reduce_u128(qfn * j_u, qfd);
                    if frac_gt_u128(pn, pd, cap_n, cap_d) { (cap_n, cap_d) } else { (pn, pd) }
                } else {
                    let (pn, pd) = phi_by_k_rho[k][rho];
                    if frac_gt_u128(pn, pd, cap_n, cap_d) { (cap_n, cap_d) } else { (pn, pd) }
                };
                cache.insert((j, k, rho), rad);
            }
        }
    }
    cache
}

pub fn compute_slice_cube_sharp(
    n: usize,
    max_j: usize,
    rho_min: usize,
    m_grid: usize,
    w_lo: Q128,
    w_hi: Q128,
    shift_den: usize,
) -> Vec<RppRow> {
    let rad_cache = precompute_rpp_rad_w_cube_sharp(n, m_grid, w_lo, w_hi);
    let mut passing = Vec::new();
    let j_lim = max_j.min(n - 2);
    for j in 1..=j_lim {
        let a_max = shift_den * (n - j) - (shift_den + 1);
        let mut prev_best = a_max;
        for s in 0..j {
            let hi = a_max.min(prev_best);
            let mut best: Option<usize> = None;
            if rpp_all_ok_w_metric(Metric::Mix60_33, rho_min, n, j, s, hi, m_grid, shift_den, &rad_cache) {
                let mut b = hi;
                while b < a_max
                    && rpp_all_ok_w_metric(Metric::Mix60_33, rho_min, n, j, s, b + 1, m_grid, shift_den, &rad_cache)
                {
                    b += 1;
                }
                best = Some(b);
            } else if hi > 0 {
                let mut lo: usize = 0;
                let mut r: usize = hi - 1;
                while lo <= r {
                    let mid = lo + (r - lo) / 2;
                    if rpp_all_ok_w_metric(Metric::Mix60_33, rho_min, n, j, s, mid, m_grid, shift_den, &rad_cache) {
                        best = Some(mid);
                        lo = mid + 1;
                    } else if mid == 0 {
                        break;
                    } else {
                        r = mid - 1;
                    }
                }
            }
            if let Some(b) = best {
                passing.push((n, j, s, b));
                prev_best = b;
            }
        }
    }
    passing
}

/// Emit `section RppCubeSharpSlices ... end RppCubeSharpSlices` targeting `CubeSharpCore.rppPassTableFastWCubeSharpQ_sound`.
pub fn emit_rpp_wcube_sharp_slices_section(
    slices: &[(usize, Q128, Q128, Vec<RppRow>)],
    m_grid: usize,
    rho_min: usize,
    shift_den: usize,
) -> String {
    let mut out = Vec::new();
    out.push("/-! ## §2b  Pure-Kernel Sharp `W`-Sliced `R++` Tables (`rppPassTableFastWCubeSharpQ_sound`, `M = 2048, Q = 1024`) -/".to_string());
    out.push(String::new());
    out.push("section RppCubeSharpSlices".to_string());
    out.push(String::new());
    for (sidx, (n, w_lo, w_hi, rows)) in slices.iter().enumerate() {
        let lp = w_lo.num as u64;
        let lq = w_lo.den as u64;
        let hp = w_hi.num as u64;
        let hq = w_hi.den as u64;
        let wl_lit = rat_lit(*w_lo);
        let wh_lit = rat_lit(*w_hi);
        let tbl_name = format!("rppWCubeSharp_{}_s{}", n, sidx);
        let thm_name = format!("{}_pass", tbl_name);

        let mut by_j: BTreeMap<usize, Vec<RppRow>> = BTreeMap::new();
        for &row in rows {
            by_j.entry(row.1).or_default().push(row);
        }
        let mut chunk_names = Vec::new();
        let mut chunk_thms = Vec::new();
        for (cidx, (_j, jrows)) in by_j.into_iter().enumerate() {
            let cname = format!("{}_c{}", tbl_name, cidx);
            let cthm = format!("{}_pass", cname);
            chunk_names.push(cname.clone());
            chunk_thms.push(cthm.clone());
            let rstr: Vec<String> = jrows
                .iter()
                .map(|&(rn, j, s, a)| format!("({}, {}, {}, {})", rn, j, s, a))
                .collect();
            out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", cname));
            out.push(format!("  [{}]", rstr.join(", ")));
            out.push(String::new());
            out.push("set_option maxRecDepth 400000 in".to_string());
            out.push("set_option maxHeartbeats 1600000 in".to_string());
            out.push(format!("theorem {} :", cthm));
            out.push(format!(
                "    ∀ e ∈ {}, RppAllOKWCubeSharpQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
                cname, shift_den, rho_min, m_grid, wl_lit, wh_lit
            ));
            out.push(format!(
                "  have h := rppPassTableFastWCubeSharpQ_sound {} {} {} {} {} {} {} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
                shift_den, rho_min, m_grid, lp, lq, hp, hq, cname
            ));
            out.push(format!(
                "  rwa [show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num, show ((({} : ℕ) : ℚ) / (({} : ℕ) : ℚ)) = ({}) by norm_num] at h",
                lp, lq, wl_lit, hp, hq, wh_lit
            ));
            out.push(String::new());
        }
        out.push(format!("def {} : List (ℕ × ℕ × ℕ × ℕ) :=", tbl_name));
        out.push(format!("  [{}].flatten", chunk_names.join(", ")));
        out.push(String::new());
        out.push(format!("theorem {} :", thm_name));
        out.push(format!(
            "    ∀ e ∈ {}, RppAllOKWCubeSharpQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
            tbl_name, shift_den, rho_min, m_grid, wl_lit, wh_lit
        ));
        out.push("  intro e he".to_string());
        out.push(format!(
            "  simp only [{}, List.mem_flatten, List.mem_cons, List.not_mem_nil, or_false] at he",
            tbl_name
        ));
        out.push("  rcases he with ⟨l, hl, hel⟩".to_string());
        if chunk_thms.is_empty() {
            out.push("  cases hl".to_string());
        } else {
            let rfls = vec!["rfl"; chunk_thms.len()].join(" | ");
            out.push(format!("  rcases hl with {}", rfls));
            for cthm in &chunk_thms {
                out.push(format!("  · exact {} e hel", cthm));
            }
        }
        out.push(String::new());
    }
    out.push("end RppCubeSharpSlices".to_string());
    out.push(String::new());
    out.join("\n")
}
"""


def build_staged_w15_sharp_patch(
    deg2_by_n: Dict[int, List[Tuple[int, int, int]]],
    cone_by_n: Dict[int, List[Tuple[int, int, int]]],
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]],
    cushion: float,
    m_grid: int,
    shift_den: int,
) -> str:
    """Build Rust patch appended to `staged_lin.rs` for W15Sharp `k = 12..17` (`n = 11..16`)."""
    deg2_arms = []
    for n, entries in sorted(deg2_by_n.items()):
        ent_s = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in entries)
        deg2_arms.append(f"        {n} => vec![{ent_s}],")
    deg2_match_rs = "\n".join(deg2_arms)

    cone_arms = []
    for n, entries in sorted(cone_by_n.items()):
        ent_s = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in entries)
        cone_arms.append(f"        {n} => vec![{ent_s}],")
    cone_match_rs = "\n".join(cone_arms)

    calc_arms = []
    for n, rows in sorted(calc_by_n.items()):
        items = []
        for (tag, is_pos, bn, bd, cbn, cbd, cin, cid, lcert) in rows:
            ip = "true" if is_pos else "false"
            lcert_esc = lcert.replace("\\", "\\\\").replace('"', '\\"')
            items.append(
                f'            ("{tag}", {ip}, {bn}u64, {bd}u64, {cbn}u64, {cbd}u64, {cin}u64, {cid}u64, "{lcert_esc}"),'
            )
        calc_arms.append(f"        {n} => vec![\n" + "\n".join(items) + "\n        ],")
    calc_match_rs = "\n".join(calc_arms)

    return f"""
// ==============================================================================
// Campaign A Wave 15 Back-Port (`k = 12..17`, `n = 11..16`):
// `CubeSharpCore` (Lever 2A + 2B + 2C/D + 5C + Vor2D) + `RelationCapsSpecCone` + `GenumCapsDeg2Low`
// ==============================================================================

fn w15_deg2_caps_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{deg2_match_rs}
        _ => Vec::new(),
    }}
}}

fn w15_cone_caps_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{cone_match_rs}
        _ => Vec::new(),
    }}
}}

fn w15_calc_table(n: usize) -> Vec<(&'static str, bool, u64, u64, u64, u64, u64, u64, &'static str)> {{
    match n {{
{calc_match_rs}
        _ => panic!("w15_calc_table: unsupported n={{}}", n),
    }}
}}

fn w15_pmin_lists_for_n(n: usize) -> Vec<(String, u64)> {{
    match n {{
        11 => vec![("p_gt_12".into(), 13), ("B47".into(), 47), ("B137".into(), 137)],
        12 => vec![("p_gt_13".into(), 17), ("B157".into(), 157), ("B167".into(), 167)],
        13 => vec![("p_gt_14".into(), 17), ("B191".into(), 191)],
        14 => vec![("p_gt_15".into(), 17), ("p_ge_191".into(), 191), ("B211".into(), 211)],
        15 => vec![("p_gt_16".into(), 17), ("p_ge_181".into(), 181), ("p_ge_191".into(), 191)],
        16 => vec![("p_gt_17".into(), 19), ("p_ge_211".into(), 211), ("p_ge_257".into(), 257)],
        _ => panic!("w15_pmin_lists_for_n: unsupported n={{}}", n),
    }}
}}

fn w15_ranks_for_n(n: usize) -> Vec<usize> {{
    match n {{
        11 => vec![2, 3, 4, 5, 6, 7],
        12 => vec![3, 4, 5, 6, 7, 8],
        13 => vec![3, 4, 5, 6, 7, 8],
        14 => vec![4, 5, 6, 7, 8, 9],
        15 => vec![4, 5, 6, 7, 8, 9],
        16 => vec![4, 5, 6, 7, 8, 9],
        _ => panic!("w15_ranks_for_n: unsupported n={{}}", n),
    }}
}}

fn w15_max_j_for_n(n: usize) -> usize {{
    match n {{
        11 => 9,
        12 => 9,
        13 => 10,
        14 => 10,
        15 => 11,
        16 => 12,
        _ => panic!("w15_max_j_for_n: unsupported n={{}}", n),
    }}
}}

/// Sound cell-spec builder for `n ∈ 11..=16` (`k = 12..=17`):
/// - `n = 11`: pure Track `P` (zero `GenumCaps`), `min(dp_cell, g_full)`
/// - `n = 12..=14`: Track `G` (`min(dp_cell, scCapCone_n, genumCaps_n_deg2)`), zero Tier-B floor (`rieszDelta < 5.13`)
/// - `n = 15, 16`: Track `G` (`min(dp_cell, scCapCone_n, genumCaps_n_deg2)`) + pure-Euclidean `RelationRankTierB`
///   rank-4 clearance splits (`w = 1/2 <= 3/5 = 1/Q_max`: `q14`, `q29`, and `(4, 6)` `ex_list`).
fn build_cell_specs_w15(
    n: usize,
    dp_cells: &[(usize, usize, usize)],
    h_map: &BTreeMap<usize, BigRat>,
    cone_caps: &BTreeMap<(usize, usize), usize>,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
) -> Vec<CellSpec> {{
    let q14 = BigRat::from_i128(((n - 3) * (n - 3)) as i128, (4 * (n + 1) * (n + 1)) as i128);
    let q29 = BigRat::from_i128(
        4 * ((2 * n as i128 - 7) * (2 * n as i128 - 7)),
        (81 * (n + 1) * (n + 1)) as i128,
    );
    let mut out = Vec::new();
    for &(r, a_supp, dc_dp) in dp_cells {{
        let mut dc = dc_dp;
        if let Some(&sc) = cone_caps.get(&(r, a_supp)) {{
            dc = dc.min(sc);
        }}
        if let Some(gm) = gmap {{
            if let Some(&gcap) = gm.get(&(r, a_supp)) {{
                if gcap == 0 {{
                    continue;
                }}
                dc = dc.min(gcap);
            }}
        }}
        if dc == 0 {{
            continue;
        }}
        let h_r = h_map[&r].clone();
        if n <= 14 {{
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc,
                h_r,
                last_f_floor: BigRat::zero(),
            }});
            continue;
        }}
        // n == 15 or n == 16 (`rieszDelta > 5.13`, `w = 1/2 <= 3/5 = 1/Q_max`)
        if r == 4 && a_supp >= 8 && dc <= 175 * (a_supp - 5) {{
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc,
                h_r: h_r.clone(),
                last_f_floor: q14.clone(),
            }});
            if n == 15 && a_supp == 8 {{
                out.push(CellSpec {{
                    r,
                    a_supp,
                    d_cell: dc.min(285),
                    h_r,
                    last_f_floor: q29.clone(),
                }});
            }}
            continue;
        }}
        if r == 4 && a_supp == 6 {{
            let dcap = if n == 15 {{ 225 }} else {{ 133 }};
            let dc_eff = dc.min(dcap);
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc_eff,
                h_r: h_r.clone(),
                last_f_floor: q14.clone(),
            }});
            let ex_list: &[(usize, i128)] = if n == 15 {{
                &[
                    (48, 696),
                    (64, 1680),
                    (72, 1149),
                    (120, 1462),
                    (147, 1093),
                    (174, 1276),
                    (193, 1258),
                    (225, 1258),
                ]
            }} else {{
                &[
                    (48, 735),
                    (64, 1734),
                    (72, 1207),
                    (120, 1507),
                ]
            }};
            for &(dex, cnum) in ex_list {{
                if dex <= dc_eff {{
                    out.push(CellSpec {{
                        r,
                        a_supp,
                        d_cell: dex,
                        h_r: h_r.clone(),
                        last_f_floor: BigRat::from_i128(cnum, 10000),
                    }});
                }}
            }}
            continue;
        }}
        if r == 4 && a_supp == 7 {{
            let dcap = if n == 15 {{ 225 }} else {{ 171 }};
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc.min(dcap),
                h_r: h_r.clone(),
                last_f_floor: q14.clone(),
            }});
            out.push(CellSpec {{
                r,
                a_supp,
                d_cell: dc.min(126),
                h_r,
                last_f_floor: q29.clone(),
            }});
            continue;
        }}
        out.push(CellSpec {{
            r,
            a_supp,
            d_cell: dc,
            h_r,
            last_f_floor: BigRat::zero(),
        }});
    }}
    out
}}

// --- Lever 5C: Exact BigRat & Float Mirrors of `CubeSharpCore.rankPrefPowN_W` ---

fn q_cube_of_w_up_rat(m_grid: usize, w_target: &BigRat) -> BigRat {{
    if m_grid == 0 {{
        return BigRat::from_i128(5, 3);
    }}
    if !w_target.is_pos() {{
        return BigRat::one();
    }}
    let wn = w_target.num.to_u128().expect("w_target num fits u128");
    let wd = w_target.den.to_u128().expect("w_target den fits u128");
    let m = crate::rpp_w::find_t_ceil_w_cube(m_grid, wn, wd);
    BigRat::from_i128((3 * m_grid + 2 * m) as i128, (3 * m_grid) as i128)
}}

fn q_prod_nok0_cap_w_rat(m_grid: usize, w_hi: &BigRat, s: usize) -> BigRat {{
    if s == 0 {{
        return BigRat::one();
    }}
    let w_max = BigRat::from_i128(3, 5);
    let diff = w_hi.sub(&w_max);
    let w_avg = if !diff.is_pos() {{
        BigRat::zero()
    }} else {{
        let raw = diff.div(&BigRat::from_int(s as i128));
        if raw > w_max {{ w_max }} else {{ raw }}
    }};
    q_cube_of_w_up_rat(m_grid, &w_avg).pow(s as u32)
}}

fn q_prod_cap_w_rat(m_grid: usize, w_hi: &BigRat, r: usize) -> BigRat {{
    if r == 0 {{
        BigRat::one()
    }} else if r == 1 {{
        BigRat::from_i128(5, 3)
    }} else {{
        BigRat::from_i128(5, 3).mul(&q_prod_nok0_cap_w_rat(m_grid, w_hi, r - 1))
    }}
}}

fn rank_pref_pow_n_w_rat(
    n: usize,
    k: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    mn: &BigRat,
    is_sharp: bool,
    r: usize,
    lam: &BigRat,
) -> BigRat {{
    let e = n - k;
    let q_max = BigRat::from_i128(5, 3);
    let lam_n = lam.pow(n as u32);
    let e_rat = BigRat::from_int(e as i128);
    let am = if r == 0 {{
        lam_n.div(&q_max.pow((n - 1) as u32).mul(&e_rat.pow(n as u32)))
    }} else {{
        lam_n.mul(&q_prod_cap_w_rat(m_grid, w_hi, r)).div(&e_rat.pow(n as u32))
    }};
    if !is_sharp {{
        return am;
    }}
    let inv_wlo_e = BigRat::one().div(w_lo).pow(e as u32);
    let sh = if r == 0 {{
        lam_n
            .mul(&inv_wlo_e)
            .mul(&BigRat::from_i128(3, 5).pow(n as u32))
            .mul(&mn.pow((e - 1) as u32))
            .div(&e_rat.pow(k as u32))
    }} else {{
        let a = r.min(e);
        lam_n
            .mul(&inv_wlo_e)
            .mul(&q_prod_nok0_cap_w_rat(m_grid, w_hi, r - a))
            .mul(&mn.pow((e - a) as u32))
            .div(&e_rat.pow(k as u32))
    }};
    if sh < am {{ sh }} else {{ am }}
}}

fn max_cell_pref_pow_n_w_rat(
    n: usize,
    k: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    mn: &BigRat,
    is_sharp: bool,
    lam_list: &[(usize, BigRat)],
) -> BigRat {{
    let mut best = BigRat::zero();
    for (r, lam) in lam_list {{
        let v = rank_pref_pow_n_w_rat(n, k, m_grid, w_lo, w_hi, mn, is_sharp, *r, lam);
        if v > best {{
            best = v;
        }}
    }}
    best
}}

fn max_cell_log_pref_pow_n_w_float(
    n: usize,
    k: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    m_val_f: f64,
    is_sharp: bool,
    log_lam_map: &BTreeMap<usize, f64>,
) -> f64 {{
    let e = n - k;
    let log_e = (e as f64).ln();
    let log_m = m_val_f.ln();
    let log_wlo = w_lo.to_f64().ln();
    let log_q = (5.0f64 / 3.0).ln();
    let mut best = -1e18f64;
    for (&r, &ll) in log_lam_map {{
        let am = if r == 0 {{
            (n as f64) * ll - ((n - 1) as f64) * log_q - (n as f64) * log_e
        }} else {{
            let lqc = q_prod_cap_w_rat(m_grid, w_hi, r).log_abs_f64();
            (n as f64) * ll + lqc - (n as f64) * log_e
        }};
        let val = if !is_sharp {{
            am
        }} else {{
            let sh = if r == 0 {{
                (n as f64) * ll - (e as f64) * log_wlo - (n as f64) * log_q + ((e - 1) as f64) * log_m - (k as f64) * log_e
            }} else {{
                let a = r.min(e);
                let lqn = q_prod_nok0_cap_w_rat(m_grid, w_hi, r - a).log_abs_f64();
                (n as f64) * ll - (e as f64) * log_wlo + lqn + ((e - a) as f64) * log_m - (k as f64) * log_e
            }};
            sh.min(am)
        }};
        if val > best {{
            best = val;
        }}
    }}
    best
}}

fn verify_dmax_witness_cube_sharp(
    n: usize,
    j: usize,
    k: usize,
    dmax: u64,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    mn: &BigRat,
    f_q: &BigRat,
    eta_sq: &BigRat,
    lam_list: &[(usize, BigRat)],
    b_tgt: &BigRat,
    u_cert: &(u32, u32, BigRat),
) -> bool {{
    let q_max = BigRat::from_i128(5, 3);
    if !(1 <= j && 1 <= k && k < n && 1 <= dmax && m_grid > 0 && f_q.is_pos() && eta_sq.is_pos() && mn.is_pos()) {{
        return false;
    }}
    if *w_lo < BigRat::from_i128(3, 5) || *w_lo > *w_hi {{
        return false;
    }}
    if mn.mul(&q_max) > BigRat::one() || lam_list.is_empty() {{
        return false;
    }}
    let th2 = q_max
        .pow(j as u32)
        .mul(&f_q.div(&BigRat::from_int(j as i128)).pow(j as u32))
        .div(eta_sq);
    let dmax_sq = BigRat::from_int((dmax as i128) * (dmax as i128));
    let d2th2 = dmax_sq.mul(&th2);
    if d2th2 >= BigRat::one() {{
        return false;
    }}
    let sharp_thresh = BigRat::from_int(3).div(&BigRat::from_int(5).mul(w_hi));
    let is_sharp = d2th2 < sharp_thresh;
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&d2th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&d2th2)));
    let pref = max_cell_pref_pow_n_w_rat(n, k, m_grid, w_lo, w_hi, mn, is_sharp, lam_list);
    if !pref.is_pos() || !inner.is_pos() {{
        return false;
    }}
    let x_u = pref.mul(&inner.pow(k as u32));
    check_rat_log_cert(1, &x_u, b_tgt, u_cert)
}}

fn try_build_dmax_witness_cube_sharp(
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    dmax: u64,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    mn: &BigRat,
    lam_list: &[(usize, BigRat)],
    b_tgt: &BigRat,
) -> Option<LinDmaxWitness> {{
    let q_max = BigRat::from_i128(5, 3);
    let f_q = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
    let eta_sq = BigRat::one();
    let th2 = q_max
        .pow(j as u32)
        .mul(&f_q.div(&BigRat::from_int(j as i128)).pow(j as u32));
    let d2th2 = BigRat::from_int((dmax as i128) * (dmax as i128)).mul(&th2);
    if d2th2 >= BigRat::one() {{
        return None;
    }}
    let sharp_thresh = BigRat::from_int(3).div(&BigRat::from_int(5).mul(w_hi));
    let is_sharp = d2th2 < sharp_thresh;
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&d2th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&d2th2)));
    let pref = max_cell_pref_pow_n_w_rat(n, k, m_grid, w_lo, w_hi, mn, is_sharp, lam_list);
    if !inner.is_pos() || !pref.is_pos() {{
        return None;
    }}
    let x_u = pref.mul(&inner.pow(k as u32));
    if 0.5 * x_u.log_abs_f64() >= b_tgt.to_f64() {{
        return None;
    }}
    let (b_prime, u_cert) = build_rat_log_cert_big(1, &x_u, 22, 2048);
    if b_prime > *b_tgt {{
        return None;
    }}
    assert!(verify_dmax_witness_cube_sharp(
        n, j, k, dmax, m_grid, w_lo, w_hi, mn, &f_q, &eta_sq, lam_list, b_tgt, &u_cert
    ));
    Some(LinDmaxWitness {{
        j,
        k,
        a,
        dmax,
        f_q,
        eta_sq,
        u_cert,
    }})
}}

fn verify_pd_witness_cube_sharp(
    n: usize,
    j: usize,
    k: usize,
    a: usize,
    shift_den: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    b0: &BigRat,
    mn: &BigRat,
    lam_list: &[(usize, BigRat)],
    n_q: &BigUint,
    facs: &[(u64, u32)],
    g_p: &BigRat,
    u_cert: &(u32, u32, BigRat),
    pd_cert: &(u32, u32, u64, u64),
) -> bool {{
    let q_max = BigRat::from_i128(5, 3);
    if !(g_p.is_pos() && mn.is_pos() && m_grid > 0 && mn.mul(&q_max) <= BigRat::one() && j >= 1 && k >= 2 && k < n) {{
        return false;
    }}
    if *w_lo < BigRat::from_i128(3, 5) || *w_lo > *w_hi {{
        return false;
    }}
    let fj = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
    if !fj.is_pos() {{
        return false;
    }}
    let th2 = q_max
        .pow(j as u32)
        .mul(&fj.div(&BigRat::from_int(j as i128)).pow(j as u32));
    let gp2_th2 = g_p.mul(g_p).mul(&th2);
    if gp2_th2 >= BigRat::one() {{
        return false;
    }}
    let sharp_thresh = BigRat::from_int(3).div(&BigRat::from_int(5).mul(w_hi));
    let is_sharp = gp2_th2 < sharp_thresh;
    let inner = BigRat::from_int((n - k) as i128)
        .mul(&gp2_th2)
        .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&gp2_th2)));
    let pref = max_cell_pref_pow_n_w_rat(n, k, m_grid, w_lo, w_hi, mn, is_sharp, lam_list);
    if !pref.is_pos() || !inner.is_pos() {{
        return false;
    }}
    let x_u = pref.mul(&inner.pow(k as u32));
    if !check_rat_log_cert(1, &x_u, b0, u_cert) {{
        return false;
    }}
    let (m_pd, k_pd, c_pd, d_pd) = *pd_cert;
    if d_pd == 0 {{
        return false;
    }}
    let b0_rhs = BigRat::from_int(m_pd as i128)
        .sub(&BigRat::from_i128((k_pd as i128) * (c_pd as i128), d_pd as i128));
    if *b0 > b0_rhs {{
        return false;
    }}
    let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
    if n_eff.is_zero() {{
        return false;
    }}
    let lhs = BigUint::from_u64(EH_NUM_RED)
        .pow(m_pd)
        .mul(&BigUint::from_u64(d_pd).pow(k_pd))
        .mul(&g_p.den.pow((k - 1) as u32));
    let rhs = n_eff
        .mul(&g_p.num.pow((k - 1) as u32))
        .mul(&BigUint::from_u64(EH_DEN_RED).pow(m_pd))
        .mul(&BigUint::from_u64(c_pd + d_pd).pow(k_pd));
    lhs < rhs
}}

fn build_pd_witnesses_cube_sharp(
    n: usize,
    max_j: usize,
    shift_den: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    a_prev_full: &[usize],
    a_next_full: &[usize],
    b0_rat: &BigRat,
    lam_list: &[(usize, BigRat)],
    primes: &[u64],
    facs: &[(u64, u32)],
    mn_rat: &BigRat,
    skip_jk: &[(usize, usize)],
) -> Vec<LinPdWitness> {{
    let q_max_q = Q128::new(5, 3);
    let q_max_b = BigRat::from_i128(5, 3);
    let mut n_q = BigUint::one();
    for &p in primes {{
        n_q = n_q.mul_u64(p);
    }}
    let b0_f = b0_rat.to_f64();
    let m_val_f = mn_rat.to_f64();
    let log_lam_map: BTreeMap<usize, f64> = lam_list
        .iter()
        .map(|(r, q)| (*r, q.log_abs_f64()))
        .collect();
    let sharp_thresh_b = BigRat::from_int(3).div(&BigRat::from_int(5).mul(w_hi));
    let sharp_thresh_f = sharp_thresh_b.to_f64();
    let mut pref_cache: HashMap<(usize, bool), BigRat> = HashMap::new();
    for k in 2..n {{
        pref_cache.insert(
            (k, false),
            max_cell_pref_pow_n_w_rat(n, k, m_grid, w_lo, w_hi, mn_rat, false, lam_list),
        );
        pref_cache.insert(
            (k, true),
            max_cell_pref_pow_n_w_rat(n, k, m_grid, w_lo, w_hi, mn_rat, true, lam_list),
        );
    }}
    let mut witnesses = Vec::new();
    for j in 1..=max_j {{
        let a = a_next_full[j - 1];
        if a <= a_prev_full[j - 1] {{
            continue;
        }}
        let fq = q_to_big(flag_fdelta_q_with(n, j, a, shift_den));
        let th2 = q_max_b
            .pow(j as u32)
            .mul(&fq.div(&BigRat::from_int(j as i128)).pow(j as u32));
        let th2_f = th2.to_f64();
        for k in 2..=(n - j) {{
            if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) || skip_jk.contains(&(j, k)) {{
                continue;
            }}
            let n_eff = n_q.mul(&pdd_bonus_list(facs, k as u32));
            let log_neff = n_eff.log_f64();
            let g_min = ((b0_f - log_neff) / ((k - 1) as f64)).exp();

            let gmax_for = |is_sh: bool| -> f64 {{
                let log_pref = max_cell_log_pref_pow_n_w_float(
                    n, k, m_grid, w_lo, w_hi, m_val_f, is_sh, &log_lam_map,
                );
                let log_e = (2.0 * b0_f - log_pref) / (k as f64);
                let rho_cap = if is_sh {{ 0.9999 * sharp_thresh_f.min(0.9999) }} else {{ 0.999999 }};
                let rho = if log_e > 400.0 {{
                    rho_cap
                }} else {{
                    let e = log_e.exp();
                    let base = (k as f64) * e / ((n - k) as f64 + (k as f64) * e);
                    if is_sh {{ base.min(rho_cap) }} else {{ base }}
                }};
                (rho / th2_f).sqrt()
            }};
            let g_max_am = gmax_for(false);
            let g_max_sh = gmax_for(true);
            let (g_win_lo, g_win_hi) = if g_min < g_max_sh {{
                (g_min, g_max_sh)
            }} else {{
                (g_min.max((sharp_thresh_f / th2_f).sqrt()), g_max_am)
            }};
            assert!(
                g_win_lo < g_win_hi,
                "W-coupled PDD window empty at (n={{}}, j={{}}, k={{}}, a={{}}): G_min={{}}, sh={{}}, am={{}}",
                n, j, k, a, g_min, g_max_sh, g_max_am
            );
            let mut solved = None;
            for &(f_lo, f_hi) in &[
                (0.15f64, 0.85f64),
                (0.50f64, 0.92f64),
                (0.75f64, 0.98f64),
            ] {{
                let g_lo_f = g_win_lo + f_lo * (g_win_hi - g_win_lo);
                let g_hi_f = g_win_lo + f_hi * (g_win_hi - g_win_lo);
                let scale: i128 = if g_hi_f - g_lo_f > 5e-4 {{
                    10000
                }} else if g_hi_f - g_lo_f > 1e-6 {{
                    1_000_000
                }} else {{
                    1_000_000_000
                }};
                let lo_q = BigRat::from_i128((g_lo_f * scale as f64).ceil() as i128, scale);
                let hi_q = BigRat::from_i128((g_hi_f * scale as f64).floor() as i128, scale);
                let cand_gp = BigRat::simplest_in_interval(&lo_q, &hi_q);

                let gp2_th2 = cand_gp.mul(&cand_gp).mul(&th2);
                if gp2_th2 >= BigRat::one() {{
                    continue;
                }}
                let is_sharp = gp2_th2 < sharp_thresh_b;
                let inner = BigRat::from_int((n - k) as i128)
                    .mul(&gp2_th2)
                    .div(&BigRat::from_int(k as i128).mul(&BigRat::one().sub(&gp2_th2)));
                let x_u = pref_cache[&(k, is_sharp)].mul(&inner.pow(k as u32));
                let (bu_prime, cand_u_cert) = build_rat_log_cert_big(1, &x_u, 22, 2048);
                if bu_prime > *b0_rat {{
                    continue;
                }}

                let mut m_pd_bu = b0_rat.floor_nonneg();
                if BigRat::from_big(false, m_pd_bu.clone(), BigUint::one()) < *b0_rat {{
                    m_pd_bu.add_u64_assign(1);
                }}
                let m_pd = m_pd_bu.to_u64().unwrap() as u32;
                let m_pd_rat = BigRat::from_int(m_pd as i128);
                let gp_pow_num = cand_gp.num.pow((k - 1) as u32);
                let gp_pow_den = cand_gp.den.pow((k - 1) as u32);
                let eh_num_m = BigUint::from_u64(EH_NUM_RED).pow(m_pd);
                let eh_den_m = BigUint::from_u64(EH_DEN_RED).pow(m_pd);
                let lhs_base = eh_num_m.mul(&gp_pow_den);
                let rhs_base = n_eff.mul(&gp_pow_num).mul(&eh_den_m);

                let cand_pd_cert = if m_pd_rat == *b0_rat {{
                    Some((m_pd, 0, 0, 1))
                }} else {{
                    let m_minus_b0 = m_pd_rat.sub(b0_rat);
                    let mut found: Option<(u32, u32, u64, u64)> = None;
                    'k_loop: for &k_pd in &[1u32, 4, 16, 64, 256, 1024, 4096, 16384] {{
                        let tgt = m_minus_b0.div(&BigRat::from_int(k_pd as i128));
                        let t_den = tgt.den.to_u64().unwrap_or(1);
                        let mut dens = vec![100u64, 1000, 10000, 100_000, 1_000_000];
                        if !dens.contains(&t_den) && t_den <= 10_000_000 {{
                            dens.push(t_den);
                        }}
                        for d_pd in dens {{
                            let c_pd_bu = tgt.num.mul_u64(d_pd).div_rem(&tgt.den).0;
                            let Some(c_pd) = c_pd_bu.to_u64() else {{
                                continue;
                            }};
                            let lhs = lhs_base.mul(&BigUint::from_u64(d_pd).pow(k_pd));
                            let rhs = rhs_base.mul(&BigUint::from_u64(c_pd + d_pd).pow(k_pd));
                            if lhs < rhs {{
                                found = Some((m_pd, k_pd, c_pd, d_pd));
                                break 'k_loop;
                            }}
                        }}
                    }}
                    found
                }};
                if let Some(pc) = cand_pd_cert {{
                    solved = Some((cand_gp, cand_u_cert, pc));
                    break;
                }}
            }}
            let (g_p, u_cert, pd_cert) = solved
                .unwrap_or_else(|| panic!("W-coupled PD cert failed at (n={{}}, j={{}}, k={{}})", n, j, k));
            witnesses.push(LinPdWitness {{
                j,
                k,
                a,
                g_p,
                u_cert,
                pd_cert,
            }});
        }}
    }}
    witnesses
}}

fn step_shifts_pdd_cube_sharp(
    n: usize,
    max_j: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    a_prev_full: &[usize],
    a_cap_full: &[usize],
    shift_den: usize,
    b0_f: f64,
    dmax_tgt_f: f64,
    pd_tgt_f: f64,
    allow_pd: bool,
    pdd_logs: &[f64],
    m_f: f64,
    log_lam_map: &BTreeMap<usize, f64>,
    dmax_tab: &[u64],
) -> Vec<usize> {{
    let q_max_q = Q128::new(5, 3);
    let q_max_f = 5.0f64 / 3.0;
    let sharp_thresh_f = 3.0f64 / (5.0 * w_hi.to_f64());
    let mut a_next = a_prev_full.to_vec();
    for j in 1..=max_j {{
        let a_start = a_prev_full[j - 1];
        let a_hi = a_cap_full[j - 1];
        let mut best_a = a_start;
        if a_start < a_hi {{
            let check_a = |a: usize| -> bool {{
                let fq = flag_fdelta_q_with(n, j, a, shift_den);
                let f = fq.num as f64 / fq.den as f64;
                let th2 = q_max_f.powi(j as i32) * (f / j as f64).powi(j as i32);
                for k in 2..=(n - j) {{
                    if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {{
                        continue;
                    }}
                    let e = n - k;
                    if e < dmax_tab.len() {{
                        let dm_f = dmax_tab[e] as f64;
                        let d2th2 = dm_f * dm_f * th2;
                        if d2th2 < 1.0 {{
                            let inner = (n - k) as f64 * d2th2 / (k as f64 * (1.0 - d2th2));
                            let is_sh = d2th2 < sharp_thresh_f;
                            let lp = max_cell_log_pref_pow_n_w_float(
                                n, k, m_grid, w_lo, w_hi, m_f, is_sh, log_lam_map,
                            );
                            if 0.5 * (lp + (k as f64) * inner.ln()) < dmax_tgt_f - 0.12 {{
                                continue;
                            }}
                        }}
                    }}
                    if !allow_pd {{
                        return false;
                    }}
                    let lp_am = max_cell_log_pref_pow_n_w_float(
                        n, k, m_grid, w_lo, w_hi, m_f, false, log_lam_map,
                    );
                    let le_am = (2.0 * b0_f - lp_am) / (k as f64);
                    let g_am = if le_am > 400.0 {{
                        (0.999999 / th2).sqrt()
                    }} else {{
                        let ea = le_am.exp();
                        (((k as f64) * ea / ((n - k) as f64 + (k as f64) * ea)) / th2).sqrt()
                    }};
                    let req_am = b0_f - ((k - 1) as f64) * g_am.ln() + pdd_logs[k];

                    let lp_sh = max_cell_log_pref_pow_n_w_float(
                        n, k, m_grid, w_lo, w_hi, m_f, true, log_lam_map,
                    );
                    let le_sh = (2.0 * b0_f - lp_sh) / (k as f64);
                    let rho_cap = 0.9999 * sharp_thresh_f.min(0.9999);
                    let rho_sh = if le_sh > 400.0 {{
                        rho_cap
                    }} else {{
                        let es = le_sh.exp();
                        rho_cap.min((k as f64) * es / ((n - k) as f64 + (k as f64) * es))
                    }};
                    let g_sh = (rho_sh / th2).sqrt();
                    let req_sh = b0_f - ((k - 1) as f64) * g_sh.ln() + pdd_logs[k];
                    if req_am.min(req_sh) > pd_tgt_f - 0.12 {{
                        return false;
                    }}
                }}
                true
            }};
            if check_a(a_hi) {{
                best_a = a_hi;
            }} else {{
                let mut lo = a_start + 1;
                let mut hi = a_hi - 1;
                while lo <= hi {{
                    let mid = lo + (hi - lo) / 2;
                    if check_a(mid) {{
                        best_a = mid;
                        lo = mid + 1;
                    }} else {{
                        if mid == 0 {{
                            break;
                        }}
                        hi = mid - 1;
                    }}
                }}
            }}
        }}
        a_next[j - 1] = best_a;
    }}
    a_next
}}

fn solve_interval_pb_pd_cube_sharp(
    n: usize,
    max_j: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    cells_f: &[CellFloatLin],
    a_cap_sub: &[usize],
    shift_den: usize,
    b_tgt_f: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    m_f: f64,
    dmax_tab: &[u64],
    eh: &EvalHelpersLin,
) -> (bool, f64, f64, Vec<Vec<usize>>, Vec<Vec<usize>>) {{
    let mut a_cap_full = vec![0usize; n - 1];
    a_cap_full[..a_cap_sub.len()].copy_from_slice(a_cap_sub);
    let a_zero = vec![0usize; n - 1];
    let (b0_f, _, _) = eval_cells_float_lin(n, cells_f, &a_zero, shift_den, eh, true);

    let run_pb = |b_pb_try: f64| -> (bool, Vec<Vec<usize>>) {{
        let mut a = a_zero.clone();
        let mut chain = vec![a.clone()];
        for _ in 0..8 {{
            let (bsc, _, llm) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
            if bsc <= b_pb_try - 0.05 {{
                return (true, chain);
            }}
            let a_nxt = step_shifts_pdd_cube_sharp(
                n, max_j, m_grid, w_lo, w_hi, &a, &a_cap_full, shift_den, bsc, b_pb_try, b_pb_try,
                false, pdd_logs, m_f, &llm, dmax_tab,
            );
            if a_nxt == a {{
                break;
            }}
            a = a_nxt;
            chain.push(a.clone());
        }}
        let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
        (bfin <= b_pb_try - 0.05, chain)
    }};

    let mut lo = b_tgt_f;
    let mut hi = b0_f + 2.0;
    let mut best_pb: Option<(f64, Vec<Vec<usize>>)> = None;
    for _ in 0..16 {{
        let mid = 0.5 * (lo + hi);
        let (ok, ch) = run_pb(mid);
        if ok {{
            best_pb = Some((mid, ch));
            hi = mid;
        }} else {{
            lo = mid;
        }}
    }}
    let (b_pb, pb_chain) = match best_pb {{
        Some(v) => v,
        None => return (false, b0_f, b0_f, vec![], vec![]),
    }};
    let mut a = pb_chain.last().unwrap().clone();
    let mut pd_chain = vec![a.clone()];
    let mut b_prior = b_pb;
    for _ in 0..14 {{
        let (bsc, _, llm) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
        if bsc < b_prior {{
            b_prior = bsc;
        }}
        if bsc <= b_tgt_f {{
            return (true, bsc, b_pb, pb_chain, pd_chain);
        }}
        let a_nxt = step_shifts_pdd_cube_sharp(
            n, max_j, m_grid, w_lo, w_hi, &a, &a_cap_full, shift_den, b_prior, b_tgt_f, pd_tgt_f,
            true, pdd_logs, m_f, &llm, dmax_tab,
        );
        if a_nxt == a {{
            break;
        }}
        a = a_nxt;
        pd_chain.push(a.clone());
    }}
    let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
    (bfin <= b_tgt_f, bfin, b_pb, pb_chain, pd_chain)
}}

fn solve_interval_ladder_cube_sharp(
    n: usize,
    max_j: usize,
    m_grid: usize,
    w_lo: &BigRat,
    w_hi: &BigRat,
    cells_f: &[CellFloatLin],
    a_cap_sub: &[usize],
    shift_den: usize,
    b_tgt_f: f64,
    pd_tgt_f: f64,
    pdd_logs: &[f64],
    m_f: f64,
    dmax_tab: &[u64],
    eh: &EvalHelpersLin,
) -> (bool, f64, Vec<(f64, Vec<Vec<usize>>)>) {{
    let mut a_cap_full = vec![0usize; n - 1];
    a_cap_full[..a_cap_sub.len()].copy_from_slice(a_cap_sub);
    let a_zero = vec![0usize; n - 1];
    let (b0_f, _, _) = eval_cells_float_lin(n, cells_f, &a_zero, shift_den, eh, true);

    let run_round = |b_prior_in: f64, dmax_tgt: f64| -> (bool, f64, Vec<Vec<usize>>) {{
        let mut a = a_zero.clone();
        let mut chain = vec![a.clone()];
        let mut b_prior = b_prior_in;
        for _ in 0..14 {{
            let (bsc, _, llm) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
            if bsc < b_prior {{
                b_prior = bsc;
            }}
            if bsc <= dmax_tgt {{
                return (true, bsc, chain);
            }}
            let a_nxt = step_shifts_pdd_cube_sharp(
                n, max_j, m_grid, w_lo, w_hi, &a, &a_cap_full, shift_den, b_prior, dmax_tgt,
                pd_tgt_f, true, pdd_logs, m_f, &llm, dmax_tab,
            );
            if a_nxt == a {{
                break;
            }}
            a = a_nxt;
            chain.push(a.clone());
        }}
        let (bfin, _, _) = eval_cells_float_lin(n, cells_f, &a, shift_den, eh, true);
        (bfin <= dmax_tgt, bfin, chain)
    }};

    let mut rounds: Vec<(f64, Vec<Vec<usize>>)> = Vec::new();
    let mut b_prior_in = b0_f + 0.01;
    for _ in 0..8 {{
        let (ok_fin, b_fin, chain_fin) = run_round(b_prior_in, b_tgt_f);
        if ok_fin {{
            rounds.push((b_tgt_f, chain_fin));
            return (true, b_fin, rounds);
        }}
        let b_next = b_fin + 0.15;
        if b_next >= b_prior_in - 0.05 {{
            return (false, b_fin, rounds);
        }}
        let (ok_nxt, _, chain_nxt) = run_round(b_prior_in, b_next);
        if !ok_nxt {{
            return (false, b_prior_in, rounds);
        }}
        rounds.push((b_next, chain_nxt));
        b_prior_in = b_next;
    }}
    (false, b_prior_in, rounds)
}}

fn solve_track_div_w15_sharp(
    n: usize,
    max_j: usize,
    ranks: &[usize],
    shift_den: usize,
    m_grid: usize,
    track_name: &str,
    gmap: Option<&BTreeMap<(usize, usize), usize>>,
    div_label: &str,
    d_val: u128,
    base_ints: &[(Q128, Q128)],
    calc_grids: &[GridDataTwoSided],
    dp_cells: &[(usize, usize, usize)],
    cone_caps: &BTreeMap<(usize, usize), usize>,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    rpp_cache: &Mutex<HashMap<(Q128, Q128), Vec<usize>>>,
    schur_cache: &Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>>,
    workers: usize,
) -> (LinTrackDivResult, (usize, usize)) {{
    let metric = Metric::Mix60_33;
    let facs = factorize_d(d_val);
    assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
    let eh = EvalHelpersLin::new(n);
    let m_f = mn_rat.to_f64();
    let d_big = BigUint::from_u128(d_val);
    let q_max_q = Q128::new(5, 3);

    let mut pdd_logs = vec![0.0f64; n + 1];
    for k in 2..=n {{
        let bon = pdd_bonus_list(&facs, k as u32);
        pdd_logs[k] = (d_val as f64).ln() - bon.log_f64();
    }}

    let get_rpp = |wl: Q128, wh: Q128| -> Vec<usize> {{
        {{
            let guard = rpp_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {{
                return v.clone();
            }}
        }}
        let rows = crate::rpp_w::compute_slice_cube_sharp(n, max_j, 2, m_grid, wl, wh, shift_den);
        let avec = rpp_avec_from_rows(n, max_j, &rows);
        rpp_cache.lock().unwrap().insert((wl, wh), avec.clone());
        avec
    }};

    let get_schur = |wl: Q128, wh: Q128| -> Vec<SchurWTwoSidedEntry> {{
        {{
            let guard = schur_cache.lock().unwrap();
            if let Some(v) = guard.get(&(wl, wh)) {{
                return v.clone();
            }}
        }}
        let ents: Vec<SchurWTwoSidedEntry> = ranks
            .iter()
            .map(|&r| solve_two_sided_best(metric, n, r, wl, wh, calc_grids))
            .collect();
        schur_cache.lock().unwrap().insert((wl, wh), ents.clone());
        ents
    }};

    let make_cf = |wl: Q128, wh: Q128| -> (Vec<SchurWTwoSidedEntry>, Vec<CellSpec>, Vec<CellFloatLin>) {{
        let ents = get_schur(wl, wh);
        let h_map: BTreeMap<usize, BigRat> = ents.iter().map(|e| (e.r, e.h_val.clone())).collect();
        let specs = build_cell_specs_w15(n, dp_cells, &h_map, cone_caps, gmap);
        let cf: Vec<CellFloatLin> = specs
            .iter()
            .map(|s| CellFloatLin {{
                r: s.r,
                a_supp: s.a_supp,
                d_cell: s.d_cell,
                h_f: s.h_r.to_f64(),
                floor_f: s.last_f_floor.to_f64(),
            }})
            .collect();
        (ents, specs, cf)
    }};

    let mut b_rppw_only_f = -1e9f64;
    let mut binding_cell = (0usize, 0usize);
    let mut fine_data: Vec<(Q128, Q128, Vec<usize>, Vec<CellFloatLin>)> = Vec::with_capacity(base_ints.len());
    for &(wl, wh) in base_ints {{
        let a_cap = get_rpp(wl, wh);
        let (_, _, cf) = make_cf(wl, wh);
        let (b, arg, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, true);
        if b > b_rppw_only_f {{
            b_rppw_only_f = b;
            binding_cell = arg;
        }}
        fine_data.push((wl, wh, a_cap, cf));
    }}

    let pmin_list = w15_pmin_lists_for_n(n);

    let solve_iv = |wl: Q128,
                    wh: Q128,
                    cf: &[CellFloatLin],
                    a_cap: &[usize],
                    btgt: f64,
                    pdtgt: f64|
     -> (bool, f64, Vec<(f64, bool, Vec<Vec<usize>>)>) {{
        let wlo_b = BigRat::from_i128(wl.num, wl.den);
        let whi_b = BigRat::from_i128(wh.num, wh.den);
        let (ok1, bf1, b_pb, pb_ch, pd_ch) = solve_interval_pb_pd_cube_sharp(
            n, max_j, m_grid, &wlo_b, &whi_b, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f,
            dmax_tab, &eh,
        );
        if ok1 {{
            return (true, bf1, vec![(b_pb, true, pb_ch), (btgt, false, pd_ch)]);
        }}
        let (ok2, bf2, ladder) = solve_interval_ladder_cube_sharp(
            n, max_j, m_grid, &wlo_b, &whi_b, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f,
            dmax_tab, &eh,
        );
        let mapped = ladder.into_iter().map(|(bm, ch)| (bm, false, ch)).collect();
        (ok2, bf2, mapped)
    }};

    let all_close_fine = |btgt: f64, pdtgt: f64| -> bool {{
        fine_data
            .iter()
            .all(|(wl, wh, a_cap, cf)| solve_iv(*wl, *wh, cf, a_cap, btgt, pdtgt).0)
    }};

    let b_plan_indep = if all_close_fine(b_rppw_only_f + 0.02, b_rppw_only_f + 0.02) {{
        b_rppw_only_f
    }} else {{
        let mut lo = b_rppw_only_f;
        let mut hi = b_rppw_only_f + 80.0;
        for _ in 0..18 {{
            let mid = 0.5 * (lo + hi);
            if all_close_fine(mid, mid) {{
                hi = mid;
            }} else {{
                lo = mid;
            }}
        }}
        hi
    }};

    let (b_plan, pd_min_needed) = if b_plan_indep > b_rppw_only_f + 0.02
        && all_close_fine(b_rppw_only_f + 0.02, b_plan_indep)
    {{
        let mut lo = b_rppw_only_f + 0.02;
        let mut hi = b_plan_indep;
        for _ in 0..16 {{
            let mid = 0.5 * (lo + hi);
            if all_close_fine(b_rppw_only_f + 0.02, mid) {{
                hi = mid;
            }} else {{
                lo = mid;
            }}
        }}
        (b_rppw_only_f, hi + 0.12)
    }} else {{
        (b_plan_indep, b_plan_indep)
    }};

    let cushion: f64 = {cushion};
    let b_tgt_rat = BigRat::from_i128(((b_plan + cushion) * 10000.0).ceil() as i128, 10000);
    let b_tgt_f = b_tgt_rat.to_f64();
    let b_prime_rat = BigRat::from_i128(
        ((b_tgt_f.max(pd_min_needed + 0.12)) * 10000.0).ceil() as i128,
        10000,
    );

    let mut prime_variants = Vec::new();
    for (pl_name, p_start) in &pmin_list {{
        let (primes, log_n, margin, cert_sub) =
            knapsack_prime_list(n + 1, &b_prime_rat, d_val, *p_start, &[], &[]);
        assert!(verify_log_bound_cert_sub(&b_tgt_rat, &d_big, &primes, &cert_sub));
        prime_variants.push(LinPrimeVariant {{
            name: pl_name.clone(),
            p_min: *p_start,
            primes,
            log_n,
            margin,
            cert_sub,
        }});
    }}
    let primary_primes = &prime_variants[0].primes;
    let pd_tgt_f = (prime_variants[0].log_n - 0.05).max(b_tgt_f - 0.01);

    // Greedy interval coarsening preserving `b_tgt_f` (keeps 1/80 slices right at the peak!)
    let mut merged_ints: Vec<(Q128, Q128)> = Vec::new();
    let mut idx = 0usize;
    while idx < base_ints.len() {{
        let wl = base_ints[idx].0;
        let mut best_end = idx;
        for end in (idx + 1)..base_ints.len() {{
            let wh = base_ints[end].1;
            let a_cap = get_rpp(wl, wh);
            let (_, _, cf) = make_cf(wl, wh);
            let (b_rpp_m, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, true);
            if b_rpp_m > b_tgt_f - 0.02 {{
                break;
            }}
            let (ok, bfin, _) = solve_iv(wl, wh, &cf, &a_cap, b_tgt_f - 0.01, pd_tgt_f);
            if ok && bfin <= b_tgt_f - 0.02 {{
                best_end = end;
            }} else {{
                break;
            }}
        }}
        merged_ints.push((wl, base_ints[best_end].1));
        idx = best_end + 1;
    }}

    let mut intervals_opt: Vec<Option<LinIntervalRecord>> = vec![None; merged_ints.len()];
    let iv_mutex = Mutex::new(&mut intervals_opt);
    let next_iv = std::sync::atomic::AtomicUsize::new(0);
    let n_workers = workers.max(1).min(merged_ints.len().max(1));

    thread::scope(|s| {{
        for _ in 0..n_workers {{
            s.spawn(|| loop {{
                let iv_idx = next_iv.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if iv_idx >= merged_ints.len() {{
                    break;
                }}
                let (wl, wh) = merged_ints[iv_idx];
                let wlo_b = BigRat::from_i128(wl.num, wl.den);
                let whi_b = BigRat::from_i128(wh.num, wh.den);
                let a_cap = get_rpp(wl, wh);
                let (schur_entries, specs, cf) = make_cf(wl, wh);
                let (ok, _, raw_rounds) = solve_iv(wl, wh, &cf, &a_cap, b_tgt_f - 0.005, pd_tgt_f);
                assert!(
                    ok && !raw_rounds.is_empty(),
                    "Stage-2 solver failed on [{{}}/{{}}, {{}}/{{}}] n={{}} {{}}",
                    wl.num, wl.den, wh.num, wh.den, n, track_name
                );

                let a_zero_vec = vec![0usize; n - 1];
                let cells_zero: Vec<LinCellRecord> = specs
                    .iter()
                    .map(|sp| evaluate_cell_exact_lin(n, sp, &a_zero_vec, shift_den, true))
                    .collect();
                let b0_exact = cells_zero.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();

                let mut rounds_out: Vec<LinRoundRecord> = Vec::with_capacity(raw_rounds.len());
                let mut prev_round_b = b0_exact;

                for (r_idx, (b_mid_f, is_pb_only, chain)) in raw_rounds.iter().enumerate() {{
                    let is_last = r_idx + 1 == raw_rounds.len();
                    let b_mid_rat = if is_last {{
                        b_tgt_rat.clone()
                    }} else {{
                        BigRat::from_i128((b_mid_f * 1000.0).ceil() as i128, 1000)
                    }};
                    let b_prior_in = prev_round_b.clone();
                    let mut cur_b_prior = b_prior_in.clone();
                    let mut prev_cells: Vec<LinCellRecord> = specs
                        .iter()
                        .map(|sp| evaluate_cell_exact_lin(n, sp, &chain[0], shift_den, true))
                        .collect();
                    let mut stages = Vec::new();

                    for st_idx in 1..chain.len() {{
                        let a_prev = &chain[st_idx - 1];
                        let a_next = &chain[st_idx];
                        let b_cells_prev = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                        if b_cells_prev < cur_b_prior {{
                            cur_b_prior = b_cells_prev;
                        }}
                        let lam_list = compute_lam_map_from_lin_cells(&prev_cells);
                        assert!(check_lin_cell_lambda(&lam_list, &prev_cells));

                        let mut dmax_wits = Vec::new();
                        let mut skip_jk = Vec::new();
                        for j in 1..=max_j {{
                            let a = a_next[j - 1];
                            if a <= a_prev[j - 1] {{
                                continue;
                            }}
                            for k in 2..=(n - j) {{
                                if t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {{
                                    continue;
                                }}
                                let e = n - k;
                                if e < dmax_tab.len() {{
                                    if let Some(dw) = try_build_dmax_witness_cube_sharp(
                                        n, j, k, a, shift_den, dmax_tab[e], m_grid, &wlo_b, &whi_b,
                                        mn_rat, &lam_list, &b_mid_rat,
                                    ) {{
                                        skip_jk.push((j, k));
                                        dmax_wits.push(dw);
                                    }}
                                }}
                            }}
                        }}
                        let pd_wits = if *is_pb_only {{
                            Vec::new()
                        }} else {{
                            build_pd_witnesses_cube_sharp(
                                n,
                                max_j,
                                shift_den,
                                m_grid,
                                &wlo_b,
                                &whi_b,
                                a_prev,
                                a_next,
                                &cur_b_prior,
                                &lam_list,
                                primary_primes,
                                &facs,
                                mn_rat,
                                &skip_jk,
                            )
                        }};
                        stages.push(LinStageRecord {{
                            stage: st_idx,
                            a_prev: a_prev[..max_j].to_vec(),
                            a_next: a_next[..max_j].to_vec(),
                            b_prior: cur_b_prior.clone(),
                            lam_list,
                            cells_prev: prev_cells,
                            dmax_witnesses: dmax_wits,
                            pd_witnesses: pd_wits,
                        }});
                        prev_cells = specs
                            .iter()
                            .map(|sp| evaluate_cell_exact_lin(n, sp, a_next, shift_den, true))
                            .collect();
                    }}

                    let b_rd_fin = prev_cells.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                    assert!(
                        b_rd_fin <= b_mid_rat,
                        "Round {{}} on [{{}}/{{}}, {{}}/{{}}] failed: B_fin={{:.4}} > B_mid={{:.4}}",
                        r_idx, wl.num, wl.den, wh.num, wh.den, b_rd_fin.to_f64(), b_mid_rat.to_f64()
                    );
                    prev_round_b = b_mid_rat.clone();
                    rounds_out.push(LinRoundRecord {{
                        round: r_idx,
                        b_mid: b_mid_rat,
                        b_prior_in,
                        stages,
                        cells_final: prev_cells,
                    }});
                }}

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
                let rec = LinIntervalRecord {{
                    w_lo: wl,
                    w_hi: wh,
                    a_final,
                    b_scen: b_iv,
                    schur_entries,
                    rounds: rounds_out,
                    cells: cells_fin,
                }};
                iv_mutex.lock().unwrap()[iv_idx] = Some(rec);
            }});
        }}
    }});

    let intervals: Vec<LinIntervalRecord> = intervals_opt.into_iter().map(|x| x.unwrap()).collect();
    let b_scen_max = intervals
        .iter()
        .map(|iv| iv.b_scen.clone())
        .max()
        .unwrap_or_else(BigRat::zero);

    let td = LinTrackDivResult {{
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
    }};
    verify_lin_track_div_exact_w15_sharp(shift_den, m_grid, mn_rat, calc_grids, &td);
    (td, binding_cell)
}}

fn verify_lin_track_div_exact_w15_sharp(
    shift_den: usize,
    m_grid: usize,
    mn_rat: &BigRat,
    calc_grids: &[GridDataTwoSided],
    td: &LinTrackDivResult,
) {{
    let metric = Metric::Mix60_33;
    let n = td.n;
    let q_max_q = Q128::new(5, 3);
    let grid_map: HashMap<&str, &GridDataTwoSided> =
        calc_grids.iter().map(|g| (g.ctag.as_str(), g)).collect();
    let d_big = BigUint::from_u128(td.divisor_d);
    assert!(check_dvd_facs(&d_big, &td.facs));
    let iv_pairs: Vec<(Q128, Q128)> = td.intervals.iter().map(|iv| (iv.w_lo, iv.w_hi)).collect();
    assert!(check_w_cover_metric(metric, n, &iv_pairs));
    assert!(td.b_scen <= td.b_target);

    for pv in &td.prime_variants {{
        assert!(verify_log_bound_cert_sub(&td.b_target, &d_big, &pv.primes, &pv.cert_sub));
    }}
    let mut n_q = BigUint::one();
    for &p in &td.prime_variants[0].primes {{
        n_q = n_q.mul_u64(p);
    }}

    for iv in &td.intervals {{
        let wlo_b = BigRat::from_i128(iv.w_lo.num, iv.w_lo.den);
        let whi_b = BigRat::from_i128(iv.w_hi.num, iv.w_hi.den);
        for se in &iv.schur_entries {{
            let gd = grid_map[se.ctag.as_str()];
            assert!(check_two_sided_entry_tail(gd, se));
        }}
        assert!(!iv.rounds.is_empty());
        let mut expected_prior_in: Option<BigRat> = None;
        for rd in &iv.rounds {{
            if let Some(ref exp_p) = expected_prior_in {{
                assert!(exp_p <= &rd.b_prior_in);
            }}
            for c in &rd.cells_final {{
                assert!(check_lin_cell_final(n, c, &rd.b_mid));
            }}
            let mut running_prior = rd.b_prior_in.clone();
            for st in &rd.stages {{
                let b_prev_max = st.cells_prev.iter().map(|c| c.cell.b_prime.clone()).max().unwrap();
                if b_prev_max < running_prior {{
                    running_prior = b_prev_max;
                }}
                assert!(running_prior <= st.b_prior);
                for c in &st.cells_prev {{
                    assert!(check_lin_cell_final(n, c, &c.cell.b_prime));
                }}
                assert!(check_lin_cell_lambda(&st.lam_list, &st.cells_prev));
                let mut covered: BTreeSet<(usize, usize)> = BTreeSet::new();
                for dw in &st.dmax_witnesses {{
                    assert!(verify_dmax_witness_cube_sharp(
                        n, dw.j, dw.k, dw.dmax, m_grid, &wlo_b, &whi_b, mn_rat, &dw.f_q,
                        &dw.eta_sq, &st.lam_list, &rd.b_mid, &dw.u_cert
                    ));
                    covered.insert((dw.j, dw.k));
                }}
                for pw in &st.pd_witnesses {{
                    assert!(verify_pd_witness_cube_sharp(
                        n, pw.j, pw.k, pw.a, shift_den, m_grid, &wlo_b, &whi_b, &st.b_prior,
                        mn_rat, &st.lam_list, &n_q, &td.facs, &pw.g_p, &pw.u_cert, &pw.pd_cert
                    ));
                    covered.insert((pw.j, pw.k));
                }}
                for j in 1..=st.a_next.len() {{
                    let a = st.a_next[j - 1];
                    if a <= st.a_prev[j - 1] {{
                        continue;
                    }}
                    for k in 2..=(n - j) {{
                        if !t3w_ok_q_qmax(q_max_q, n, j, k, a, shift_den) {{
                            assert!(covered.contains(&(j, k)));
                        }}
                    }}
                }}
            }}
            expected_prior_in = Some(rd.b_mid.clone());
        }}
        assert_eq!(iv.rounds.last().unwrap().b_mid, td.b_target);
        for c in &iv.cells {{
            assert!(check_lin_cell_final(n, c, &td.b_scen));
        }}
    }}
}}

pub fn emit_staged_cells_w15_sharp_lean(
    n: usize,
    shift_den: usize,
    m_grid: usize,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    deg2_entries: &[(usize, usize, usize)],
    cone_entries: &[(usize, usize, usize)],
    calc_meta: &[(&str, bool, u64, u64, u64, u64, u64, u64, &str)],
    rpp_section: &str,
    td: &LinTrackDivResult,
) -> String {{
    let k = n + 1;
    let is_track_g = n >= 12;
    let mod_name = format!("LonelyRunner.StagedCellsW15Sharp{{}}", k);
    let slug = if is_track_g {{
        format!("{{}}_G_sharp_baseLcm", n)
    }} else {{
        format!("{{}}_P_baseLcm", n)
    }};
    let cap_table_expr = format!("GenumCapsDeg2Low.genumCaps{{}}_deg2", n);
    let cone_expr = format!("RelationCapsSpecCone.scCapCone{{}}", n);

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.CubeSharpCore".to_string());
    if is_track_g {{
        out.push("public import LonelyRunner.Sieve.GenumCapsDeg2Low".to_string());
        out.push("public import LonelyRunner.Sieve.RelationCapsSpecCone".to_string());
    }}
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    if is_track_g {{
        out.push(format!(
            "# Pure-Kernel Wave 15 Sharp `Mix(.60, 1/3)` + `Vor2D (ρ = 1)` + `{{}}` + `{{}}` Certificates (`k = {{}}`, `n = {{}}`, Track `G`)",
            cone_expr, cap_table_expr, k, n
        ));
    }} else {{
        out.push(format!(
            "# Pure-Kernel Wave 15 Sharp `Mix(.60, 1/3)` + `Vor2D (ρ = 1)` Certificates (`k = {{}}`, `n = {{}}`, Track `P`, Zero `GenumCaps`)",
            k, n
        ));
    }}
    out.push(String::new());
    out.push(format!(
        "Generated deterministically by `scripts/emit_w15_sharp_k12_17.py` (`k = {{}}`, `n = {{}}`).",
        k, n
    ));
    out.push("Stacks all Wave 12-14 universal zero-enumeration analytic breakthroughs via `CubeSharpCore.lean`:".to_string());
    out.push("- `Mix(.60, 1/3)` cube-root speed-weight metric (`Q_max = 5/3`, `w_max = 3/5`, universal `M_n`),".to_string());
    out.push("- `Voronoi2DPooling` (`ρ = 1` PAV lower envelope + exact `L^L` for `1 ≤ L ≤ 8` + `HKZ-3` for `9 ≤ L ≤ 16`),".to_string());
    out.push(format!(
        "- Lever 2B: Sharp `R++` `k = n` concavity fix (`rppPassTableFastWCubeSharpQ_sound`, `M = {{}}`, `Q = {{}}`),",
        m_grid, shift_den
    ));
    out.push("- Lever 2A: Exact 1-variable calculus `H_W` (`checkCubeBotCalculusPos` / `checkCubeBotCalculusNeg`),".to_string());
    out.push("- Lever 5C: `W`-coupled `PddWaste` / `Dmax` (`checkPddWitnessRowCubeSharpQ` / `checkDmaxWitnessCellRowCubeSharpQ`),".to_string());
    out.push("- Lever 2C/D: Adaptive `1/80` `W`-slices around the peak with greedy coarsening.".to_string());
    if is_track_g {{
        out.push(format!(
            "- Caps: Pointwise `min` of `{{}}` (Theorem 3C spectral-cone) and `{{}}`.",
            cone_expr, cap_table_expr
        ));
        if n >= 15 {{
            out.push("- Pure-Euclidean `RelationRankTierB` rank-4 clearance splits (`w = 1/2 ≤ 3/5 = 1/Q_max`).".to_string());
        }}
        out.push(String::new());
        out.push(format!(
            "Track `G` (`baseLcm`, `D = {{}}`): `B_scen = {{:.4}}`, `B_target = {{:.4}}` (`{{}}` `W`-intervals).",
            td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
        ));
        out.push(format!(
            "All proofs are purely kernel-checked (`decide +kernel`), cleanly parameterized on `GenumCaps.HasRelationCellCaps {{}} {{}}`,",
            n, cap_table_expr
        ));
    }} else {{
        out.push(String::new());
        out.push(format!(
            "Track `P` (`baseLcm`, `D = {{}}`, zero `GenumCaps` dependency): `B_scen = {{:.4}}`, `B_target = {{:.4}}` (`{{}}` `W`-intervals).",
            td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
        ));
        out.push("All proofs are purely kernel-checked (`decide +kernel`) with zero `GenumCaps` trust,".to_string());
    }}
    out.push("zero `sorry`, zero `native_decide`, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push(format!("namespace {{}}", mod_name));
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner.Staged".to_string());
    out.push("open LonelyRunner.PddWaste".to_string());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    out.push("open LonelyRunner.Hkz3Pooling".to_string());
    out.push("open LonelyRunner.GenumCapsExtra".to_string());
    out.push("open LonelyRunner.CubeRootMetricW".to_string());
    out.push("open LonelyRunner.Voronoi2DPooling".to_string());
    out.push("open LonelyRunner.CubeSharpCore".to_string());
    if is_track_g {{
        out.push("open LonelyRunner.GenumCapsDeg2Low".to_string());
        out.push("open LonelyRunner.RelationCapsSpecCone".to_string());
    }}
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());

    // §1 Sharp M_n constant & proof
    out.push(format!("/-! ## §1  Exact Rational `M_{{}}` Bound for `q_cube(u) = 1 + (2/3) u^{{{{1/3}}}}` -/", n));
    out.push(String::new());
    out.push(format!("def sharpMCube_{{}} : ℚ := {{}}", n, fmt_rat_big(mn_rat)));
    out.push(String::new());
    out.push(format!(
        "theorem sharpMCube_{{}}_bound : ∀ x : ℝ, 0 < x → x ≤ 1 → x ^ 2 / (speedWeightCube x) ^ {{}} ≤ (sharpMCube_{{}} : ℝ) := by",
        n, n, n
    ));
    out.push("  intro x hx0 hx1".to_string());
    out.push(format!(
        "  have h1 := speedSq_div_speedWeightCube_pow_le (n := {{}}) (by omega) hx0 hx1",
        n
    ));
    out.push(format!(
        "  have h2 : (531441 : ℝ) * (({{}} : ℝ) - 6) ^ ({{}} - 6) / ({{}} : ℝ) ^ {{}} ≤ (sharpMCube_{{}} : ℝ) := by",
        n, n, n, n, n
    ));
    out.push(format!("    unfold sharpMCube_{{}}; norm_num", n));
    out.push("  exact h1.trans h2".to_string());
    out.push(String::new());

    let dmax_s: Vec<String> = dmax_tab.iter().map(|d| d.to_string()).collect();
    out.push(format!("def dmaxTabCube_{{}} : List ℕ := [{{}}]", n, dmax_s.join(", ")));
    out.push(String::new());

    // §1b Exact Cap-Table Audits (`k = 13..17` only)
    if is_track_g {{
        out.push(format!("/-! ## §1b  Exact Cap-Table Audits (`{{}}` & `{{}}`) -/", cap_table_expr, cone_expr));
        out.push(String::new());
        out.push("section CapAudits".to_string());
        out.push(String::new());
        for &(r, a, mg) in deg2_entries {{
            out.push(format!(
                "theorem capAudit_{{}}_deg2_r{{}}_a{{}} : GenumCaps.cellMaxg? {{}} {{}} {{}} = some {{}} := rfl",
                n, r, a, cap_table_expr, r, a, mg
            ));
        }}
        out.push(String::new());
        let cone_checks: Vec<String> = cone_entries
            .iter()
            .map(|&(r, a, sc)| format!("({{}} {{}} {{}} == {{}})", cone_expr, r, a, sc))
            .collect();
        out.push(format!("theorem scCapCone{{}}_audit :", n));
        out.push(format!("    [{{}}].all id = true := by", cone_checks.join(", ")));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
        out.push("end CapAudits".to_string());
        out.push(String::new());
    }}

    // Collect only the calculus bases actually referenced
    let mut used_ctags: BTreeSet<String> = BTreeSet::new();
    for iv in &td.intervals {{
        for se in &iv.schur_entries {{
            used_ctags.insert(se.ctag.clone());
        }}
    }}

    // §2 Exact 1-variable calculus H_W certificates (Lever 2A)
    out.push("/-! ## §2  Exact 1-Variable Calculus `H_W` Certificates (`CubeCalcPosCert` / `CubeCalcNegCert`) -/".to_string());
    out.push(String::new());
    out.push("section CalcCerts".to_string());
    out.push(String::new());
    let calc_map: HashMap<&str, &( &str, bool, u64, u64, u64, u64, u64, u64, &str )> =
        calc_meta.iter().map(|row| (row.0, row)).collect();
    for tag in &used_ctags {{
        let &(_, is_pos, b_num, b_den, cb_num, cb_den, ci_num, ci_den, lcert) = calc_map[tag.as_str()];
        let ok_name = format!("cubeCalcOk_{{}}_{{}}", n, tag);
        let chk_fn = if is_pos {{ "checkCubeBotCalculusPos" }} else {{ "checkCubeBotCalculusNeg" }};
        out.push(format!(
            "theorem {{}} : {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} = true := by",
            ok_name, chk_fn, n, b_num, b_den, cb_num, cb_den, ci_num, ci_den, lcert
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
    }}
    out.push("end CalcCerts".to_string());
    out.push(String::new());

    // §2b RppCubeSharpSlices
    out.push(rpp_section.to_string());

    // §3 Staged Certificates
    if is_track_g {{
        out.push(format!(
            "/-! ## §3  Track `G` (`{{}}` + `{{}}`) / Divisor `baseLcm` (`B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` intervals) -/",
            cone_expr, cap_table_expr, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
        ));
    }} else {{
        out.push(format!(
            "/-! ## §3  Track `P` (Zero `GenumCaps`) / Divisor `baseLcm` (`B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` intervals) -/",
            td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
        ));
    }}
    out.push(String::new());
    out.push(format!("section Track_{{}}", slug));
    out.push(String::new());

    out.push(format!("def B_scen_{{}} : ℚ := {{}}", slug, fmt_rat_big(&td.b_scen)));
    out.push(format!("def B_target_{{}} : ℚ := {{}}", slug, fmt_rat_big(&td.b_target)));
    out.push(format!(
        "theorem B_scen_le_target_{{}} : B_scen_{{}} ≤ B_target_{{}} := by decide +kernel",
        slug, slug, slug
    ));
    out.push(String::new());

    let facs_s: Vec<String> = td.facs.iter().map(|(p, e)| format!("({{}}, {{}})", p, e)).collect();
    out.push(format!("def facs_{{}} : List (ℕ × ℕ) := [{{}}]", slug, facs_s.join(", ")));
    out.push(format!(
        "theorem facs_{{}}_ok : PddWaste.checkDvdFacs {{}} facs_{{}} = true := by decide +kernel",
        slug, td.divisor_d, slug
    ));
    out.push(String::new());

    for pv in &td.prime_variants {{
        let pslug = format!("{{}}_{{}}", slug, pv.name);
        let p_str: Vec<String> = pv.primes.iter().map(|p| p.to_string()).collect();
        let (mc, kc, cc, dc, ref nc) = pv.cert_sub;
        out.push(format!("def primes_{{}} : List ℕ := [{{}}]", pslug, p_str.join(", ")));
        out.push(format!("def modulus_{{}} : ℕ := {{}}", pslug, nc));
        out.push(format!(
            "theorem primes_{{}}_primeCert_ok : checkPrimeCert {{}} B_target_{{}} primes_{{}} {{}} {{}} {{}} {{}} modulus_{{}} = true := by",
            pslug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
    }}
    let primary_pslug = format!("{{}}_{{}}", slug, td.prime_variants[0].name);
    let primary_nq: BigUint = td.prime_variants[0]
        .primes
        .iter()
        .fold(BigUint::one(), |acc, &p| acc.mul_u64(p));
    out.push(format!("def NQ_{{}} : ℕ := {{}}", slug, primary_nq));
    out.push(format!(
        "theorem NQ_{{}}_eq : (∏ q ∈ primes_{{}}.toFinset, q) = NQ_{{}} := by decide +kernel",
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
    for (iidx, iv) in td.intervals.iter().enumerate() {{
        let islug = format!("{{}}_i{{}}", slug, iidx);
        let wl_s = fmt_q128(iv.w_lo);
        let wh_s = fmt_q128(iv.w_hi);

        for se in &iv.schur_entries {{
            let &(_, is_pos, _, _, _, _, _, _, _) = calc_map[se.ctag.as_str()];
            let ok_name = format!("cubeCalcOk_{{}}_{{}}", n, se.ctag);
            let h_s = fmt_rat_big(&se.h_val);
            let sthm = format!("schurCube_{{}}_r{{}}", islug, se.r);
            match se.kind {{
                CertKindTwoSided::DirectW {{ fac_num, fac_den }} => {{
                    out.push(format!("theorem {{}} :", sthm));
                    out.push(format!("    ∀ (u : Fin {{}} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", n));
                    out.push(format!("      (({{}} : ℚ) : ℝ) ≤ totalWCube u → totalWCube u ≤ (({{}} : ℚ) : ℝ) →", wl_s, wh_s));
                    out.push(format!("      (({{}} : ℚ) : ℝ) * (∏ i : Fin {{}}, u i) ^ ((2 : ℝ) / (({{}} : ℕ) : ℝ)) ≤", h_s, n, n));
                    out.push(format!("        totalWCube u * ∏ j : Fin {{}}, speedWeightCube (u ⟨{{}} + j.1, by omega⟩) := by", n - se.r, se.r));
                    if is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_cube_pos_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, fac_num, fac_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_cube_neg_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (e_min_num := {{}}) (e_min_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
                            n, se.r, wl_s, wh_s, h_s, fac_num, fac_den, ok_name
                        ));
                    }}
                    out.push(String::new());
                }}
                CertKindTwoSided::SchurWJensen {{ u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den }} => {{
                    out.push(format!("theorem {{}} :", sthm));
                    out.push(format!("    ∀ (u : Fin {{}} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", n));
                    out.push(format!("      (({{}} : ℚ) : ℝ) ≤ totalWCube u → totalWCube u ≤ (({{}} : ℚ) : ℝ) →", wl_s, wh_s));
                    out.push(format!("      (({{}} : ℚ) : ℝ) * (∏ i : Fin {{}}, u i) ^ ((2 : ℝ) / (({{}} : ℕ) : ℝ)) ≤", h_s, n, n));
                    out.push(format!("        (∑ i : Fin {{}}, u i ^ 2) * ∏ j : Fin {{}}, speedWeightCube (u ⟨{{}} + 1 + j.1, by omega⟩) := by", n, n - 1 - se.r, se.r));
                    if is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_cube_pos_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_cube_neg_of_calc (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_hi_num := {{}}) (R_hi_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
                            n, se.r, wl_s, wh_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                        ));
                    }}
                    out.push(String::new());
                }}
            }}
        }}

        let cname = format!("cells_{{}}", islug);
        let cok = format!("{{}}_ok", cname);
        iv_defs.push((iv.w_lo, iv.w_hi, cname.clone(), cok.clone()));
        out.push(format!("def {{}} : List CellRowHkz3 := [", cname));
        let crows: Vec<String> = iv.cells.iter().map(fmt_cell_row_lean).collect();
        out.push(crows.join(",\\n"));
        out.push("]".to_string());
        out.push(String::new());
        emit_pred_list_split(
            &mut out,
            &cok,
            &cname,
            &format!("checkCellRowVor2D {{}} B_scen_{{}}", n, slug),
            iv.cells.len(),
            12,
        );

        if iidx == bn_idx {{
            if let Some(rd) = iv.rounds.last() {{
                if let Some(st) = rd.stages.last() {{
                    let sslug = format!("{{}}_s{{}}", islug, st.stage);
                    let pc_name = format!("prevCells_{{}}", sslug);
                    let bp_name = format!("bPrior_{{}}", sslug);
                    let lam_name = format!("lamList_{{}}", sslug);
                    out.push(format!("def {{}} : ℚ := {{}}", bp_name, fmt_rat_big(&st.b_prior)));
                    out.push(format!("def {{}} : List CellRowHkz3 := [", pc_name));
                    let pcrows: Vec<String> = st.cells_prev.iter().map(fmt_cell_row_lean).collect();
                    out.push(pcrows.join(",\\n"));
                    out.push("]".to_string());
                    out.push(String::new());
                    emit_pred_list_split(
                        &mut out,
                        &format!("{{}}_ok", pc_name),
                        &pc_name,
                        &format!("checkCellRowVor2D {{}} {{}}", n, bp_name),
                        st.cells_prev.len(),
                        12,
                    );
                    let lams_s: Vec<String> = st
                        .lam_list
                        .iter()
                        .map(|(r, q)| format!("({{}}, {{}})", r, fmt_rat_big(q)))
                        .collect();
                    out.push(format!("def {{}} : List (ℕ × ℚ) := [{{}}]", lam_name, lams_s.join(", ")));
                    emit_pred_list_split(
                        &mut out,
                        &format!("{{}}_ok", lam_name),
                        &pc_name,
                        &format!("checkCellRowLamHkz3 {{}}", lam_name),
                        st.cells_prev.len(),
                        14,
                    );
                    if !st.dmax_witnesses.is_empty() {{
                        let dw_name = format!("dmaxW_{{}}", sslug);
                        out.push(format!("def {{}} : List GcdShiftGen.DmaxWitness := [", dw_name));
                        let dwrows: Vec<String> = st.dmax_witnesses.iter().map(fmt_dmax_wit_lean).collect();
                        out.push(dwrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", dw_name),
                            &dw_name,
                            &format!(
                                "checkDmaxWitnessCellRowCubeSharpQ {{}} {{}} {{}} ({{}}) ({{}}) dmaxTabCube_{{}} sharpMCube_{{}} B_target_{{}} {{}}",
                                shift_den, n, m_grid, wl_s, wh_s, n, n, slug, lam_name
                            ),
                            st.dmax_witnesses.len(),
                            10,
                        );
                    }}
                    if !st.pd_witnesses.is_empty() {{
                        let pw_name = format!("pdW_{{}}", sslug);
                        out.push(format!("def {{}} : List PddWitnessLin := [", pw_name));
                        let pwrows: Vec<String> = st.pd_witnesses.iter().map(fmt_pd_wit_lean).collect();
                        out.push(pwrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", pw_name),
                            &pw_name,
                            &format!(
                                "checkPddWitnessRowCubeSharpQ {{}} {{}} {{}} ({{}}) ({{}}) {{}} sharpMCube_{{}} {{}} NQ_{{}} facs_{{}}",
                                shift_den, n, m_grid, wl_s, wh_s, bp_name, n, lam_name, slug, slug
                            ),
                            st.pd_witnesses.len(),
                            8,
                        );
                    }}
                }}
            }}
        }}
    }}

    let tab_name = format!("tables_{{}}", slug);
    out.push(format!("def {{}} : List WIntervalCellsLinHkz3 := [", tab_name));
    for (idx, (wl, wh, cname, _)) in iv_defs.iter().enumerate() {{
        let comma = if idx + 1 < iv_defs.len() {{ "," }} else {{ "" }};
        out.push(format!("  ⟨{{}}, {{}}, {{}}⟩{{}}", fmt_q128(*wl), fmt_q128(*wh), cname, comma));
    }}
    out.push("]".to_string());
    out.push(String::new());
    out.push(format!("theorem {{}}_cover :", tab_name));
    out.push(format!("    checkWCoverCube {{}} ({{}}.map fun t => (t.lo, t.hi)) = true := by", n, tab_name));
    out.push("  decide +kernel".to_string());
    out.push(String::new());
    out.push(format!("theorem {{}}_all_ok :", tab_name));
    out.push(format!("    ∀ t ∈ {{}}, t.rows.all (checkCellRowVor2D {{}} B_scen_{{}}) = true := by", tab_name, n, slug));
    out.push("  intro t ht".to_string());
    out.push(format!("  simp only [{{}}, List.mem_cons, List.not_mem_nil, or_false] at ht", tab_name));
    let rfls = vec!["rfl"; iv_defs.len()].join(" | ");
    out.push(format!("  rcases ht with {{}}", rfls));
    for (_, _, _, cok) in &iv_defs {{
        out.push(format!("  · exact {{}}", cok));
    }}
    out.push(String::new());

    for pv in &td.prime_variants {{
        let pslug = format!("{{}}_{{}}", slug, pv.name);
        let (mc, kc, cc, dc, _) = pv.cert_sub;
        if is_track_g {{
            out.push(format!(
                "/-- End-to-end `LonelyRunnerPosInt {{}}` Wave 15 Sharp (`CubeSharpCore` + `{{}}` + `{{}}`) Stage-2-CLOSED endpoint for `G_sharp/baseLcm/{{}}`",
                n, cone_expr, cap_table_expr, pv.name
            ));
            out.push(format!(
                "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`), cleanly parameterized on `GenumCaps.HasRelationCellCaps {{}} {{}}`. -/",
                td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(), pv.primes[0], pv.primes.last().unwrap(), n, cap_table_expr
            ));
        }} else {{
            out.push(format!(
                "/-- End-to-end `LonelyRunnerPosInt {{}}` Wave 15 Sharp (`CubeSharpCore`) Stage-2-CLOSED Track `P` (zero `GenumCaps`) endpoint for `P/baseLcm/{{}}`",
                n, pv.name
            ));
            out.push(format!(
                "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`). -/",
                td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(), pv.primes[0], pv.primes.last().unwrap()
            ));
        }}
        out.push(format!("theorem lonelyRunnerPosInt_W15Sharp_{{}}", pslug));
        if is_track_g {{
            out.push(format!("    (_hgen : GenumCaps.HasRelationCellCaps {{}} {{}})", n, cap_table_expr));
        }}
        out.push(format!(
            "    (hD : ∀ v : Fin {{}} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {{}} ∣ speedProd v)",
            n, td.divisor_d
        ));
        out.push(format!(
            "    (hq : ∀ v : Fin {{}} → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_{{}}.toFinset, q ∣ speedProd v)",
            n, pslug
        ));
        out.push("    (S₂ : WIntervalCellsLinHkz3 → ℕ)".to_string());
        out.push("    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : {{ c : CellRowHkz3 // c ∈ t.rows }}, Fin c.1.m → ℚ)".to_string());
        out.push("    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)".to_string());
        out.push(format!(
            "    (hcell₂ : ∀ t ∈ {{}}, ∀ v : Fin {{}} → ℕ, ∀ k₀ : Fin {{}}, (∀ i, v i ≤ v k₀) →",
            tab_name, n, n
        ));
        out.push("      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →".to_string());
        out.push("      (t.lo : ℝ) ≤ totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) →".to_string());
        out.push("      totalWCube (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →".to_string());
        out.push(format!("      (∀ q ∈ primes_{{}}.toFinset, q ∣ speedProd v) →", pslug));
        out.push("      ∃ (c : {{ c : CellRowHkz3 // c ∈ t.rows }}) (tVor : Fin c.1.m → ℝ),".to_string());
        out.push("        SectionBoundHoldsVor2D v c.1.r c.1.m c.1.X tVor ∧".to_string());
        out.push("        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tVor j) ∧".to_string());
        out.push(format!(
            "        (∀ s < S₂ t, (B_target_{{}} : ℝ) ≤ Real.log (speedProd v : ℝ) →",
            slug
        ));
        out.push("          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tVor j) →".to_string());
        out.push("          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tVor j))) :".to_string());
        out.push(format!("    LonelyRunnerPosInt {{}} ((1 : ℝ) / ({{}} + 1)) := by", n, n));
        out.push(format!(
            "  exact lonelyRunnerPosInt_of_wcube_vor2d_sharp_tables (by omega) {{}} B_target_{{}} B_scen_{{}} {{}} B_target_{{}} primes_{{}} {{}} {{}} {{}} {{}} modulus_{{}} primes_{{}}_primeCert_ok le_rfl B_scen_le_target_{{}} {{}}_cover {{}}_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂",
            tab_name, slug, slug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug, pslug, slug, tab_name, tab_name
        ));
        out.push(String::new());
    }}

    out.push(format!("end Track_{{}}", slug));
    out.push(String::new());
    out.push(format!("end {{}}", mod_name));
    out.push(String::new());
    out.join("\\n")
}}

pub fn run_cli_emit_w15_sharp(
    ns: &[usize],
    out_dir: &Path,
    workers: usize,
    probe_only: bool,
) {{
    let metric = Metric::Mix60_33;
    let shift_den = {shift_den}usize;
    let m_grid = {m_grid}usize;

    for &n in ns {{
        let tn = Instant::now();
        let is_track_g = n >= 12;
        let ranks = w15_ranks_for_n(n);
        let max_j = w15_max_j_for_n(n);
        let mn_rat = metric.sharp_m_bracket(n);
        let dmax_tab = exact_d_max_table(n);
        let grid_pts = metric.w_grid_for_n(n, true);
        let base_ints: Vec<(Q128, Q128)> = grid_pts.windows(2).map(|w| (w[0], w[1])).collect();

        let calc_meta = w15_calc_table(n);
        let calc_grids: Vec<GridDataTwoSided> = calc_meta
            .iter()
            .map(|&(ctag, is_pos, b_num, b_den, cb_num, cb_den, ci_num, ci_den, _)| GridDataTwoSided {{
                metric: Metric::Mix60_33,
                n,
                ctag: ctag.to_string(),
                is_pos,
                b_num,
                b_den,
                cb_num,
                cb_den,
                ci_num,
                ci_den,
                grid: Vec::new(),
            }})
            .collect();

        let mut dp_cells = Vec::new();
        for &r in &ranks {{
            for a_supp in (r + 1)..=n {{
                let mp = (max_surviving_prod_dp(n, r, a_supp) as u128).min(g_full(r, a_supp)) as usize;
                if mp > 0 {{
                    dp_cells.push((r, a_supp, mp));
                }}
            }}
        }}
        let cone_entries = w15_cone_caps_entries(n);
        let cone_caps: BTreeMap<(usize, usize), usize> =
            cone_entries.iter().map(|&(r, a, sc)| ((r, a), sc)).collect();
        let deg2_entries = w15_deg2_caps_entries(n);
        let gm: BTreeMap<(usize, usize), usize> =
            deg2_entries.iter().map(|&(r, a, mg)| ((r, a), mg)).collect();
        let gmap_opt = if is_track_g {{ Some(&gm) }} else {{ None }};
        let track_name = if is_track_g {{ "G_sharp" }} else {{ "P" }};

        let rpp_cache: Mutex<HashMap<(Q128, Q128), Vec<usize>>> = Mutex::new(HashMap::new());
        let schur_cache: Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>> = Mutex::new(HashMap::new());
        {{
            let w = workers.max(1).min(base_ints.len().max(1));
            let next_i = std::sync::atomic::AtomicUsize::new(0);
            thread::scope(|s| {{
                for _ in 0..w {{
                    s.spawn(|| loop {{
                        let idx = next_i.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        if idx >= base_ints.len() {{
                            break;
                        }}
                        let (wl, wh) = base_ints[idx];
                        let rows = crate::rpp_w::compute_slice_cube_sharp(n, max_j, 2, m_grid, wl, wh, shift_den);
                        let avec = rpp_avec_from_rows(n, max_j, &rows);
                        rpp_cache.lock().unwrap().insert((wl, wh), avec);
                        let ents: Vec<SchurWTwoSidedEntry> = ranks
                            .iter()
                            .map(|&r| solve_two_sided_best(metric, n, r, wl, wh, &calc_grids))
                            .collect();
                        schur_cache.lock().unwrap().insert((wl, wh), ents);
                    }});
                }}
            }});
        }}

        let (td, bind) = solve_track_div_w15_sharp(
            n,
            max_j,
            &ranks,
            shift_den,
            m_grid,
            track_name,
            gmap_opt,
            "baseLcm",
            base_lcm(n),
            &base_ints,
            &calc_grids,
            &dp_cells,
            &cone_caps,
            &mn_rat,
            &dmax_tab,
            &rpp_cache,
            &schur_cache,
            workers,
        );
        let p0 = &td.prime_variants[0];
        let tot_dm: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.dmax_witnesses.len()).sum();
        let tot_pd: usize = td.intervals.iter().flat_map(|iv| iv.rounds.iter()).flat_map(|rd| rd.stages.iter()).map(|st| st.pd_witnesses.len()).sum();
        let tot_rows: usize = td.intervals.iter().map(|iv| iv.cells.len()).sum();
        println!(
            "SUMMARY n={{}} k={{}} track={{}} D={{}} rppW={{:.4}} b_scen={{:.4}} b_target={{:.4}} b_scen_rat={{}} b_target_rat={{}} ints={{}} rows={{}} bind=({{}},{{}}) dmax={{}} pd={{}} p0={{}} [..{{}}]",
            n,
            n + 1,
            track_name,
            td.divisor_d,
            td.b_rppw_only_f,
            td.b_scen.to_f64(),
            td.b_target.to_f64(),
            fmt_rat_big(&td.b_scen),
            fmt_rat_big(&td.b_target),
            td.intervals.len(),
            tot_rows,
            bind.0,
            bind.1,
            tot_dm,
            tot_pd,
            p0.primes.len(),
            p0.primes.last().unwrap(),
        );
        for pv in &td.prime_variants {{
            println!(
                "  PRIME_VARIANT n={{}} name={{}} count={{}} p_min={{}} p_max={{}} log_n={{:.4}} margin=+{{:.4}}",
                n, pv.name, pv.primes.len(), pv.primes[0], pv.primes.last().unwrap(), pv.log_n, pv.margin
            );
        }}

        if !probe_only {{
            let mut iv_set: BTreeSet<(Q128, Q128)> = BTreeSet::new();
            for iv in &td.intervals {{
                iv_set.insert((iv.w_lo, iv.w_hi));
            }}
            let iv_list: Vec<(Q128, Q128)> = iv_set.into_iter().collect();
            let mut rpp_slices: Vec<(usize, Q128, Q128, Vec<RppRow>)> = Vec::with_capacity(iv_list.len());
            for (wl, wh) in iv_list {{
                let rows = crate::rpp_w::compute_slice_cube_sharp(n, max_j, 2, m_grid, wl, wh, shift_den);
                rpp_slices.push((n, wl, wh, rows));
            }}
            let rpp_section = crate::rpp_w::emit_rpp_wcube_sharp_slices_section(&rpp_slices, m_grid, 2, shift_den);
            let lean_src = emit_staged_cells_w15_sharp_lean(
                n,
                shift_den,
                m_grid,
                &mn_rat,
                &dmax_tab,
                &deg2_entries,
                &cone_entries,
                &calc_meta,
                &rpp_section,
                &td,
            );
            let target_path = out_dir.join(format!("StagedCellsW15Sharp{{}}.lean", n + 1));
            let nlines = lean_src.lines().count();
            fs::write(&target_path, lean_src).unwrap();
            println!(
                "EMITTED file={{}} slices={{}} lines={{}} elapsed_s={{:.2}}",
                target_path.display(),
                rpp_slices.len(),
                nlines,
                tn.elapsed().as_secs_f64()
            );
        }}
    }}
}}
"""


def main() -> None:
    ap = argparse.ArgumentParser(
        description=(
            "Emit Campaign A Wave 15 Sharp (CubeSharpCore + RelationCapsSpecCone + GenumCapsDeg2Low) "
            "pure-kernel Lean 4 certificates (StagedCellsW15Sharp{12..17}.lean)."
        )
    )
    ap.add_argument(
        "--k",
        type=int,
        nargs="+",
        default=None,
        help="Runner counts k in 12..17 (overrides --n; default: [12, 13, 14, 15, 16, 17])",
    )
    ap.add_argument(
        "--n",
        type=int,
        nargs="+",
        default=None,
        help="Dimension n = k - 1 in 11..16",
    )
    ap.add_argument(
        "--cushion",
        type=float,
        default=0.032,
        help="B_target slack above b_plan (default: 0.032)",
    )
    ap.add_argument(
        "--m-grid",
        type=int,
        default=2048,
        help="R++ t-grid resolution M (default: 2048)",
    )
    ap.add_argument(
        "--shift-den",
        type=int,
        default=1024,
        help="R++ shift denominator Q (default: 1024)",
    )
    ap.add_argument(
        "--workers",
        type=int,
        default=6,
        help="Parallel Rust solver threads (default: 6)",
    )
    ap.add_argument(
        "--probe",
        action="store_true",
        help="Solve and print exact summary tables without writing Lean files",
    )
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=SIEVE_DIR,
        help="Output directory for StagedCellsW15Sharp{12..17}.lean (default: LonelyRunner/Sieve)",
    )
    args = ap.parse_args()

    if args.k is not None:
        ns = [k - 1 for k in args.k]
    elif args.n is not None:
        ns = list(args.n)
    else:
        ns = [11, 12, 13, 14, 15, 16]

    for n in ns:
        if n not in range(11, 17):
            raise SystemExit(f"Unsupported n={n} (k={n+1}); expected n in 11..16 (k in 12..17)")

    t0 = time.time()
    deg2_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    cone_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    calc_by_n: Dict[int, List[Tuple[str, bool, int, int, int, int, int, int, str]]] = {}

    for n in ns:
        deg2_by_n[n] = load_deg2_caps_for_n(n) if n >= 12 else []
        cone_by_n[n] = parse_sc_cap_cone(n)
        calc_by_n[n] = synthesize_calc_table_for_n(n)
        print(
            f"[emit_w15_sharp] n={n} (k={n+1}): deg2={len(deg2_by_n[n])}, "
            f"scCapCone={len(cone_by_n[n])}, calcCerts={len(calc_by_n[n])} (all Python-verified)",
            flush=True,
        )

    staged_patch = build_staged_w15_sharp_patch(
        deg2_by_n=deg2_by_n,
        cone_by_n=cone_by_n,
        calc_by_n=calc_by_n,
        cushion=args.cushion,
        m_grid=args.m_grid,
        shift_den=args.shift_den,
    )

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="lr_wbounds_w15_sharp_") as tmp:
        wb_copy = Path(tmp) / "wbounds"
        shutil.copytree(
            WBOUNDS_DIR,
            wb_copy,
            ignore=shutil.ignore_patterns("target"),
        )

        # 1. Patch metric.rs with Metric::Mix60_33 + adaptive 1/80 W-grid
        metric_rs = wb_copy / "src" / "metric.rs"
        metric_rs.write_text(patch_metric_rs(metric_rs.read_text()))

        # 2. Patch rpp_w.rs with Mix60_33 sharp k=n concavity fix & Lean emitter
        rpp_rs = wb_copy / "src" / "rpp_w.rs"
        rpp_txt = rpp_rs.read_text()
        rpp_anchor = "        Metric::Mix70_50 => {"
        assert rpp_anchor in rpp_txt, "rpp_w.rs anchor not found"
        rpp_txt = rpp_txt.replace(
            rpp_anchor,
            '        Metric::Mix60_33 => {\n            panic!("use precompute_rpp_rad_w_cube_sharp");\n        }\n'
            + rpp_anchor,
            1,
        )
        rpp_rs.write_text(rpp_txt + "\n" + RPP_CUBE_SHARP_PATCH)

        # 3. Patch schur_w.rs with Mix60_33 match arm
        schur_rs = wb_copy / "src" / "schur_w.rs"
        schur_txt = schur_rs.read_text()
        schur_anchor = "        Metric::Mix70_100 | Metric::Mix70_50 => &["
        assert schur_anchor in schur_txt, "schur_w.rs anchor not found"
        schur_txt = schur_txt.replace(
            schur_anchor,
            "        Metric::Mix70_100 | Metric::Mix70_50 | Metric::Mix60_33 => &[",
            1,
        )
        schur_rs.write_text(schur_txt)

        # 4. Patch staged_lin.rs with Vor2D pooling + W15Sharp solver & Lean emitter
        sl_rs = wb_copy / "src" / "staged_lin.rs"
        sl_patched = patch_staged_lin_vor2d(sl_rs.read_text())
        sl_rs.write_text(sl_patched + "\n" + staged_patch)

        # 5. Wire `emit-w15-sharp` subcommand into main.rs
        main_rs = wb_copy / "src" / "main.rs"
        main_txt = main_rs.read_text()
        needle = '"pick-primes" => staged_w::run_cli_pick_primes(&args[2..]),'
        assert needle in main_txt, "Unexpected tools/wbounds/src/main.rs layout"
        dispatch = (
            needle
            + '\n        "emit-w15-sharp" => {\n'
            + "            let mut ns: Vec<usize> = Vec::new();\n"
            + '            let mut out_dir = std::path::PathBuf::from("LonelyRunner/Sieve");\n'
            + "            let mut workers = 6usize;\n"
            + "            let mut probe = false;\n"
            + "            let mut i = 2usize;\n"
            + "            while i < args.len() {\n"
            + "                match args[i].as_str() {\n"
            + '                    "--n" => { i += 1; while i < args.len() && !args[i].starts_with("--") { ns.push(args[i].parse().unwrap()); i += 1; } }\n'
            + '                    "--out-dir" => { out_dir = std::path::PathBuf::from(&args[i + 1]); i += 2; }\n'
            + '                    "--workers" => { workers = args[i + 1].parse().unwrap(); i += 2; }\n'
            + '                    "--probe" => { probe = true; i += 1; }\n'
            + '                    other => panic!("Unknown arg: {}", other),\n'
            + "                }\n"
            + "            }\n"
            + "            staged_lin::run_cli_emit_w15_sharp(&ns, &out_dir, workers, probe);\n"
            + "        },"
        )
        main_rs.write_text(main_txt.replace(needle, dispatch, 1))

        print("[emit_w15_sharp] Compiling patched lr-wbounds in scratch dir...", flush=True)
        subprocess.run(
            ["cargo", "build", "--release"],
            cwd=wb_copy,
            env=env,
            check=True,
        )
        bin_path = wb_copy / "target" / "release" / "lr-wbounds"

        cmd = [
            str(bin_path),
            "emit-w15-sharp",
            "--n",
            *[str(n) for n in ns],
            "--out-dir",
            str(args.out_dir),
            "--workers",
            str(args.workers),
        ]
        if args.probe:
            cmd.append("--probe")

        print(f"[emit_w15_sharp] Running: {' '.join(cmd)}", flush=True)
        subprocess.run(cmd, cwd=REPO_ROOT, env=env, check=True)

    print(f"[emit_w15_sharp] Done in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
