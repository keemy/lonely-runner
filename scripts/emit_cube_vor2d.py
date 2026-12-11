#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for stacked `Mix(.60, 1/3)` (`CubeRootMetricW.lean`) +
`2D-Block Voronoi` (`Voronoi2DPooling.lean`, `ρ = 1` PAV lower envelope, `CubeVor2DBridge.lean`)
Track `G` `baseLcm` Lean 4 certificates (`StagedCellsWCubeVor2D{k}.lean`).

Cleanly combines:
  1. `CubeRootMetricW.lean` (`q_cube(u) = 1 + (2/3) u^{1/3}`, `Q_max = 5/3`, `w_max = 3/5`,
     universal `M_n = 531441 (n - 6)^(n - 6) / n^n`, exact `t = u^{1/3}` two-sided `λ ≥ 0 / λ < 0`
     `CubeGridPt` dual grids, exact `t = m/M` `W_lo`/`u₀ = 1` `R++` slices
     `rppPassTableFastWCubeQ_sound`, fine `1/40` `W`-intervals),
  2. `Voronoi2DPooling.lean` (exact `L^L` for `1 ≤ L ≤ 8` + `HKZ-3` for `9 ≤ L ≤ 16` via
     denominator-free `checkPoolVor2DNat` / `checkCellRowVor2D` and optimal `ρ = 1` PAV lower
     envelope swept over `ρ ∈ {1.0, 0.98, 0.95, 0.90, 0.85, 0.793}` + raw),
  3. `CubeVor2DBridge.lean` (`lonelyRunnerPosInt_of_wcube_vor2d_tables`),
  4. Sound `mOut > 0` `deg2` relation-cell cap tables for arbitrary `k = n + 1`:
     - `k = 12..17` (`n = 11..16`): `GenumCapsDeg2Low.genumCaps{n}_deg2`
     - `k = 18` (`n = 17`): `RelationCapsDeg2.genumCaps17_deg2`
     - `k = 19..21` (`n = 18..20`): `GenumCapsDeg2High.genumCaps{n}_deg2`
     (plus optional `--caps-module` / `--caps-def` / `--caps-override` hook so `k = 19` can plug
     in `GenumCapsK19Deep` directly once landed).

Never modifies `tools/wbounds/` in the repository: compiles a temporary scratch copy of
`tools/wbounds` with the `Mix60_33 + Voronoi2D` patches in a temporary directory.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
WBOUNDS_DIR = REPO_ROOT / "tools" / "wbounds"
SIEVE_DIR = REPO_ROOT / "LonelyRunner" / "Sieve"
GENUM_CAPS_LEAN = SIEVE_DIR / "GenumCaps.lean"
GENUM_CAPS_LOW_LEAN = SIEVE_DIR / "GenumCapsLow.lean"

# Exact `GenumCapsDeg2Low` / `RelationCapsDeg2` / `GenumCapsExtra` / `GenumCapsDeg2High` tables
EXTRA_CAPS_BY_N: Dict[int, List[Tuple[int, int, int]]] = {
    11: [(4, 9, 1029)],
    12: [(4, 10, 729)],
    13: [(4, 11, 828), (5, 8, 2940)],
    14: [(5, 9, 2999), (5, 10, 3999)],
    15: [(6, 9, 29999)],
    16: [],
    17: [],
    18: [(6, 11, 36249), (6, 12, 36249)],
    19: [],
    20: [(6, 12, 35999)],
}

DEG2_OVERRIDES_BY_N: Dict[int, Dict[Tuple[int, int], int]] = {
    11: {(3, 6): 49, (4, 6): 349},
    12: {(3, 6): 45, (4, 6): 225},
    13: {(3, 5): 24, (4, 5): 0, (4, 6): 225},
    14: {(3, 6): 0, (4, 6): 133, (4, 7): 179},
    15: {(4, 7): 0},
    16: {(4, 6): 48, (5, 6): 0},
    17: {(5, 7): 531},
    18: {(5, 8): 645, (6, 8): 8499, (6, 9): 17999, (6, 10): 28149},
    19: {(6, 10): 22499},
    20: {(6, 11): 27999},
}

EXPECTED_CAP_COUNTS: Dict[int, int] = {
    11: 21,
    12: 26,
    13: 20,
    14: 26,
    15: 22,
    16: 27,
    17: 30,
    18: 34,
    19: 35,
    20: 40,
}

# (import_module, open_namespace, cap_table_expr)
CAPS_META_BY_N: Dict[int, Tuple[str, str, str]] = {
    11: ("LonelyRunner.Sieve.GenumCapsDeg2Low", "LonelyRunner.GenumCapsDeg2Low", "GenumCapsDeg2Low.genumCaps11_deg2"),
    12: ("LonelyRunner.Sieve.GenumCapsDeg2Low", "LonelyRunner.GenumCapsDeg2Low", "GenumCapsDeg2Low.genumCaps12_deg2"),
    13: ("LonelyRunner.Sieve.GenumCapsDeg2Low", "LonelyRunner.GenumCapsDeg2Low", "GenumCapsDeg2Low.genumCaps13_deg2"),
    14: ("LonelyRunner.Sieve.GenumCapsDeg2Low", "LonelyRunner.GenumCapsDeg2Low", "GenumCapsDeg2Low.genumCaps14_deg2"),
    15: ("LonelyRunner.Sieve.GenumCapsDeg2Low", "LonelyRunner.GenumCapsDeg2Low", "GenumCapsDeg2Low.genumCaps15_deg2"),
    16: ("LonelyRunner.Sieve.GenumCapsDeg2Low", "LonelyRunner.GenumCapsDeg2Low", "GenumCapsDeg2Low.genumCaps16_deg2"),
    17: ("LonelyRunner.Sieve.RelationCapsDeg2", "LonelyRunner.RelationCapsDeg2", "RelationCapsDeg2.genumCaps17_deg2"),
    18: ("LonelyRunner.Sieve.GenumCapsDeg2High", "LonelyRunner.GenumCapsDeg2High", "GenumCapsDeg2High.genumCaps18_deg2"),
    19: ("LonelyRunner.Sieve.GenumCapsDeg2High", "LonelyRunner.GenumCapsDeg2High", "GenumCapsDeg2High.genumCaps19_deg2"),
    20: ("LonelyRunner.Sieve.GenumCapsDeg2High", "LonelyRunner.GenumCapsDeg2High", "GenumCapsDeg2High.genumCaps20_deg2"),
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


def load_caps_for_n(
    n: int,
    extra_overrides: Optional[Dict[Tuple[int, int], int]] = None,
) -> List[Tuple[int, int, int]]:
    """Load exact sound `deg2` relation-cell caps matching Lean definitions bit-for-bit."""
    if n in range(11, 17):
        entries = parse_cell_cap_list(GENUM_CAPS_LOW_LEAN, f"genumCaps{n}_clean")
    elif n == 17:
        entries = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps17_clean")
    elif n == 18:
        entries = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps18_SetII")
    elif n == 19:
        entries = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps19")
    elif n == 20:
        entries = parse_cell_cap_list(GENUM_CAPS_LEAN, "genumCaps20")
    else:
        raise ValueError(f"Unsupported n={n}; expected 11..20")

    entries.extend(EXTRA_CAPS_BY_N[n])
    ovs = dict(DEG2_OVERRIDES_BY_N[n])
    if extra_overrides:
        ovs.update(extra_overrides)
    seen = set()
    merged: List[Tuple[int, int, int]] = []
    for r, a, mg in entries:
        merged.append((r, a, ovs.get((r, a), mg)))
        seen.add((r, a))
    if extra_overrides:
        for (r, a), mg in sorted(extra_overrides.items()):
            if (r, a) not in seen:
                merged.append((r, a, mg))
    if not extra_overrides:
        assert len(merged) == EXPECTED_CAP_COUNTS[n], (
            f"Expected {EXPECTED_CAP_COUNTS[n]} entries for n={n}, got {len(merged)}"
        )
    return merged


def patch_metric_rs(src: str) -> str:
    """Add `Metric::Mix60_33` (`q(u) = 1 + (2/3) u^{1/3}`, `Q_max = 5/3`, `w_max = 3/5`) to `metric.rs`."""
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
            '                panic!("Mix60_33 uses exact t = u^(1/3) grids directly")\n'
            "            }\n"
            "        }\n    }",
        ),
        (
            "                assert!(exact <= cand);\n                cand\n            }\n        }\n    }",
            "                assert!(exact <= cand);\n                cand\n            }\n"
            "            Metric::Mix60_33 => {\n"
            "                if n == 18 {\n"
            "                    BigRat::from_i128(64, 531441)\n"
            "                } else {\n"
            "                    assert!(n >= 7, \"Mix60_33 sharp_m_bracket requires n >= 7\");\n"
            "                    let num = BigUint::from_u64(531441)\n"
            "                        .mul(&BigUint::from_u64((n - 6) as u64).pow((n - 6) as u32));\n"
            "                    let den = BigUint::from_u64(n as u64).pow(n as u32);\n"
            "                    let exact = BigRat::from_big(false, num, den);\n"
            "                    let hi = exact.mul(&BigRat::from_i128(1_000_001, 1_000_000));\n"
            "                    let cand = BigRat::simplest_in_interval(&exact, &hi);\n"
            "                    assert!(exact <= cand);\n"
            "                    cand\n"
            "                }\n"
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

/// Optimal `ρ = 1.0` greatest convex minorant PAV lower envelope for `Voronoi2DPooling`.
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


RPP_CUBE_T_PATCH = r"""
/// Exact pure-rational `t = m / M` (`u = t^3`) radical table matching `CubeRootMetricW.phiCellWCubeQ`
/// & `rppPassTableFastWCubeQ` bit-for-bit (`q(t^3) = 1 + (2/3)t`, `w(t^3) = 3 t^6 / (3 + 2t)`).
pub fn precompute_rpp_rad_w_cube_t(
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
        reduce_u128(n1 * d2g + n2 * d1g, d1g * d2)
    }

    #[inline]
    fn compute_gw(wn: u128, wd: u128, nk_u: u128, wm_n: u128, wm_d: u128, hp: u128, hq: u128) -> (u128, u128) {
        let (tn, td) = add_frac(wn, wd, nk_u * wm_n, wm_d);
        if !frac_gt_u128(hp, hq, tn, td) {
            reduce_u128(wn * hq, wd * hp)
        } else {
            reduce_u128(wn * td, wd * tn)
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
                    let diff_n = rho_u * c.gw_d - c.gw_n;
                    let g1 = gcd_u128(c.qf_n, c.gw_d);
                    let g2 = gcd_u128(diff_n, c.qf_d);
                    let cn = (c.qf_n / g1) * (diff_n / g2);
                    let cd = (c.qf_d / g2) * (c.gw_d / g1);
                    if frac_gt_u128(cn, cd, best_n, best_d) {
                        best_n = cn;
                        best_d = cd;
                    }
                }
            }
            phi_by_k_rho[k][rho] = reduce_u128(best_n, best_d);
        }
    }

    for j in 1..(n - 1) {
        let j_u = j as u128;
        for rho in 2..=(j + 1) {
            let rmin = rho.min(j) as u128;
            for k in 1..=n {
                if !(k + j + 2 <= n + rho || k + j >= n) {
                    continue;
                }
                let (cap_n, cap_d) = reduce_u128(qm_n * (k as u128) * rmin, qm_d);
                let rad = if k == n {
                    (cap_n, cap_d)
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

pub fn compute_slice_cube_t(
    n: usize,
    rho_min: usize,
    m_grid: usize,
    w_lo: Q128,
    w_hi: Q128,
    shift_den: usize,
) -> Vec<RppRow> {
    let rad_cache = precompute_rpp_rad_w_cube_t(n, m_grid, w_lo, w_hi);
    let mut passing = Vec::new();
    for j in 1..(n - 1) {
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

/// Emit `section RppCubeSlices ... end RppCubeSlices` chunked by `j` so `rppPassTableFastWCubeQAux`
/// exploits maximum `(s, a)`-compression and compiles rapidly in `decide +kernel`.
pub fn emit_rpp_wcube_slices_section(
    slices: &[(usize, Q128, Q128, Vec<RppRow>)],
    m_grid: usize,
    rho_min: usize,
    shift_den: usize,
) -> String {
    let mut out = Vec::new();
    out.push("/-! ## §2b  Pure-Kernel `W`-Sliced `R++` Shift Tables (`rppPassTableFastWCubeQ_sound`) -/".to_string());
    out.push(String::new());
    out.push("section RppCubeSlices".to_string());
    out.push(String::new());
    for (sidx, (n, w_lo, w_hi, rows)) in slices.iter().enumerate() {
        let lp = w_lo.num as u64;
        let lq = w_lo.den as u64;
        let hp = w_hi.num as u64;
        let hq = w_hi.den as u64;
        let wl_lit = rat_lit(*w_lo);
        let wh_lit = rat_lit(*w_hi);
        let tbl_name = format!("rppWCube_{}_s{}", n, sidx);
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
                "    ∀ e ∈ {}, RppAllOKWCubeQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
                cname, shift_den, rho_min, m_grid, wl_lit, wh_lit
            ));
            out.push(format!(
                "  have h := rppPassTableFastWCubeQ_sound {} {} {} {} {} {} {} (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) {} (by decide +kernel)",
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
            "    ∀ e ∈ {}, RppAllOKWCubeQ {} {} e.1 e.2.1 e.2.2.1 e.2.2.2 {} ({}) ({}) := by",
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
    out.push("end RppCubeSlices".to_string());
    out.push(String::new());
    out.join("\n")
}
"""

SCHUR_CUBE_T_PATCH = r"""
/// Exact pure-`ℕ` grid verifier matching `CubeRootMetricW.checkBotGridOkCubePos` / `Neg` bit-for-bit,
/// where `GridPt.{a_num, a_den}` stores `t = u^{1/3} = tNum / tDen ∈ (0, 1]`.
pub fn check_cube_t_grid_ok(gd: &GridDataTwoSided) -> bool {
    if gd.metric != Metric::Mix60_33 || gd.grid.is_empty() || gd.n < 3 {
        return false;
    }
    if !(0 < gd.b_den && gd.b_den <= gd.b_num && 0 < gd.cb_num && 0 < gd.cb_den && 0 < gd.ci_num && 0 < gd.ci_den) {
        return false;
    }
    let n32 = gd.n as u32;
    let cb_n_num = BigUint::from_u64(gd.cb_num).pow(n32);
    let cb_n_den = BigUint::from_u64(gd.cb_den).pow(n32);
    let ci_n_num = BigUint::from_u64(gd.ci_num).pow(n32);
    let ci_n_den = BigUint::from_u64(gd.ci_den).pow(n32);

    let g0 = &gd.grid[0];
    let t0n6 = BigUint::from_u64(g0.a_num).pow(6);
    let t0d6 = BigUint::from_u64(g0.a_den).pow(6);
    if gd.is_pos {
        let lhs_ci = BigUint::from_u64(gd.ci_num).pow(5).mul(&BigUint::from_u64(gd.b_num).pow(3));
        let rhs_ci = BigUint::from_u64(gd.ci_den).pow(5).mul(&BigUint::from_u64(gd.b_den).pow(3));
        if lhs_ci > rhs_ci {
            return false;
        }
        let lhs0 = cb_n_num.mul(&t0n6).mul(&BigUint::from_u64(g0.r_num).pow(n32));
        let rhs0 = cb_n_den.mul(&t0d6).mul(&BigUint::from_u64(g0.r_den).pow(n32));
        if lhs0 > rhs0 {
            return false;
        }
    } else {
        if cb_n_num.mul(&t0n6) > cb_n_den.mul(&t0d6) {
            return false;
        }
        if ci_n_num.mul(&t0n6) > ci_n_den.mul(&t0d6) {
            return false;
        }
    }

    for g in &gd.grid {
        if !(0 < g.a_num && g.a_num <= g.a_den && 0 < g.w_den && 0 < g.r_num && 0 < g.r_den) {
            return false;
        }
        let tn = BigUint::from_u64(g.a_num);
        let td = BigUint::from_u64(g.a_den);
        let t6 = tn.pow(6);
        let d5 = td.pow(5);
        let qn = BigUint::from_u64(3 * g.a_den + 2 * g.a_num);
        let wn = g.w_num as u32;
        let wd = g.w_den as u32;
        let lhs_w = BigUint::from_u64(3).mul(&t6).mul_u64(g.w_den);
        let rhs_w = BigUint::from_u64(g.w_num).mul(&d5).mul(&qn);
        if gd.is_pos {
            if lhs_w > rhs_w {
                return false;
            }
            let lhs_r = BigUint::from_u64(gd.b_num).pow(wn).mul(&BigUint::from_u64(g.r_den).pow(wd));
            let rhs_r = BigUint::from_u64(g.r_num).pow(wd).mul(&BigUint::from_u64(gd.b_den).pow(wn));
            if lhs_r > rhs_r {
                return false;
            }
        } else {
            if rhs_w > lhs_w {
                return false;
            }
            let lhs_r = BigUint::from_u64(g.r_num).pow(wd).mul(&BigUint::from_u64(gd.b_den).pow(wn));
            let rhs_r = BigUint::from_u64(gd.b_num).pow(wn).mul(&BigUint::from_u64(g.r_den).pow(wd));
            if lhs_r > rhs_r {
                return false;
            }
        }
    }

    let last = gd.grid.last().unwrap();
    if last.a_num != last.a_den {
        return false;
    }

    for i in 0..(gd.grid.len() - 1) {
        let g1 = &gd.grid[i];
        let g2 = &gd.grid[i + 1];
        if (g1.a_num as u128) * (g2.a_den as u128) >= (g2.a_num as u128) * (g1.a_den as u128) {
            return false;
        }
        let t2n6 = BigUint::from_u64(g2.a_num).pow(6);
        let t2d6 = BigUint::from_u64(g2.a_den).pow(6);
        let q1n_pow = BigUint::from_u64(3 * g1.a_den + 2 * g1.a_num).pow(n32);
        let q1d_pow = BigUint::from_u64(3 * g1.a_den).pow(n32);
        if gd.is_pos {
            let lhs = cb_n_num.mul(&t2n6).mul(&BigUint::from_u64(g2.r_num).pow(n32)).mul(&q1d_pow);
            let rhs = cb_n_den.mul(&t2d6).mul(&BigUint::from_u64(g2.r_den).pow(n32)).mul(&q1n_pow);
            if lhs > rhs {
                return false;
            }
        } else {
            let r1n_pow = BigUint::from_u64(g1.r_num).pow(n32);
            let r1d_pow = BigUint::from_u64(g1.r_den).pow(n32);
            let lhs_b = cb_n_num.mul(&t2n6).mul(&r1d_pow).mul(&q1d_pow);
            let rhs_b = cb_n_den.mul(&t2d6).mul(&r1n_pow).mul(&q1n_pow);
            if lhs_b > rhs_b {
                return false;
            }
            let lhs_i = ci_n_num.mul(&t2n6).mul(&r1d_pow);
            let rhs_i = ci_n_den.mul(&t2d6).mul(&r1n_pow);
            if lhs_i > rhs_i {
                return false;
            }
        }
    }
    true
}

/// Build an exact-rational `t = u^{1/3}` two-sided grid directly matching `CubeRootMetricW.CubeGridPt`.
pub fn build_cube_t_grid_two_sided(
    n: usize,
    ctag: &str,
    is_pos: bool,
    b_rat: &BigRat,
    target_g: usize,
) -> GridDataTwoSided {
    let b_num = b_rat.num.to_u64().unwrap();
    let b_den = b_rat.den.to_u64().unwrap();
    let b_flt = b_rat.to_f64();
    let lam = if is_pos { b_flt.ln() } else { -b_flt.ln() };
    let nf = n as f64;
    let w_max_f = 0.6f64;

    let q_t = |t: f64| -> f64 { 1.0 + (2.0 / 3.0) * t };
    let w_t = |t: f64| -> f64 {
        let t3 = t * t * t;
        (t3 * t3) / q_t(t)
    };

    let mut cbot_true = f64::INFINITY;
    let mut cin_true = f64::INFINITY;
    for i in 1..=8000 {
        let t = (i as f64) / 8000.0;
        let vi = t.powf(-6.0 / nf) * (-lam * w_t(t)).exp();
        let vb = q_t(t) * vi;
        if vb < cbot_true {
            cbot_true = vb;
        }
        if vi < cin_true {
            cin_true = vi;
        }
    }

    let mut lo = 0.80f64;
    let mut hi = 1.0f64;
    let mut best_pts: Option<Vec<f64>> = None;
    for _ in 0..32 {
        let rho = 0.5 * (lo + hi);
        let tgt_b = rho * cbot_true;
        let tgt_i = rho * cin_true;
        let mut t_lo = 1e-4f64;
        let mut t_hi = 1.0f64;
        for _ in 0..40 {
            let tm = 0.5 * (t_lo + t_hi);
            let ok0 = if is_pos {
                tm.powf(-6.0 / nf) * (-lam * w_t(tm)).exp() >= tgt_b
            } else {
                let v = tm.powf(-6.0 / nf);
                v >= tgt_b && v >= tgt_i
            };
            if ok0 {
                t_lo = tm;
            } else {
                t_hi = tm;
            }
        }
        let mut pts = vec![t_lo];
        let mut cur = t_lo;
        let mut ok = false;
        for _ in 0..(target_g - 1) {
            let end_ok = if is_pos {
                q_t(cur) * (-lam * w_max_f).exp() >= tgt_b
            } else {
                let d_cur = (-lam * w_t(cur)).exp();
                q_t(cur) * d_cur >= tgt_b && d_cur >= tgt_i
            };
            if end_ok {
                pts.push(1.0);
                ok = true;
                break;
            }
            let mut x_lo = cur;
            let mut x_hi = 1.0f64;
            for _ in 0..40 {
                let xm = 0.5 * (x_lo + x_hi);
                let step_ok = if is_pos {
                    q_t(cur) * xm.powf(-6.0 / nf) * (-lam * w_t(xm)).exp() >= tgt_b
                } else {
                    let d_cur = (-lam * w_t(cur)).exp();
                    let xm_p = xm.powf(-6.0 / nf);
                    q_t(cur) * xm_p * d_cur >= tgt_b && xm_p * d_cur >= tgt_i
                };
                if step_ok {
                    x_lo = xm;
                } else {
                    x_hi = xm;
                }
            }
            if x_lo <= cur + 1e-9 {
                break;
            }
            pts.push(x_lo);
            cur = x_lo;
            if cur >= 1.0 - 1e-9 {
                *pts.last_mut().unwrap() = 1.0;
                ok = true;
                break;
            }
        }
        if ok {
            lo = rho;
            best_pts = Some(pts);
        } else {
            hi = rho;
        }
    }
    let best_pts = best_pts.unwrap_or_else(|| {
        (1..=target_g).map(|k| (k as f64) / (target_g as f64)).collect()
    });

    let t_scale = 4096i128;
    let m_inner = best_pts.len() - 1;
    let mut nums: Vec<i128> = Vec::with_capacity(m_inner);
    for idx in 0..m_inner {
        let max_allowed = t_scale - (m_inner - idx) as i128;
        let min_allowed = if let Some(&prev) = nums.last() { prev + 1 } else { 1 };
        let mut num = (best_pts[idx] * t_scale as f64).round() as i128;
        num = num.clamp(min_allowed, max_allowed);
        nums.push(num);
    }
    let mut t_rats: Vec<BigRat> = nums.into_iter().map(|num| BigRat::from_i128(num, t_scale)).collect();
    t_rats.push(BigRat::one());

    let mut grid: Vec<GridPt> = Vec::with_capacity(t_rats.len());
    let w_scale = 4000u64;
    let r_scale = 50000i128;
    let w_max_b = BigRat::from_i128(3, 5);

    for t_q in &t_rats {
        let tn = t_q.num.to_u64().unwrap();
        let td = t_q.den.to_u64().unwrap();
        let w_ex = BigRat::from_big(
            false,
            BigUint::from_u64(3).mul(&BigUint::from_u64(tn).pow(6)),
            BigUint::from_u64(td).pow(5).mul_u64(3 * td + 2 * tn),
        );
        let (w_q, r_q) = if *b_rat == BigRat::one() {
            let w_use = if is_pos { w_max_b.clone() } else { BigRat::zero() };
            (w_use, BigRat::one())
        } else if is_pos {
            let w_q = if *t_q == BigRat::one() {
                w_max_b.clone()
            } else {
                let ws = BigUint::from_u64(w_scale);
                let num_ceil = w_ex.num.mul(&ws).add(&w_ex.den).sub(&BigUint::one()).div_rem(&w_ex.den).0;
                BigRat::from_big(false, num_ceil, ws)
            };
            let r_approx = b_flt.powf(w_q.to_f64());
            let mut r_q = BigRat::from_i128((r_approx * r_scale as f64).ceil() as i128, r_scale);
            let wn = w_q.num.to_u64().unwrap() as u32;
            let wd = w_q.den.to_u64().unwrap() as u32;
            loop {
                let lhs = BigUint::from_u64(b_num).pow(wn).mul(&r_q.den.pow(wd));
                let rhs = r_q.num.pow(wd).mul(&BigUint::from_u64(b_den).pow(wn));
                if lhs <= rhs {
                    break;
                }
                r_q = r_q.add(&BigRat::from_i128(1, r_scale));
            }
            (w_q, r_q)
        } else {
            let w_q = if *t_q == BigRat::one() {
                w_max_b.clone()
            } else {
                let ws = BigUint::from_u64(w_scale);
                let num_floor = w_ex.num.mul(&ws).div_rem(&w_ex.den).0;
                BigRat::from_big(false, num_floor, ws)
            };
            let r_approx = b_flt.powf(w_q.to_f64());
            let mut r_q = BigRat::from_i128(((r_approx * r_scale as f64).floor() as i128).max(1), r_scale);
            let wn = w_q.num.to_u64().unwrap() as u32;
            let wd = w_q.den.to_u64().unwrap() as u32;
            loop {
                let lhs = r_q.num.pow(wd).mul(&BigUint::from_u64(b_den).pow(wn));
                let rhs = BigUint::from_u64(b_num).pow(wn).mul(&r_q.den.pow(wd));
                if lhs <= rhs {
                    break;
                }
                r_q = r_q.sub(&BigRat::from_i128(1, r_scale));
                assert!(r_q.is_pos());
            }
            (w_q, r_q)
        };
        grid.push(GridPt {
            a_num: tn,
            a_den: td,
            w_num: w_q.num.to_u64().unwrap(),
            w_den: w_q.den.to_u64().unwrap(),
            r_num: r_q.num.to_u64().unwrap(),
            r_den: r_q.den.to_u64().unwrap(),
        });
    }

    let g0 = &grid[0];
    let t0_f = (g0.a_num as f64) / (g0.a_den as f64);
    let r0_f = (g0.r_num as f64) / (g0.r_den as f64);
    let mut cb_lim = if is_pos {
        t0_f.powf(-6.0 / nf) / r0_f
    } else {
        t0_f.powf(-6.0 / nf)
    };
    let mut ci_lim = if is_pos {
        b_flt.powf(-w_max_f)
    } else {
        t0_f.powf(-6.0 / nf)
    };
    for i in 0..(grid.len() - 1) {
        let gk = &grid[i];
        let gk1 = &grid[i + 1];
        let tk = (gk.a_num as f64) / (gk.a_den as f64);
        let tk1 = (gk1.a_num as f64) / (gk1.a_den as f64);
        if is_pos {
            let rk1 = (gk1.r_num as f64) / (gk1.r_den as f64);
            let vb = q_t(tk) / tk1.powf(6.0 / nf) / rk1;
            if vb < cb_lim { cb_lim = vb; }
        } else {
            let rk = (gk.r_num as f64) / (gk.r_den as f64);
            let vb = q_t(tk) * rk / tk1.powf(6.0 / nf);
            let vi = rk / tk1.powf(6.0 / nf);
            if vb < cb_lim { cb_lim = vb; }
            if vi < ci_lim { ci_lim = vi; }
        }
    }

    let c_scale = 50000i128;
    let mut cb_q = BigRat::from_i128(((cb_lim * c_scale as f64).floor() as i128).max(1), c_scale);
    let mut ci_q = BigRat::from_i128(((ci_lim * c_scale as f64).floor() as i128).max(1), c_scale);
    if is_pos && *b_rat == BigRat::one() {
        ci_q = BigRat::one();
    }

    loop {
        let test = GridDataTwoSided {
            metric: Metric::Mix60_33,
            n,
            ctag: ctag.to_string(),
            is_pos,
            b_num,
            b_den,
            cb_num: 1,
            cb_den: 100000,
            ci_num: ci_q.num.to_u64().unwrap(),
            ci_den: ci_q.den.to_u64().unwrap(),
            grid: grid.clone(),
        };
        if check_cube_t_grid_ok(&test) {
            break;
        }
        ci_q = ci_q.sub(&BigRat::from_i128(1, c_scale));
        assert!(ci_q.is_pos());
    }
    loop {
        let gd = GridDataTwoSided {
            metric: Metric::Mix60_33,
            n,
            ctag: ctag.to_string(),
            is_pos,
            b_num,
            b_den,
            cb_num: cb_q.num.to_u64().unwrap(),
            cb_den: cb_q.den.to_u64().unwrap(),
            ci_num: ci_q.num.to_u64().unwrap(),
            ci_den: ci_q.den.to_u64().unwrap(),
            grid: grid.clone(),
        };
        if check_cube_t_grid_ok(&gd) {
            return gd;
        }
        cb_q = cb_q.sub(&BigRat::from_i128(1, c_scale));
        assert!(cb_q.is_pos());
    }
}

pub fn build_cube_t_grids_for_n(
    n: usize,
    target_g: usize,
    workers: usize,
) -> Vec<GridDataTwoSided> {
    let mut bases = two_sided_bases_for_metric(Metric::Mix60_33);
    bases.push(("p1000".to_string(), true, BigRat::from_i128(10, 1)));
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
                let gd = build_cube_t_grid_two_sided(n, tag, is_pos, br, target_g);
                assert!(check_cube_t_grid_ok(&gd));
                mux.lock().unwrap()[idx] = Some(gd);
            });
        }
    });
    res.into_iter().flatten().collect()
}
"""


def build_staged_cube_vor2d_patch(
    caps_by_n: Dict[int, List[Tuple[int, int, int]]],
    meta_by_n: Dict[int, Tuple[str, str, str]],
    cushion: float,
    fine_w: bool,
) -> str:
    cap_arms = []
    for n, entries in sorted(caps_by_n.items()):
        ent_s = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in entries)
        cap_arms.append(f"        {n} => vec![{ent_s}],")
    cap_match_rs = "\n".join(cap_arms)

    meta_arms = []
    for n, (imp_mod, open_ns, cap_expr) in sorted(meta_by_n.items()):
        meta_arms.append(f'        {n} => ("{imp_mod}", "{open_ns}", "{cap_expr}"),')
    meta_match_rs = "\n".join(meta_arms)

    fine_w_rs = "true" if fine_w else "false"

    return f"""
fn cube_vor2d_caps_entries(n: usize) -> Vec<(usize, usize, usize)> {{
    match n {{
{cap_match_rs}
        _ => panic!("cube_vor2d_caps_entries: unsupported n={{}}", n),
    }}
}}

fn cube_vor2d_caps_meta(n: usize) -> (&'static str, &'static str, &'static str) {{
    match n {{
{meta_match_rs}
        _ => panic!("cube_vor2d_caps_meta: unsupported n={{}}", n),
    }}
}}

fn cube_vor2d_ranks_for_n(n: usize) -> Vec<usize> {{
    match n {{
        11..=12 => vec![2, 3, 4, 5, 6, 7, 8],
        13..=14 => vec![3, 4, 5, 6, 7, 8],
        15..=16 => vec![4, 5, 6, 7, 8],
        17..=20 => vec![5, 6, 7, 8],
        _ => (4..=8).collect(),
    }}
}}

fn solve_track_div_wcube_vor2d(
    n: usize,
    max_j: usize,
    ranks: &[usize],
    shift_den: usize,
    m_grid: usize,
    track_name: &str,
    gmap: &BTreeMap<(usize, usize), usize>,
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
) -> (LinTrackDivResult, (usize, usize)) {{
    let metric = Metric::Mix60_33;
    let use_hkz3 = true;
    let facs = factorize_d(d_val);
    assert!(check_dvd_facs(&BigUint::from_u128(d_val), &facs));
    let eh = EvalHelpersLin::new(n);
    let m_f = mn_rat.to_f64();
    let d_big = BigUint::from_u128(d_val);
    let q_max_q = metric.q_max_q128();
    let q_max_b = metric.q_max_big();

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
        let rows = crate::rpp_w::compute_slice_cube_t(n, 2, m_grid, wl, wh, shift_den);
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
            .map(|&r| solve_two_sided_best(metric, n, r, wl, wh, grids))
            .collect();
        schur_cache.lock().unwrap().insert((wl, wh), ents.clone());
        ents
    }};

    let make_cf = |wl: Q128, wh: Q128| -> (Vec<SchurWTwoSidedEntry>, Vec<CellSpec>, Vec<CellFloatLin>) {{
        let ents = get_schur(wl, wh);
        let h_map: BTreeMap<usize, BigRat> = ents.iter().map(|e| (e.r, e.h_val.clone())).collect();
        let specs = build_cell_specs_for_interval(n, dp_cells, &h_map, sc_caps, Some(gmap));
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
        let (b, arg, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, use_hkz3);
        if b > b_rppw_only_f {{
            b_rppw_only_f = b;
            binding_cell = arg;
        }}
        fine_data.push((wl, wh, a_cap, cf));
    }}

    let mut pmin_list = pmin_lists_for_n(n, n < 17);
    if n == 20 && !pmin_list.iter().any(|(nm, _)| nm == "p_ge_211") {{
        pmin_list.insert(1, ("p_ge_211".to_string(), 211));
    }}

    let solve_iv = |cf: &[CellFloatLin],
                    a_cap: &[usize],
                    btgt: f64,
                    pdtgt: f64|
     -> (bool, f64, Vec<(f64, bool, Vec<Vec<usize>>)>) {{
        let (ok1, bf1, b_pb, pb_ch, pd_ch) = solve_interval_pb_pd(
            metric, n, max_j, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f, dmax_tab, &eh,
            use_hkz3,
        );
        if ok1 {{
            return (true, bf1, vec![(b_pb, true, pb_ch), (btgt, false, pd_ch)]);
        }}
        let (ok2, bf2, ladder) = solve_interval_ladder(
            metric, n, max_j, cf, a_cap, shift_den, btgt, pdtgt, &pdd_logs, m_f, dmax_tab, &eh,
            use_hkz3,
        );
        let mapped = ladder.into_iter().map(|(bm, ch)| (bm, false, ch)).collect();
        (ok2, bf2, mapped)
    }};

    let all_close_fine = |btgt: f64, pdtgt: f64| -> bool {{
        fine_data
            .iter()
            .all(|(_, _, a_cap, cf)| solve_iv(cf, a_cap, btgt, pdtgt).0)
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

    // Greedy interval coarsening preserving `b_tgt_f`
    let mut merged_ints: Vec<(Q128, Q128)> = Vec::new();
    let mut idx = 0usize;
    while idx < base_ints.len() {{
        let wl = base_ints[idx].0;
        let mut best_end = idx;
        for end in (idx + 1)..base_ints.len() {{
            let wh = base_ints[end].1;
            let a_cap = get_rpp(wl, wh);
            let (_, _, cf) = make_cf(wl, wh);
            let (b_rpp_m, _, _) = eval_cells_float_lin(n, &cf, &a_cap, shift_den, &eh, use_hkz3);
            if b_rpp_m > b_tgt_f - 0.02 {{
                break;
            }}
            let (ok, bfin, _) = solve_iv(&cf, &a_cap, b_tgt_f - 0.01, pd_tgt_f);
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
                let a_cap = get_rpp(wl, wh);
                let (schur_entries, specs, cf) = make_cf(wl, wh);
                let (ok, _, raw_rounds) = solve_iv(&cf, &a_cap, b_tgt_f - 0.005, pd_tgt_f);
                assert!(
                    ok && !raw_rounds.is_empty(),
                    "Stage-2 solver failed on [{{}}/{{}}, {{}}/{{}}] n={{}} {{}}",
                    wl.num, wl.den, wh.num, wh.den, n, track_name
                );

                let a_zero_vec = vec![0usize; n - 1];
                let cells_zero: Vec<LinCellRecord> = specs
                    .iter()
                    .map(|sp| evaluate_cell_exact_lin(n, sp, &a_zero_vec, shift_den, use_hkz3))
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
                        .map(|sp| evaluate_cell_exact_lin(n, sp, &chain[0], shift_den, use_hkz3))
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
                                    if let Some(dw) = try_build_dmax_witness_qmax(
                                        &q_max_b, n, j, k, a, shift_den, dmax_tab[e], mn_rat, &lam_list,
                                        &b_mid_rat,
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
                            .map(|sp| evaluate_cell_exact_lin(n, sp, a_next, shift_den, use_hkz3))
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
    verify_lin_track_div_exact_cube_vor2d(shift_den, mn_rat, grids, &td);
    (td, binding_cell)
}}

fn verify_lin_track_div_exact_cube_vor2d(
    shift_den: usize,
    mn_rat: &BigRat,
    grids: &[GridDataTwoSided],
    td: &LinTrackDivResult,
) {{
    let metric = Metric::Mix60_33;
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

    for pv in &td.prime_variants {{
        assert!(verify_log_bound_cert_sub(&td.b_target, &d_big, &pv.primes, &pv.cert_sub));
    }}
    let mut n_q = BigUint::one();
    for &p in &td.prime_variants[0].primes {{
        n_q = n_q.mul_u64(p);
    }}

    for iv in &td.intervals {{
        for se in &iv.schur_entries {{
            let gd = grid_map[se.ctag.as_str()];
            assert!(crate::schur_w::check_cube_t_grid_ok(gd));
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
                    assert!(verify_dmax_witness_qmax(
                        &q_max_b, n, dw.j, dw.k, dw.dmax, mn_rat, &dw.f_q, &dw.eta_sq,
                        &st.lam_list, &rd.b_mid, &dw.u_cert
                    ));
                    covered.insert((dw.j, dw.k));
                }}
                for pw in &st.pd_witnesses {{
                    assert!(verify_pd_witness_qmax(
                        &q_max_b, n, pw.j, pw.k, pw.a, shift_den, &st.b_prior, mn_rat,
                        &st.lam_list, &n_q, &td.facs, &pw.g_p, &pw.u_cert, &pw.pd_cert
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

pub fn emit_staged_cells_wcube_vor2d_lean(
    n: usize,
    shift_den: usize,
    mn_rat: &BigRat,
    dmax_tab: &[u64],
    cap_entries: &[(usize, usize, usize)],
    grids: &[GridDataTwoSided],
    rpp_section: &str,
    td: &LinTrackDivResult,
) -> String {{
    let k = n + 1;
    let mod_name = format!("LonelyRunner.StagedCellsWCubeVor2D{{}}", k);
    let (caps_import, caps_open, cap_table_expr) = cube_vor2d_caps_meta(n);
    let slug = format!("{{}}_G_deg2_baseLcm", n);

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.CubeVor2DBridge".to_string());
    out.push(format!("public import {{}}", caps_import));
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push(format!(
        "# Pure-Kernel Stacked `Mix(.60, 1/3)` + `2D-Block Voronoi` (`ρ = 1` PAV) + `{{}}` Certificates (`k = {{}}`, `n = {{}}`, Track `G`)",
        cap_table_expr, k, n
    ));
    out.push(String::new());
    out.push(format!(
        "Generated deterministically by `scripts/emit_cube_vor2d.py` (`k = {{}}`, `n = {{}}`).",
        k, n
    ));
    out.push("Stacks the universal cube-root speed-weight metric `Mix(.60, 1/3)` (`CubeRootMetricW.lean`,".to_string());
    out.push("`q_cube(u) = 1 + (2/3) u^{{1/3}}`, `Q_max = 5/3`, `w_max = 3/5`, exact `t = u^{{1/3}}` two-sided".to_string());
    out.push("`λ ≥ 0 / λ < 0` `H_W` dual grids, exact `t = m/M` `W_lo`/`u₀ = 1` `R++` slices".to_string());
    out.push("`rppPassTableFastWCubeQ_sound`), universal 2D-Block Voronoi lattice rounding + `HKZ-3 (γ₃³ = 2)`".to_string());
    out.push("pooling (`Voronoi2DPooling.checkCellRowVor2D`, exact `L^L` for `1 ≤ L ≤ 8` + `HKZ-3` for".to_string());
    out.push("`9 ≤ L ≤ 16`, optimal `ρ = 1` PAV lower envelope), `CubeVor2DBridge.lonelyRunnerPosInt_of_wcube_vor2d_tables`,".to_string());
    out.push(format!(
        "`{{}}`, and `Q_max = 5/3` `PddWaste` / `Dmax` Stage-2 closure.",
        cap_table_expr
    ));
    out.push(String::new());
    out.push(format!(
        "Track `G` (`{{}}`, `baseLcm`, `D = {{}}`): `B_scen = {{:.4}}`, `B_target = {{:.4}}` (`{{}}` `W`-intervals).",
        cap_table_expr, td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
    ));
    out.push("All proofs are purely kernel-checked (`decide +kernel`), cleanly parameterized on".to_string());
    out.push(format!(
        "`GenumCaps.HasRelationCellCaps {{}} {{}}`, with zero `sorry`, zero `native_decide`,",
        n, cap_table_expr
    ));
    out.push("and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.".to_string());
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
    out.push("open LonelyRunner.CubeVor2DBridge".to_string());
    out.push(format!("open {{}}", caps_open));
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

    // §1b Exact Cap-Table Audits
    out.push(format!("/-! ## §1b  Exact Cap-Table Audits (`{{}}`) -/", cap_table_expr));
    out.push(String::new());
    out.push("section CapAudits".to_string());
    out.push(String::new());
    for &(r, a, mg) in cap_entries {{
        out.push(format!(
            "theorem capAudit_{{}}_deg2_r{{}}_a{{}} : GenumCaps.cellMaxg? {{}} {{}} {{}} = some {{}} := rfl",
            n, r, a, cap_table_expr, r, a, mg
        ));
    }}
    out.push(String::new());
    out.push("end CapAudits".to_string());
    out.push(String::new());

    // Collect only the grids actually referenced
    let mut used_ctags: BTreeSet<String> = BTreeSet::new();
    for iv in &td.intervals {{
        for se in &iv.schur_entries {{
            used_ctags.insert(se.ctag.clone());
        }}
    }}

    // §2 Two-sided `t = u^{1/3}` exponential grids
    out.push("/-! ## §2  Two-Sided (`λ ≥ 0` and `λ < 0`) `t = u^{{1/3}}` Exponential Grids -/".to_string());
    out.push(String::new());
    out.push("section Grids".to_string());
    out.push(String::new());
    let grid_map: HashMap<&str, &GridDataTwoSided> =
        grids.iter().map(|g| (g.ctag.as_str(), g)).collect();
    for tag in &used_ctags {{
        let gd = grid_map[tag.as_str()];
        let g_name = format!("cubeGrid_{{}}_{{}}", n, tag);
        let ok_name = format!("cubeGridOk_{{}}_{{}}", n, tag);
        let pts: Vec<String> = gd
            .grid
            .iter()
            .map(|g| format!("⟨{{}}, {{}}, {{}}, {{}}, {{}}, {{}}⟩", g.a_num, g.a_den, g.w_num, g.w_den, g.r_num, g.r_den))
            .collect();
        out.push(format!("def {{}} : List CubeGridPt := [", g_name));
        out.push(format!("  {{}}", pts.join(",\\n  ")));
        out.push("]".to_string());
        out.push(String::new());
        let chk_fn = if gd.is_pos {{ "checkBotGridOkCubePos" }} else {{ "checkBotGridOkCubeNeg" }};
        out.push("set_option maxHeartbeats 800000 in".to_string());
        out.push(format!(
            "theorem {{}} : {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} {{}} = true := by",
            ok_name, chk_fn, n, gd.b_num, gd.b_den, gd.cb_num, gd.cb_den, gd.ci_num, gd.ci_den, g_name
        ));
        out.push("  decide +kernel".to_string());
        out.push(String::new());
    }}
    out.push("end Grids".to_string());
    out.push(String::new());

    // §2b RppCubeSlices
    out.push(rpp_section.to_string());

    // §3 Track G Staged Certificates
    out.push(format!(
        "/-! ## §3  Track `G` (`{{}}`) / Divisor `baseLcm` (`B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` intervals) -/",
        cap_table_expr, td.b_scen.to_f64(), td.b_target.to_f64(), td.intervals.len()
    ));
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
            let gd = grid_map[se.ctag.as_str()];
            let ok_name = format!("cubeGridOk_{{}}_{{}}", n, se.ctag);
            let h_s = fmt_rat_big(&se.h_val);
            let sthm = format!("schurCube_{{}}_r{{}}", islug, se.r);
            match se.kind {{
                CertKindTwoSided::DirectW {{ fac_num, fac_den }} => {{
                    out.push(format!("theorem {{}} :", sthm));
                    out.push(format!("    ∀ (u : Fin {{}} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →", n));
                    out.push(format!("      (({{}} : ℚ) : ℝ) ≤ totalWCube u → totalWCube u ≤ (({{}} : ℚ) : ℝ) →", wl_s, wh_s));
                    out.push(format!("      (({{}} : ℚ) : ℝ) * (∏ i : Fin {{}}, u i) ^ ((2 : ℝ) / (({{}} : ℕ) : ℝ)) ≤", h_s, n, n));
                    out.push(format!("        totalWCube u * ∏ j : Fin {{}}, speedWeightCube (u ⟨{{}} + j.1, by omega⟩) := by", n - se.r, se.r));
                    if gd.is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_cube_pos_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, fac_num, fac_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_cube_neg_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (e_min_num := {{}}) (e_min_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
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
                    if gd.is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_cube_pos_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_cube_neg_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_hi_num := {{}}) (R_hi_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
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
                                "checkDmaxWitnessCellRowCubeQ {{}} {{}} dmaxTabCube_{{}} sharpMCube_{{}} B_target_{{}} {{}}",
                                shift_den, n, n, n, slug, lam_name
                            ),
                            st.dmax_witnesses.len(),
                            12,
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
                                "checkPddWitnessRowCubeQ {{}} {{}} {{}} sharpMCube_{{}} {{}} NQ_{{}} facs_{{}}",
                                shift_den, n, bp_name, n, lam_name, slug, slug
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
        out.push(format!(
            "/-- End-to-end `LonelyRunnerPosInt {{}}` stacked `Mix(.60, 1/3)` + `2D-Block Voronoi` (`ρ = 1` PAV) + `{{}}` Stage-2-CLOSED endpoint for `G_deg2/baseLcm/{{}}`",
            n, cap_table_expr, pv.name
        ));
        out.push(format!(
            "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`), cleanly parameterized on `GenumCaps.HasRelationCellCaps {{}} {{}}`. -/",
            td.divisor_d, td.b_scen.to_f64(), td.b_target.to_f64(), pv.primes.len(), pv.primes[0], pv.primes.last().unwrap(), n, cap_table_expr
        ));
        out.push(format!("theorem lonelyRunnerPosInt_WCubeVor2D_{{}}", pslug));
        out.push(format!("    (_hgen : GenumCaps.HasRelationCellCaps {{}} {{}})", n, cap_table_expr));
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
            "  exact lonelyRunnerPosInt_of_wcube_vor2d_tables (by omega) {{}} B_target_{{}} B_scen_{{}} {{}} B_target_{{}} primes_{{}} {{}} {{}} {{}} {{}} modulus_{{}} primes_{{}}_primeCert_ok le_rfl B_scen_le_target_{{}} {{}}_cover {{}}_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂",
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

pub fn run_cli_emit_cube_vor2d(
    ns: &[usize],
    out_dir: &Path,
    single_out: Option<&Path>,
    workers: usize,
    probe_only: bool,
) {{
    let metric = Metric::Mix60_33;
    let shift_den = 256usize;
    let m_grid = 512usize;
    let sc_caps_all = parse_sc_caps_lean(Path::new("LonelyRunner/Sieve/RelationCapsCore.lean"), ns);

    for &n in ns {{
        let tn = Instant::now();
        let ranks = cube_vor2d_ranks_for_n(n);
        let max_j = n - 4;
        let mn_rat = metric.sharp_m_bracket(n);
        let dmax_tab = exact_d_max_table(n);
        let grid_pts = metric.w_grid_for_n(n, {fine_w_rs});
        let base_ints: Vec<(Q128, Q128)> = grid_pts.windows(2).map(|w| (w[0], w[1])).collect();

        let grids = crate::schur_w::build_cube_t_grids_for_n(n, 40, workers);
        let mut dp_cells = Vec::new();
        for &r in &ranks {{
            for a_supp in (r + 1)..=n {{
                let mp = (max_surviving_prod_dp(n, r, a_supp) as u128).min(g_full(r, a_supp)) as usize;
                if mp > 0 {{
                    dp_cells.push((r, a_supp, mp));
                }}
            }}
        }}
        let sc_caps_n = sc_caps_all.get(&n).cloned().unwrap_or_default();
        let cap_entries = cube_vor2d_caps_entries(n);
        let gm: BTreeMap<(usize, usize), usize> = cap_entries.iter().map(|&(r, a, mg)| ((r, a), mg)).collect();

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
                        let rows = crate::rpp_w::compute_slice_cube_t(n, 2, m_grid, wl, wh, shift_den);
                        let avec = rpp_avec_from_rows(n, max_j, &rows);
                        rpp_cache.lock().unwrap().insert((wl, wh), avec);
                        let ents: Vec<SchurWTwoSidedEntry> = ranks
                            .iter()
                            .map(|&r| solve_two_sided_best(metric, n, r, wl, wh, &grids))
                            .collect();
                        schur_cache.lock().unwrap().insert((wl, wh), ents);
                    }});
                }}
            }});
        }}

        let (td, bind) = solve_track_div_wcube_vor2d(
            n,
            max_j,
            &ranks,
            shift_den,
            m_grid,
            "G_deg2",
            &gm,
            "baseLcm",
            base_lcm(n),
            &base_ints,
            &grids,
            &dp_cells,
            &sc_caps_n,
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
            "SUMMARY n={{}} k={{}} track=G_deg2 D={{}} rppW={{:.4}} b_scen={{:.4}} b_target={{:.4}} b_scen_rat={{}} b_target_rat={{}} ints={{}} rows={{}} bind=({{}},{{}}) dmax={{}} pd={{}} p0={{}} [..{{}}]",
            n,
            n + 1,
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
                let rows = crate::rpp_w::compute_slice_cube_t(n, 2, m_grid, wl, wh, shift_den);
                rpp_slices.push((n, wl, wh, rows));
            }}
            let rpp_section = crate::rpp_w::emit_rpp_wcube_slices_section(&rpp_slices, m_grid, 2, shift_den);
            let lean_src = emit_staged_cells_wcube_vor2d_lean(
                n,
                shift_den,
                &mn_rat,
                &dmax_tab,
                &cap_entries,
                &grids,
                &rpp_section,
                &td,
            );
            let target_path = if ns.len() == 1 {{
                if let Some(p) = single_out {{
                    p.to_path_buf()
                }} else {{
                    out_dir.join(format!("StagedCellsWCubeVor2D{{}}.lean", n + 1))
                }}
            }} else {{
                out_dir.join(format!("StagedCellsWCubeVor2D{{}}.lean", n + 1))
            }};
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


def parse_overrides(raw_list: List[str]) -> Dict[Tuple[int, int], int]:
    out: Dict[Tuple[int, int], int] = {}
    for item in raw_list:
        parts = item.split(",")
        if len(parts) != 3:
            raise ValueError(f"Expected r,a,maxg override, got {item!r}")
        out[(int(parts[0]), int(parts[1]))] = int(parts[2])
    return out


def main() -> None:
    ap = argparse.ArgumentParser(
        description=(
            "Emit stacked Mix(.60, 1/3) + 2D-Voronoi (PAV 1.0) Track G baseLcm Lean 4 "
            "certificates (StagedCellsWCubeVor2D{k}.lean) for arbitrary k = n + 1."
        )
    )
    ap.add_argument(
        "--k",
        type=int,
        nargs="+",
        default=None,
        help="Runner counts k in 12..21 (overrides --n; default: [18, 20, 21])",
    )
    ap.add_argument(
        "--n",
        type=int,
        nargs="+",
        default=None,
        help="Dimension n = k - 1 in 11..20",
    )
    ap.add_argument(
        "--cushion",
        type=float,
        default=0.032,
        help="B_target slack above b_plan (default: 0.032)",
    )
    ap.add_argument(
        "--fine-w",
        action="store_true",
        default=True,
        help="Use 1/40 W-grid refinement around peak [0.85, 2.60] (default: enabled)",
    )
    ap.add_argument(
        "--coarse-w",
        action="store_true",
        help="Disable 1/40 fine W-grid refinement (use 1/20 W-grid)",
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
        help="Solve and print summary tables without writing Lean files",
    )
    ap.add_argument(
        "--out-dir",
        type=Path,
        default=SIEVE_DIR,
        help="Output directory for StagedCellsWCubeVor2D{k}.lean (default: LonelyRunner/Sieve)",
    )
    ap.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Explicit output Lean path (only when emitting a single k/n)",
    )
    ap.add_argument(
        "--caps-module",
        type=str,
        default=None,
        help="Optional custom Lean import module for single-k cap table (e.g. LonelyRunner.Sieve.GenumCapsK19Deep)",
    )
    ap.add_argument(
        "--caps-open",
        type=str,
        default=None,
        help="Optional namespace to open for custom cap table (e.g. LonelyRunner.GenumCapsK19Deep)",
    )
    ap.add_argument(
        "--caps-def",
        type=str,
        default=None,
        help="Optional qualified cap table expression (e.g. GenumCapsK19Deep.genumCaps18_deep)",
    )
    ap.add_argument(
        "--caps-override",
        type=str,
        action="append",
        default=[],
        help="Optional cell cap override r,a,maxg (repeatable; applies to single-k run)",
    )
    args = ap.parse_args()

    if args.k is not None:
        ns = [k - 1 for k in args.k]
    elif args.n is not None:
        ns = list(args.n)
    else:
        ns = [17, 19, 20]  # k = 18, 20, 21

    for n in ns:
        if n not in range(11, 21):
            raise SystemExit(f"Unsupported n={n} (k={n+1}); expected n in 11..20 (k in 12..21)")

    if args.out is not None and len(ns) != 1:
        raise SystemExit("--out can only be used when emitting a single k/n")

    extra_overrides = parse_overrides(args.caps_override) if args.caps_override else None
    if (args.caps_module or args.caps_open or args.caps_def or extra_overrides) and len(ns) != 1:
        raise SystemExit("Custom --caps-* flags require a single k/n")

    fine_w = not args.coarse_w
    t0 = time.time()

    caps_by_n: Dict[int, List[Tuple[int, int, int]]] = {}
    meta_by_n: Dict[int, Tuple[str, str, str]] = {}
    for n in ns:
        caps_by_n[n] = load_caps_for_n(n, extra_overrides=extra_overrides)
        imp_mod, open_ns, cap_expr = CAPS_META_BY_N[n]
        if args.caps_module:
            imp_mod = args.caps_module
        if args.caps_open:
            open_ns = args.caps_open
        if args.caps_def:
            cap_expr = args.caps_def
        meta_by_n[n] = (imp_mod, open_ns, cap_expr)
        print(
            f"[emit_cube_vor2d] Loaded {len(caps_by_n[n])} sound mOut>0 caps for n={n} (k={n+1}) [{cap_expr}]",
            flush=True,
        )

    staged_patch = build_staged_cube_vor2d_patch(
        caps_by_n=caps_by_n,
        meta_by_n=meta_by_n,
        cushion=args.cushion,
        fine_w=fine_w,
    )

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="lr_wbounds_cube_vor2d_") as tmp:
        wb_copy = Path(tmp) / "wbounds"
        shutil.copytree(
            WBOUNDS_DIR,
            wb_copy,
            ignore=shutil.ignore_patterns("target"),
        )

        # 1. Patch metric.rs with Metric::Mix60_33
        metric_rs = wb_copy / "src" / "metric.rs"
        metric_rs.write_text(patch_metric_rs(metric_rs.read_text()))

        # 2. Patch rpp_w.rs with Mix60_33 match arm + exact t = m/M R++ solver & Lean emitter
        rpp_rs = wb_copy / "src" / "rpp_w.rs"
        rpp_txt = rpp_rs.read_text()
        rpp_anchor = "        Metric::Mix70_50 => {"
        assert rpp_anchor in rpp_txt, "rpp_w.rs anchor not found"
        rpp_txt = rpp_txt.replace(
            rpp_anchor,
            '        Metric::Mix60_33 => {\n            panic!("use precompute_rpp_rad_w_cube_t");\n        }\n'
            + rpp_anchor,
            1,
        )
        rpp_rs.write_text(rpp_txt + "\n" + RPP_CUBE_T_PATCH)

        # 3. Patch schur_w.rs with Mix60_33 bases + exact t = u^{1/3} two-sided grid builder + checker
        schur_rs = wb_copy / "src" / "schur_w.rs"
        schur_txt = schur_rs.read_text()
        schur_anchor = "        Metric::Mix70_100 | Metric::Mix70_50 => &["
        assert schur_anchor in schur_txt, "schur_w.rs anchor not found"
        schur_txt = schur_txt.replace(
            schur_anchor,
            "        Metric::Mix70_100 | Metric::Mix70_50 | Metric::Mix60_33 => &[",
            1,
        )
        schur_rs.write_text(schur_txt + "\n" + SCHUR_CUBE_T_PATCH)

        # 4. Patch staged_lin.rs with Voronoi2D pooling (vor2dCert16 + PAV 1.0) & Cube+Vor2D emitter
        sl_rs = wb_copy / "src" / "staged_lin.rs"
        sl_patched = patch_staged_lin_vor2d(sl_rs.read_text())
        sl_rs.write_text(sl_patched + "\n" + staged_patch)

        # 5. Wire `emit-cube-vor2d` subcommand into main.rs
        main_rs = wb_copy / "src" / "main.rs"
        main_txt = main_rs.read_text()
        needle = '"pick-primes" => staged_w::run_cli_pick_primes(&args[2..]),'
        assert needle in main_txt, "Unexpected tools/wbounds/src/main.rs layout"
        dispatch = (
            needle
            + '\n        "emit-cube-vor2d" => {\n'
            + "            let mut ns: Vec<usize> = Vec::new();\n"
            + '            let mut out_dir = std::path::PathBuf::from("LonelyRunner/Sieve");\n'
            + "            let mut single_out: Option<std::path::PathBuf> = None;\n"
            + "            let mut workers = 6usize;\n"
            + "            let mut probe = false;\n"
            + "            let mut i = 2usize;\n"
            + "            while i < args.len() {\n"
            + "                match args[i].as_str() {\n"
            + '                    "--n" => { i += 1; while i < args.len() && !args[i].starts_with("--") { ns.push(args[i].parse().unwrap()); i += 1; } }\n'
            + '                    "--out-dir" => { out_dir = std::path::PathBuf::from(&args[i + 1]); i += 2; }\n'
            + '                    "--out" => { single_out = Some(std::path::PathBuf::from(&args[i + 1])); i += 2; }\n'
            + '                    "--workers" => { workers = args[i + 1].parse().unwrap(); i += 2; }\n'
            + '                    "--probe" => { probe = true; i += 1; }\n'
            + '                    other => panic!("Unknown arg: {}", other),\n'
            + "                }\n"
            + "            }\n"
            + "            staged_lin::run_cli_emit_cube_vor2d(&ns, &out_dir, single_out.as_deref(), workers, probe);\n"
            + "        },"
        )
        main_rs.write_text(main_txt.replace(needle, dispatch, 1))

        print("[emit_cube_vor2d] Compiling patched lr-wbounds in scratch dir...", flush=True)
        subprocess.run(
            ["cargo", "build", "--release"],
            cwd=wb_copy,
            env=env,
            check=True,
        )
        bin_path = wb_copy / "target" / "release" / "lr-wbounds"

        cmd = [
            str(bin_path),
            "emit-cube-vor2d",
            "--n",
            *[str(n) for n in ns],
            "--out-dir",
            str(args.out_dir),
            "--workers",
            str(args.workers),
        ]
        if args.out is not None:
            cmd.extend(["--out", str(args.out)])
        if args.probe:
            cmd.append("--probe")

        print(f"[emit_cube_vor2d] Running: {' '.join(cmd)}", flush=True)
        subprocess.run(cmd, cwd=REPO_ROOT, env=env, check=True)

    print(f"[emit_cube_vor2d] Done in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
