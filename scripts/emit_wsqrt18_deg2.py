#!/usr/bin/env python3
"""Deterministic pure-kernel emitter for `LonelyRunner/Sieve/StagedCellsWSqrt18Deg2.lean`.

Wires `RelationCapsDeg2.genumCaps17_deg2` (`(17, 5, 7) maxg <= 531`, or a tighter
certified `--maxg` if provided) into stacked `Mix(.70, .50)` (`q_sqrt(u) = 1 + (3/7)√u`)
+ `HKZ-3 (γ₃³ = 2)` + `BT#4a` Stage-2-CLOSED Lean 4 certificates.

Reuses 100% of the already-kernel-verified `sharpMSqrt_17`, `dmaxTabSqrt_17`, all 12
`sqrtGridOk_17_*` two-sided grids, and all 19 `W`-interval `rppWSqrt_17_s*` shift tables
from `LonelyRunner.Sieve.StagedCellsWSqrt18` via `public import`, so zero grids or R++
slices are duplicated and every Schur / R++ bound matches `StagedCellsWSqrt18` bit-for-bit.

Never modifies `tools/wbounds/` in the repository: compiles a temporary copy of
`tools/wbounds` with the `WSqrt18Deg2` emitter patch in a scratch build directory.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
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
WSQRT18_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "StagedCellsWSqrt18.lean"
GENUM_CAPS_JSON = REPO_ROOT / "tools" / "genum" / "genum_caps_k18_k21.json"
DEFAULT_OUT = REPO_ROOT / "LonelyRunner" / "Sieve" / "StagedCellsWSqrt18Deg2.lean"


def parse_q_expr(expr: str) -> Fraction:
    expr = expr.strip()
    while expr.startswith("(") and expr.endswith(")"):
        depth = 0
        balanced = True
        for i, ch in enumerate(expr):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            if depth == 0 and i < len(expr) - 1:
                balanced = False
                break
        if balanced:
            expr = expr[1:-1].strip()
        else:
            break
    m = re.fullmatch(r"\(\s*(\d+)\s*:\s*ℚ\s*\)\s*/\s*(\d+)", expr)
    if m:
        return Fraction(int(m.group(1)), int(m.group(2)))
    m = re.fullmatch(r"(\d+)\s*:\s*ℚ", expr)
    if m:
        return Fraction(int(m.group(1)), 1)
    raise ValueError(f"Cannot parse rational expr: {expr!r}")


def parse_existing_wsqrt18(
    path: Path,
) -> Tuple[
    List[Tuple[str, bool, int, int, int, int, int, int]],
    List[Tuple[Fraction, Fraction, List[int]]],
]:
    """Parse exact kernel-verified `sqrtGridOk_17_*` parameters and `rppWSqrt_17_s*` shift vectors."""
    txt = path.read_text()

    # 1. Exact 12 proved two-sided grids from `StagedCellsWSqrt18.lean`
    grids: List[Tuple[str, bool, int, int, int, int, int, int]] = []
    gpat = re.compile(
        r"theorem sqrtGridOk_17_([a-z0-9_]+)\s*:\s*"
        r"(checkBotGridOkSqrtPos|checkBotGridOkSqrtNeg)\s+17\s+"
        r"(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+sqrtGrid_17_\1\s*=\s*true"
    )
    for m in gpat.finditer(txt):
        tag = m.group(1)
        is_pos = (m.group(2) == "checkBotGridOkSqrtPos")
        nums = tuple(int(m.group(i)) for i in range(3, 9))
        grids.append((tag, is_pos, *nums))
    assert len(grids) >= 12, f"Expected >= 12 grids, found {len(grids)}"

    # 2. Parse all 29 proved `rppWSqrt_17_s<idx>` slices -> (w_lo, w_hi, a_cap[1..13])
    # First collect all chunks `def rppWSqrt_17_s<idx>_c<c> : ... := [...]`
    slice_rows: Dict[int, List[Tuple[int, int, int, int]]] = {}
    cpat = re.compile(
        r"def rppWSqrt_17_s(\d+)_c\d+\s*:\s*List \(ℕ × ℕ × ℕ × ℕ\)\s*:=\s*\n\s*\[([^\]]+)\]",
        re.S,
    )
    for m in cpat.finditer(txt):
        sidx = int(m.group(1))
        rows = [
            tuple(int(x) for x in tup)
            for tup in re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", m.group(2))
        ]
        slice_rows.setdefault(sidx, []).extend(rows)

    slice_map: Dict[Tuple[Fraction, Fraction], List[int]] = {}
    spat = re.compile(
        r"theorem rppWSqrt_17_s(\d+)_pass\s*:\s*\n\s*∀ e ∈ rppWSqrt_17_s\1,\s*"
        r"RppAllOKWSqrtQ 256 2 e\.1 e\.2\.1 e\.2\.2\.1 e\.2\.2\.2 512\s+"
        r"(\([^\n]+?\))\s+(\([^\n]+?\))\s*:= by"
    )
    for m in spat.finditer(txt):
        sidx = int(m.group(1))
        wl = parse_q_expr(m.group(2))
        wh = parse_q_expr(m.group(3))
        rows = slice_rows[sidx]
        by_j: Dict[int, int] = {}
        for nn, j, s, a in rows:
            assert nn == 17
            by_j[j] = min(by_j[j], a) if j in by_j else a
        avec = [by_j.get(j, 0) for j in range(1, 14)]  # max_j = 17 - 4 = 13
        slice_map[(wl, wh)] = avec

    # 3. Extract the contiguous 19-interval partition of Track_17_G_baseLcm from `tables_17_G_baseLcm`
    tm = re.search(r"def tables_17_G_baseLcm\s*:\s*List WIntervalCellsLinHkz3\s*:=\s*\[(.*?)\]", txt, re.S)
    assert tm is not None, "Could not find tables_17_G_baseLcm"
    part_ints: List[Tuple[Fraction, Fraction, List[int]]] = []
    for line in tm.group(1).splitlines():
        m = re.search(r"⟨([^,]+),\s*([^,]+),\s*cells_17_G_baseLcm_i\d+⟩", line)
        if m:
            wl = parse_q_expr(m.group(1))
            wh = parse_q_expr(m.group(2))
            assert (wl, wh) in slice_map, f"Missing Rpp slice for [{wl}, {wh}]"
            part_ints.append((wl, wh, slice_map[(wl, wh)]))
    assert len(part_ints) == 19, f"Expected 19 intervals, got {len(part_ints)}"
    # Verify contiguity from 7/10 to 119/10
    assert part_ints[0][0] == Fraction(7, 10)
    assert part_ints[-1][1] == Fraction(119, 10)
    for i in range(len(part_ints) - 1):
        assert part_ints[i][1] == part_ints[i + 1][0]
    return grids, part_ints


def load_n17_cap_entries(maxg_5_7: int) -> List[Tuple[int, int, int]]:
    """Return sorted 30-cell `n = 17` cap list matching `RelationCapsDeg2.genumCaps17_deg2`."""
    data = json.loads(GENUM_CAPS_JSON.read_text())
    entries: List[Tuple[int, int, int]] = []
    for c in data["n17"]["cells"]:
        r = int(c["r"])
        a = int(c["a"])
        mg = int(c["maxg"])
        if r == 5 and a == 7:
            mg = maxg_5_7
        entries.append((r, a, mg))
    return entries


def build_rust_patch(
    grids: List[Tuple[str, bool, int, int, int, int, int, int]],
    part_ints: List[Tuple[Fraction, Fraction, List[int]]],
    maxg_5_7: int,
    cap_entries: List[Tuple[int, int, int]],
) -> str:
    """Generate Rust code appended to copied `staged_lin.rs`."""
    grids_rs_lines = []
    for tag, is_pos, bn, bd, cbn, cbd, cin, cid in grids:
        grids_rs_lines.append(
            f'        GridDataTwoSided {{ metric: Metric::Mix70_50, n: 17, ctag: "{tag}".to_string(), '
            f'is_pos: {"true" if is_pos else "false"}, b_num: {bn}, b_den: {bd}, '
            f'cb_num: {cbn}, cb_den: {cbd}, ci_num: {cin}, ci_den: {cid}, grid: Vec::new() }},'
        )
    grids_rs = "\n".join(grids_rs_lines)

    part_rs_lines = []
    for wl, wh, avec in part_ints:
        avec_s = ", ".join(str(a) for a in avec)
        part_rs_lines.append(
            f"        (Q128::new({wl.numerator}, {wl.denominator}), Q128::new({wh.numerator}, {wh.denominator}), vec![{avec_s}]),"
        )
    part_rs = "\n".join(part_rs_lines)

    caps_rs = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in cap_entries)
    cap_table_expr = (
        "RelationCapsDeg2.genumCaps17_deg2"
        if maxg_5_7 == 531
        else "genumCaps17_deg2_tight"
    )

    return f"""
pub fn emit_staged_cells_wsqrt18_deg2_lean(
    n: usize,
    shift_den: usize,
    grids: &[GridDataTwoSided],
    td: &LinTrackDivResult,
) -> String {{
    let cap_entries: &[(usize, usize, usize)] = &[{caps_rs}];
    let maxg_5_7: usize = {maxg_5_7};
    let cap_table_expr: &str = "{cap_table_expr}";

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.SqrtMetricW".to_string());
    out.push("public import LonelyRunner.Sieve.StagedCellsWSqrt18".to_string());
    out.push("public import LonelyRunner.Sieve.RelationCapsDeg2".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push(format!(
        "# Pure-Kernel Stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` + `RelationCapsDeg2` (`(17, 5, 7) ≤ {{}}`) Certificates (`k = 18`, `n = 17`)",
        maxg_5_7
    ));
    out.push(String::new());
    out.push(format!(
        "Generated deterministically by `scripts/emit_wsqrt18_deg2.py --maxg {{}}`.",
        maxg_5_7
    ));
    out.push(format!(
        "Wires the exact `mOut = 10` degree-2 / parity-collision Ternary-Riesz SOS cap `(17, 5, 7) maxg ≤ {{}}`",
        maxg_5_7
    ));
    out.push("(`LonelyRunner.RelationCapsDeg2.genumCaps17_deg2`) into stacked `Mix(.70, .50)`".to_string());
    out.push("(`q_sqrt(u) = 1 + (3/7)√u`, `Q_max = 10/7`, `w_max = 7/10`), `HKZ-3 (γ₃³ = 2)` DP (`checkPoolHKZ3Nat`),".to_string());
    out.push("and `Q_max = 10/7` `PddWaste` / `Dmax` Stage-2 closure, reusing `sharpMSqrt_17`, `dmaxTabSqrt_17`,".to_string());
    out.push("all 12 `sqrtGridOk_17_*` grids, and all 19 `rppWSqrt_17_s*` slices from `LonelyRunner.Sieve.StagedCellsWSqrt18`.".to_string());
    out.push(String::new());
    out.push(format!(
        "Track `G` (`baseLcm`, `D = 12252240`): `B_scen = {{:.4}}`, `B_target = {{:.4}}` (`{{}}` `W`-intervals).",
        td.b_scen.to_f64(),
        td.b_target.to_f64(),
        td.intervals.len()
    ));
    out.push("All proofs are purely kernel-checked (`decide +kernel`), cleanly parameterized on".to_string());
    out.push(format!(
        "`GenumCaps.HasRelationCellCaps 17 {{}}`, with zero `sorry`, zero `native_decide`,",
        cap_table_expr
    ));
    out.push("and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push("namespace LonelyRunner.StagedCellsWSqrt18Deg2".to_string());
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner.Staged".to_string());
    out.push("open LonelyRunner.PddWaste".to_string());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    out.push("open LonelyRunner.Hkz3Pooling".to_string());
    out.push("open LonelyRunner.GenumCapsExtra".to_string());
    out.push("open LonelyRunner.SqrtMetricW".to_string());
    out.push("open LonelyRunner.StagedCellsWSqrt18".to_string());
    out.push("open LonelyRunner.RelationCapsDeg2".to_string());
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());

    if maxg_5_7 != 531 {{
        out.push("/-! ## §1a  Tightened Deg-2 Relation-Cell Cap Table (`(17, 5, 7) ≤ maxg`) -/".to_string());
        out.push(String::new());
        out.push("def genumCaps17_deg2_tight : List GenumCaps.CellCapEntry :=".to_string());
        out.push("  RelationCapsDeg2.genumCaps17_deg2.map fun e =>".to_string());
        out.push(format!(
            "    if e.r == 5 && e.a == 7 then {{{{ e with maxg := {{}} }}}} else e",
            maxg_5_7
        ));
        out.push(String::new());
    }}

    out.push("/-! ## §1  Exact Cap-Table Audits (`RelationCapsDeg2`) -/".to_string());
    out.push(String::new());
    out.push("section CapAudits".to_string());
    out.push(String::new());
    for &(r, a, mg) in cap_entries {{
        out.push(format!(
            "theorem capAudit_17_deg2_r{{}}_a{{}} : GenumCaps.cellMaxg? {{}} {{}} {{}} = some {{}} := rfl",
            r, a, cap_table_expr, r, a, mg
        ));
    }}
    out.push(String::new());
    out.push("end CapAudits".to_string());
    out.push(String::new());

    let grid_map: HashMap<&str, &GridDataTwoSided> =
        grids.iter().map(|g| (g.ctag.as_str(), g)).collect();

    let slug = "17_G_deg2_baseLcm";
    out.push(format!(
        "/-! ## §2  Track `G` (`RelationCapsDeg2`, `(5, 7) ≤ {{}}`) / Divisor `baseLcm` (`B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` intervals) -/",
        maxg_5_7,
        td.b_scen.to_f64(),
        td.b_target.to_f64(),
        td.intervals.len()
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

    let facs_s: Vec<String> = td
        .facs
        .iter()
        .map(|(p, e)| format!("({{}}, {{}})", p, e))
        .collect();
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
            let ok_name = format!("sqrtGridOk_17_{{}}", se.ctag);
            let h_s = fmt_rat_big(&se.h_val);
            let sthm = format!("schurSqrt_{{}}_r{{}}", islug, se.r);
            match se.kind {{
                CertKindTwoSided::DirectW {{ fac_num, fac_den }} => {{
                    out.push(format!("theorem {{}} :", sthm));
                    out.push(format!(
                        "    ∀ (u : Fin {{}} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →",
                        n
                    ));
                    out.push(format!(
                        "      (({{}} : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (({{}} : ℚ) : ℝ) →",
                        wl_s, wh_s
                    ));
                    out.push(format!(
                        "      (({{}} : ℚ) : ℝ) * (∏ i : Fin {{}}, u i) ^ ((2 : ℝ) / (({{}} : ℕ) : ℝ)) ≤",
                        h_s, n, n
                    ));
                    out.push(format!(
                        "        totalWSqrt u * ∏ j : Fin {{}}, speedWeightSqrt (u ⟨{{}} + j.1, by omega⟩) := by",
                        n - se.r,
                        se.r
                    ));
                    if gd.is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_sqrt_pos_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, fac_num, fac_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact direct_W_sqrt_neg_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (e_min_num := {{}}) (e_min_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
                            n, se.r, wl_s, wh_s, h_s, fac_num, fac_den, ok_name
                        ));
                    }}
                    out.push(String::new());
                }}
                CertKindTwoSided::SchurWJensen {{
                    u0_num,
                    u0_den,
                    s2_num,
                    s2_den,
                    r_end_num,
                    r_end_den,
                }} => {{
                    out.push(format!("theorem {{}} :", sthm));
                    out.push(format!(
                        "    ∀ (u : Fin {{}} → ℝ), u 0 = 1 → (∀ i, 0 < u i ∧ u i ≤ 1) →",
                        n
                    ));
                    out.push(format!(
                        "      (({{}} : ℚ) : ℝ) ≤ totalWSqrt u → totalWSqrt u ≤ (({{}} : ℚ) : ℝ) →",
                        wl_s, wh_s
                    ));
                    out.push(format!(
                        "      (({{}} : ℚ) : ℝ) * (∏ i : Fin {{}}, u i) ^ ((2 : ℝ) / (({{}} : ℕ) : ℝ)) ≤",
                        h_s, n, n
                    ));
                    out.push(format!(
                        "        (∑ i : Fin {{}}, u i ^ 2) * ∏ j : Fin {{}}, speedWeightSqrt (u ⟨{{}} + 1 + j.1, by omega⟩) := by",
                        n,
                        n - 1 - se.r,
                        se.r
                    ));
                    if gd.is_pos {{
                        out.push("  intro u hu0 hu hWlo _hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_sqrt_pos_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_lo_num := {{}}) (R_lo_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo",
                            n, se.r, wl_s, h_s, u0_num, u0_den, s2_num, s2_den, r_end_num, r_end_den, ok_name
                        ));
                    }} else {{
                        out.push("  intro u hu0 hu hWlo hWhi".to_string());
                        out.push(format!(
                            "  exact schur_W_jensen_sqrt_neg_of_grid (n := {{}}) (r := {{}}) (by omega) (by omega) (by omega) (W_lo := {{}}) (W_hi := {{}}) (H_val := {{}}) (t0Num := {{}}) (t0Den := {{}}) (s2_lo_num := {{}}) (s2_lo_den := {{}}) (R_hi_num := {{}}) (R_hi_den := {{}}) {{}} (by decide +kernel) u hu0 hu hWlo hWhi",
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
            &format!("checkCellRowHkz3 {{}} B_scen_{{}}", n, slug),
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
                        &format!("checkCellRowHkz3 {{}} {{}}", n, bp_name),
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
                        out.push(format!(
                            "def {{}} : List GcdShiftGen.DmaxWitness := [",
                            dw_name
                        ));
                        let dwrows: Vec<String> = st.dmax_witnesses.iter().map(fmt_dmax_wit_lean).collect();
                        out.push(dwrows.join(",\\n"));
                        out.push("]".to_string());
                        out.push(String::new());
                        emit_pred_list_split(
                            &mut out,
                            &format!("{{}}_ok", dw_name),
                            &dw_name,
                            &format!(
                                "checkDmaxWitnessCellRowLinQ {{}} {{}} dmaxTabSqrt_17 sharpMSqrt_17 B_target_{{}} {{}}",
                                shift_den, n, slug, lam_name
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
                                "checkPddWitnessRowLinQ {{}} {{}} {{}} sharpMSqrt_17 {{}} NQ_{{}} facs_{{}}",
                                shift_den, n, bp_name, lam_name, slug, slug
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
    out.push(format!(
        "    checkWCoverLin {{}} ({{}}.map fun t => (t.lo, t.hi)) = true := by",
        n, tab_name
    ));
    out.push("  decide +kernel".to_string());
    out.push(String::new());
    out.push(format!("theorem {{}}_all_ok :", tab_name));
    out.push(format!(
        "    ∀ t ∈ {{}}, t.rows.all (checkCellRowHkz3 {{}} B_scen_{{}}) = true := by",
        tab_name, n, slug
    ));
    out.push("  intro t ht".to_string());
    out.push(format!(
        "  simp only [{{}}, List.mem_cons, List.not_mem_nil, or_false] at ht",
        tab_name
    ));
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
            "/-- End-to-end `LonelyRunnerPosInt 17` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` + `RelationCapsDeg2` (`(5, 7) ≤ {{}}`) endpoint for `G/baseLcm/{{}}`",
            maxg_5_7, pv.name
        ));
        out.push(format!(
            "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`), cleanly parameterized on `GenumCaps.HasRelationCellCaps 17 {{}}`. -/",
            td.divisor_d,
            td.b_scen.to_f64(),
            td.b_target.to_f64(),
            pv.primes.len(),
            pv.primes[0],
            pv.primes.last().unwrap(),
            cap_table_expr
        ));
        out.push(format!("theorem lonelyRunnerPosInt_WSqrtHkzDeg2_{{}}", pslug));
        out.push(format!("    (hgen : GenumCaps.HasRelationCellCaps 17 {{}})", cap_table_expr));
        out.push(format!(
            "    (hD : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {{}} ∣ speedProd v)",
            td.divisor_d
        ));
        out.push(format!(
            "    (hq : ∀ v : Fin 17 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_{{}}.toFinset, q ∣ speedProd v)",
            pslug
        ));
        out.push("    (S₂ : WIntervalCellsLinHkz3 → ℕ)".to_string());
        out.push("    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : {{ c : CellRowHkz3 // c ∈ t.rows }}, Fin c.1.m → ℚ)".to_string());
        out.push("    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)".to_string());
        out.push(format!(
            "    (hcell₂ : ∀ t ∈ {{}}, ∀ v : Fin 17 → ℕ, ∀ k₀ : Fin 17, (∀ i, v i ≤ v k₀) →",
            tab_name
        ));
        out.push("      WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v →".to_string());
        out.push("      (t.lo : ℝ) ≤ totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) →".to_string());
        out.push("      totalWSqrt (fun i => (v i : ℝ) / (v k₀ : ℝ)) ≤ (t.hi : ℝ) →".to_string());
        out.push(format!("      (∀ q ∈ primes_{{}}.toFinset, q ∣ speedProd v) →", pslug));
        out.push("      ∃ (c : {{ c : CellRowHkz3 // c ∈ t.rows }}) (tSum : Fin c.1.m → ℝ),".to_string());
        out.push("        SectionBoundHoldsHkz3 v c.1.r c.1.m c.1.X tSum ∧".to_string());
        out.push("        (∀ j : Fin c.1.m, (F₂_stage t 0 c j : ℝ) ≤ tSum j) ∧".to_string());
        out.push(format!(
            "        (∀ s < S₂ t, (B_target_{{}} : ℝ) ≤ Real.log (speedProd v : ℝ) →",
            slug
        ));
        out.push("          (∀ j : Fin c.1.m, (F₂_stage t s c j : ℝ) ≤ tSum j) →".to_string());
        out.push("          (∀ j : Fin c.1.m, (F₂_stage t (s + 1) c j : ℝ) ≤ tSum j))) :".to_string());
        out.push("    LonelyRunnerPosInt 17 ((1 : ℝ) / (17 + 1)) := by".to_string());
        out.push("  let _ := hgen".to_string());
        out.push(format!(
            "  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) {{}} B_target_{{}} B_scen_{{}} {{}} B_target_{{}} primes_{{}} {{}} {{}} {{}} {{}} modulus_{{}} primes_{{}}_primeCert_ok le_rfl B_scen_le_target_{{}} {{}}_cover {{}}_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂",
            tab_name, slug, slug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug, pslug, slug, tab_name, tab_name
        ));
        out.push(String::new());
    }}

    out.push(format!("end Track_{{}}", slug));
    out.push(String::new());
    out.push("end LonelyRunner.StagedCellsWSqrt18Deg2".to_string());
    out.push(String::new());
    out.join("\\n")
}}

pub fn run_cli_emit_wsqrt18_deg2(out_lean: &Path, extra_caps_path: &str, workers: usize) {{
    let n = 17usize;
    let metric = Metric::Mix70_50;
    let shift_den = 256usize;
    let m_grid = 512usize;
    let sc_caps_all = parse_sc_caps_lean(Path::new("LonelyRunner/Sieve/RelationCapsCore.lean"), &[n]);
    let genum_json = parse_json(&fs::read_to_string("tools/genum/genum_caps_k18_k21.json").unwrap()).unwrap();
    let extra_json = parse_json(&fs::read_to_string(extra_caps_path).unwrap()).unwrap();

    let mut gm = BTreeMap::new();
    for c in genum_json.get("n17").unwrap().get_req("cells").as_array().unwrap() {{
        let r = c.get_req("r").as_usize().unwrap();
        let a = c.get_req("a").as_usize().unwrap();
        let mut mg = c.get_req("maxg").as_usize().unwrap();
        if r == 5 && a == 7 && mg == 0 {{
            if let Some(pre) = c.get("maxg_pre_thmk").and_then(|v| v.as_usize()) {{
                mg = pre;
            }}
        }}
        gm.insert((r, a), mg);
    }}
    if let Some(enode) = extra_json.get("n17") {{
        for c in enode.get_req("cells").as_array().unwrap() {{
            let r = c.get_req("r").as_usize().unwrap();
            let a = c.get_req("a").as_usize().unwrap();
            let mg = c.get_req("maxg").as_usize().unwrap();
            gm.entry((r, a))
                .and_modify(|cur| *cur = (*cur).min(mg))
                .or_insert(mg);
        }}
    }}

    // Exact 12 already-kernel-verified `sqrtGridOk_17_*` grids from `StagedCellsWSqrt18.lean`
    let grids: Vec<GridDataTwoSided> = vec![
{grids_rs}
    ];

    // Exact 19 already-kernel-verified `rppWSqrt_17_s*` intervals & shift vectors from `StagedCellsWSqrt18.lean`
    let part_data: Vec<(Q128, Q128, Vec<usize>)> = vec![
{part_rs}
    ];
    let base_ints: Vec<(Q128, Q128)> = part_data.iter().map(|(wl, wh, _)| (*wl, *wh)).collect();
    let rpp_cache: Mutex<HashMap<(Q128, Q128), Vec<usize>>> = Mutex::new(HashMap::new());
    for (wl, wh, avec) in &part_data {{
        rpp_cache.lock().unwrap().insert((*wl, *wh), avec.clone());
    }}
    let schur_cache: Mutex<HashMap<(Q128, Q128), Vec<SchurWTwoSidedEntry>>> = Mutex::new(HashMap::new());
    for &(wl, wh) in &base_ints {{
        let ents: Vec<SchurWTwoSidedEntry> = (4..=8)
            .map(|r| solve_two_sided_best(metric, n, r, wl, wh, &grids))
            .collect();
        schur_cache.lock().unwrap().insert((wl, wh), ents);
    }}

    let mn_rat = metric.sharp_m_bracket(n);
    let dmax_tab = exact_d_max_table(n);
    let max_j = n - 4;
    let mut dp_cells = Vec::new();
    for r in 4..=8 {{
        for a_supp in (r + 1)..=n {{
            let mp = (max_surviving_prod_dp(n, r, a_supp) as u128).min(g_full(r, a_supp)) as usize;
            if mp > 0 {{
                dp_cells.push((r, a_supp, mp));
            }}
        }}
    }}
    let sc_caps_n = sc_caps_all.get(&n).cloned().unwrap_or_default();

    let td = solve_track_div_metric(
        metric,
        n,
        max_j,
        shift_den,
        m_grid,
        "G",
        Some(&gm),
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
        true,
    );

    let lean_src = emit_staged_cells_wsqrt18_deg2_lean(n, shift_den, &grids, &td);
    fs::write(out_lean, &lean_src).unwrap();

    println!(
        "EMIT_SUMMARY b_rppw={{:.6}} b_scen={{:.6}} b_target={{:.6}} b_scen_rat={{}} b_target_rat={{}} ints={{}} extra_rpp_slices=0 lines={{}}",
        td.b_rppw_only_f,
        td.b_scen.to_f64(),
        td.b_target.to_f64(),
        fmt_rat_big(&td.b_scen),
        fmt_rat_big(&td.b_target),
        td.intervals.len(),
        lean_src.lines().count(),
    );
    for pv in &td.prime_variants {{
        println!(
            "PRIME_VARIANT name={{}} count={{}} p_min={{}} p_max={{}} log_n={{:.6}} margin={{:.6}}",
            pv.name,
            pv.primes.len(),
            pv.primes[0],
            pv.primes.last().unwrap(),
            pv.log_n,
            pv.margin
        );
    }}
}}
"""


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit LonelyRunner/Sieve/StagedCellsWSqrt18Deg2.lean")
    ap.add_argument("--maxg", type=int, default=531, help="Certified (17, 5, 7) maxg cap (default: 531)")
    ap.add_argument("--cushion", type=float, default=0.04, help="B_target slack above b_plan (default: 0.04)")
    ap.add_argument("--workers", type=int, default=8, help="Parallel solver threads")
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT, help="Output Lean module path")
    args = ap.parse_args()

    t0 = time.time()
    grids, part_ints = parse_existing_wsqrt18(WSQRT18_LEAN)
    cap_entries = load_n17_cap_entries(args.maxg)
    print(
        f"[emit_wsqrt18_deg2] Reusing {len(grids)} exact kernel-verified grids & {len(part_ints)} RppSqrt "
        f"partition slices from {WSQRT18_LEAN.name}; target (17, 5, 7) maxg <= {args.maxg}",
        flush=True,
    )

    staged_patch = build_rust_patch(grids, part_ints, args.maxg, cap_entries)

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="lr_wbounds_deg2_") as tmp:
        tmp_path = Path(tmp)
        wb_copy = tmp_path / "wbounds"
        shutil.copytree(
            WBOUNDS_DIR,
            wb_copy,
            ignore=shutil.ignore_patterns("target"),
        )

        sl_rs = wb_copy / "src" / "staged_lin.rs"
        sl_txt = sl_rs.read_text()

        # 1. Disable greedy interval coarsening in the temporary copy so every interval stays
        #    on our 19 already-kernel-verified `StagedCellsWSqrt18` slices (zero duplicated R++!).
        merge_needle = "        for end in (idx + 1)..base_ints.len() {"
        assert merge_needle in sl_txt, "Unexpected staged_lin.rs coarsening loop"
        sl_txt = sl_txt.replace(
            merge_needle,
            "        for end in (idx + 1)..base_ints.len() {\n            if true { break; }",
            1,
        )

        # 2. Skip check_two_sided_grid_ok when gd.grid is empty (already proved in StagedCellsWSqrt18!)
        grid_chk_needle = "assert!(check_two_sided_grid_ok(gd));"
        assert grid_chk_needle in sl_txt, "Unexpected staged_lin.rs grid check"
        sl_txt = sl_txt.replace(
            grid_chk_needle,
            "if !gd.grid.is_empty() { assert!(check_two_sided_grid_ok(gd)); }",
            1,
        )

        # 2b. Tighten B_target cushion (default 0.04 nats above b_plan, matching StagedCellsWSqrt18's 0.034 gap)
        cushion_needle = "    let cushion = 0.12f64;"
        assert cushion_needle in sl_txt, "Unexpected staged_lin.rs cushion line"
        sl_txt = sl_txt.replace(
            cushion_needle,
            f"    let cushion = {args.cushion:.6}f64;",
            1,
        )

        sl_rs.write_text(sl_txt + "\n" + staged_patch)

        # 3. Hook `emit-wsqrt18-deg2` subcommand in temporary main.rs
        main_rs = wb_copy / "src" / "main.rs"
        main_txt = main_rs.read_text()
        needle = '        "pick-primes" => staged_w::run_cli_pick_primes(&args[2..]),'
        assert needle in main_txt, "Unexpected tools/wbounds/src/main.rs layout"
        hook = (
            needle
            + '\n        "emit-wsqrt18-deg2" => staged_lin::run_cli_emit_wsqrt18_deg2(std::path::Path::new(&args[2]), &args[3], args[4].parse().unwrap()),'
        )
        main_rs.write_text(main_txt.replace(needle, hook, 1))

        caps_json = tmp_path / "caps.json"
        caps_json.write_text(
            json.dumps({"n17": {"cells": [{"r": 5, "a": 7, "maxg": args.maxg}]}}) + "\n"
        )

        print("[emit_wsqrt18_deg2] Building temporary patched lr-wbounds...", flush=True)
        subprocess.run(
            ["cargo", "build", "--release", "--manifest-path", str(wb_copy / "Cargo.toml")],
            check=True,
            env=env,
        )
        bin_path = wb_copy / "target" / "release" / "lr-wbounds"
        print("[emit_wsqrt18_deg2] Solving exact Mix(.70, .50) + HKZ-3 + Deg2 tables...", flush=True)
        subprocess.run(
            [str(bin_path), "emit-wsqrt18-deg2", str(args.out.resolve()), str(caps_json), str(args.workers)],
            cwd=str(REPO_ROOT),
            check=True,
            env=env,
        )

    print(
        f"[emit_wsqrt18_deg2] Wrote {args.out} ({args.out.stat().st_size:,} bytes) in {time.time() - t0:.2f}s",
        flush=True,
    )


if __name__ == "__main__":
    main()
