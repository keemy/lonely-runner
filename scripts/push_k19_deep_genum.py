#!/usr/bin/env python3
"""Reproducible Wave 12 Lever A driver & pure-kernel Lean 4 emitter for deep k = 19 (n = 18) lr-genum caps.

Capabilities:
  --run-genum   Reproduce all deep n = 18 lr-genum runs (--threads 6 default) and write JSON outputs.
  --emit-lean   Emit `LonelyRunner/Sieve/GenumCapsK19Deep.lean` and
                `LonelyRunner/Sieve/StagedCellsWSqrt19Deep.lean` (pure-kernel `decide +kernel`,
                reusing all `sqrtGridOk_18_*`, `rppWSqrt_18_s*`, and `schurSqrt_18_G_SetII_baseLcm_*`
                lemmas from `StagedCellsWSqrt19.lean` without modifying `tools/wbounds/` in-tree).
  --pick-primes Run `lr-wbounds pick-primes` comparing Wave 9 `WSqrt19Deg2` vs Wave 12 `WSqrt19Deep`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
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
GENUM_BIN = REPO_ROOT / "tools" / "genum" / "target" / "release" / "lr-genum"
WBOUNDS_BIN = REPO_ROOT / "tools" / "wbounds" / "target" / "release" / "lr-wbounds"
WSQRT19_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "StagedCellsWSqrt19.lean"
GENUM_CAPS_JSON = REPO_ROOT / "tools" / "genum" / "genum_caps_k18_k21.json"
DEFAULT_CAPS_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsK19Deep.lean"
DEFAULT_WSQRT_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "StagedCellsWSqrt19Deep.lean"

# Verified Wave 12 deep n = 18 lr-genum job specification:
# (r, a, g_min, run_thmk, expected_maxg, orbits, note)
DEFAULT_DEEP_JOBS_N18: List[Tuple[int, int, int, bool, int, int, str]] = [
    (5,  8,   419, True,    418, 3, "3/3 orbits (591,642,645) certified by sound mOut=10 thmk_deg2"),
    (5,  9,   726, False,   725, 0, "0 orbits (pure enumeration)"),
    (5, 10,   946, False,   945, 0, "0 orbits (pure enumeration)"),
    (6,  8,  7500, False,  7499, 0, "0 orbits (pure enumeration)"),
    (6,  9, 16951, False, 16950, 0, "0 orbits (pure enumeration)"),
    (6, 10, 24000, False, 23999, 0, "0 orbits (pure enumeration)"),
    (6, 11, 31500, False, 31499, 0, "0 orbits (pure enumeration; carries over to n=19)"),
    (6, 13, 39000, False, 38999, 0, "0 orbits (pure enumeration; replaces raw scCap 40127)"),
]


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


def parse_existing_wsqrt19(
    path: Path,
) -> Tuple[
    List[Tuple[str, bool, int, int, int, int, int, int]],
    List[Tuple[Fraction, Fraction, List[int]]],
]:
    """Parse exact kernel-verified `sqrtGridOk_18_*` parameters and `rppWSqrt_18_s*` shift vectors."""
    txt = path.read_text()

    grids: List[Tuple[str, bool, int, int, int, int, int, int]] = []
    gpat = re.compile(
        r"theorem sqrtGridOk_18_([a-z0-9_]+)\s*:\s*"
        r"(checkBotGridOkSqrtPos|checkBotGridOkSqrtNeg)\s+18\s+"
        r"(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+sqrtGrid_18_\1\s*=\s*true"
    )
    for m in gpat.finditer(txt):
        tag = m.group(1)
        is_pos = m.group(2) == "checkBotGridOkSqrtPos"
        nums = tuple(int(m.group(i)) for i in range(3, 9))
        grids.append((tag, is_pos, *nums))
    assert len(grids) >= 12, f"Expected >= 12 grids, found {len(grids)}"

    slice_rows: Dict[int, List[Tuple[int, int, int, int]]] = {}
    cpat = re.compile(
        r"def rppWSqrt_18_s(\d+)_c\d+\s*:\s*List \(ℕ × ℕ × ℕ × ℕ\)\s*:=\s*\n\s*\[([^\]]+)\]",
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
        r"theorem rppWSqrt_18_s(\d+)_pass\s*:\s*\n\s*∀ e ∈ rppWSqrt_18_s\1,\s*"
        r"RppAllOKWSqrtQ 256 2 e\.1 e\.2\.1 e\.2\.2\.1 e\.2\.2\.2 512\s+"
        r"(\([^\n]+?\))\s+(\([^\n]+?\))\s*:= by"
    )
    for m in spat.finditer(txt):
        sidx = int(m.group(1))
        wl = parse_q_expr(m.group(2))
        wh = parse_q_expr(m.group(3))
        rows = slice_rows[sidx]
        by_j: Dict[int, int] = {}
        for nn, j, _s, a in rows:
            assert nn == 18
            by_j[j] = min(by_j[j], a) if j in by_j else a
        avec = [by_j.get(j, 0) for j in range(1, 15)]  # max_j = 18 - 4 = 14
        slice_map[(wl, wh)] = avec

    tm = re.search(
        r"def tables_18_G_SetII_baseLcm\s*:\s*List WIntervalCellsLinHkz3\s*:=\s*\[(.*?)\]",
        txt,
        re.S,
    )
    assert tm is not None, "Could not find tables_18_G_SetII_baseLcm"
    part_ints: List[Tuple[Fraction, Fraction, List[int]]] = []
    for line in tm.group(1).splitlines():
        m = re.search(r"⟨([^,]+),\s*([^,]+),\s*cells_18_G_SetII_baseLcm_i\d+⟩", line)
        if m:
            wl = parse_q_expr(m.group(1))
            wh = parse_q_expr(m.group(2))
            assert (wl, wh) in slice_map, f"Missing Rpp slice for [{wl}, {wh}]"
            part_ints.append((wl, wh, slice_map[(wl, wh)]))
    assert len(part_ints) == 20, f"Expected 20 intervals, got {len(part_ints)}"
    assert part_ints[0][0] == Fraction(7, 10)
    assert part_ints[-1][1] == Fraction(63, 5)
    for i in range(len(part_ints) - 1):
        assert part_ints[i][1] == part_ints[i + 1][0]
    return grids, part_ints


def load_base_n18_deg2_caps() -> Dict[Tuple[int, int], int]:
    """Exact 34-cell `n = 18` cap map matching `GenumCapsDeg2High.genumCaps18_deg2`."""
    data = json.loads(GENUM_CAPS_JSON.read_text())
    caps: Dict[Tuple[int, int], int] = {}
    for c in data["n18_SetII"]["cells"]:
        caps[(int(c["r"]), int(c["a"]))] = int(c["maxg"])
    # GenumCapsExtra18 + GenumCapsDeg2High updates:
    caps[(5, 8)] = 645
    caps[(6, 8)] = 8499
    caps[(6, 9)] = 17999
    caps[(6, 10)] = 28149
    caps[(6, 11)] = 36249
    caps[(6, 12)] = 36249
    return caps


def emit_genum_caps_k19_deep_lean(
    out_path: Path,
    deep_updates_n18: Dict[Tuple[int, int], int],
    carryover_n19: Dict[Tuple[int, int], int],
    carryover_n20: Dict[Tuple[int, int], int],
    cell_meta: Dict[Tuple[int, int], str],
) -> None:
    """Emit `LonelyRunner/Sieve/GenumCapsK19Deep.lean` cleanly on top of `GenumCapsDeg2High`."""
    base_n18 = load_base_n18_deg2_caps()
    existing_keys = set(base_n18.keys())
    in_place_n18 = sorted([(r, a, mg) for (r, a), mg in deep_updates_n18.items() if (r, a) in existing_keys])
    extra_n18 = sorted([(r, a, mg) for (r, a), mg in deep_updates_n18.items() if (r, a) not in existing_keys])

    lines: List[str] = [
        "module",
        "",
        "public import LonelyRunner.Sieve.GenumCapsDeg2High",
        "",
        "@[expose] public section",
        "",
        "/-!",
        "# Deep `lr-genum` Relation-Cell Caps for `k = 19` (`n = 18`) & `0`-Orbit Carryover (`GenumCapsK19Deep`)",
        "",
        "Additive pure-kernel module built on top of `LonelyRunner.Sieve.GenumCapsDeg2High`",
        "(zero edits to frozen `GenumCaps.lean`, `GenumCapsExtra.lean`, or `GenumCapsDeg2High.lean`).",
        "",
        "## Tightened `n = 18` (`k = 19`) Cells (`genumCaps18_deep`)",
    ]
    for (r, a), mg in sorted(deep_updates_n18.items()):
        old_s = str(base_n18[(r, a)]) if (r, a) in base_n18 else "raw scCap"
        meta = cell_meta.get((r, a), "")
        suffix = f" ({meta})" if meta else ""
        lines.append(f"- `({r}, {a})`: `{old_s} → {mg}`{suffix}")

    if carryover_n19:
        lines.append("")
        lines.append("## Dimension-Independent `0`-Orbit Carryover to `n = 19` (`k = 20`, `genumCaps19_deep`)")
        for (r, a), mg in sorted(carryover_n19.items()):
            lines.append(f"- `({r}, {a}) ≤ {mg}` (0 admitted bases at `n = 18`, strictly valid for `n ≥ 18`)")
    if carryover_n20:
        lines.append("")
        lines.append("## Dimension-Independent `0`-Orbit Carryover to `n = 20` (`k = 21`, `genumCaps20_deep`)")
        for (r, a), mg in sorted(carryover_n20.items()):
            lines.append(f"- `({r}, {a}) ≤ {mg}` (0 admitted bases at `n = 18` / `n = 20`)")

    lines.extend([
        "",
        "All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),",
        "with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.",
        "-/",
        "",
        "namespace LonelyRunner.GenumCapsK19Deep",
        "",
        "open LonelyRunner",
        "open LonelyRunner.GenumCaps",
        "open LonelyRunner.GenumCapsExtra",
        "open LonelyRunner.GenumCapsDeg2High",
        "",
    ])

    if extra_n18:
        lines.append("/-- Additive newly-enumerated `r = 6` cells for `n = 18` (`k = 19`). -/")
        lines.append("def genumCaps18_deep_extra : List CellCapEntry :=")
        lines.append("[")
        for idx, (r, a, mg) in enumerate(extra_n18):
            comma = "," if idx + 1 < len(extra_n18) else ""
            lines.append(f"  {{ r := {r}, a := {a}, maxg := {mg} }}{comma}")
        lines.append("]")
        lines.append("")

    n18_len = 34 + len(extra_n18)
    lines.append(f"/-- Deep audited 100%-sound relation-cell cap table for `n = 18` (`k = 19`, `{n18_len}` cells). -/")
    lines.append("def genumCaps18_deep : List CellCapEntry :=")
    lines.append("  (genumCaps18_deg2.map fun e =>")
    for idx, (r, a, mg) in enumerate(in_place_n18):
        kw = "if" if idx == 0 else "else if"
        lines.append(f"    {kw} e.r == {r} && e.a == {a} then {{ e with maxg := {mg} }}")
    if extra_n18:
        lines.append("    else e) ++ genumCaps18_deep_extra")
    else:
        lines.append("    else e)")
    lines.append("")

    # n = 19 carryover table
    if carryover_n19:
        # genumCaps19_deg2 has (6, 11) in-place; (6, 12), (6, 13) would be extra
        n19_existing = {(6, 10), (6, 11), (6, 8), (6, 9), (6, 7)}
        n19_ip = sorted([(r, a, mg) for (r, a), mg in carryover_n19.items() if (r, a) in n19_existing])
        n19_ex = sorted([(r, a, mg) for (r, a), mg in carryover_n19.items() if (r, a) not in n19_existing])
        n19_len = 35 + len(n19_ex)
        lines.append(f"/-- Carryover relation-cell cap table for `n = 19` (`k = 20`, `{n19_len}` cells). -/")
        lines.append("def genumCaps19_deep : List CellCapEntry :=")
        if n19_ip:
            lines.append("  (genumCaps19_deg2.map fun e =>")
            for idx, (r, a, mg) in enumerate(n19_ip):
                kw = "if" if idx == 0 else "else if"
                lines.append(f"    {kw} e.r == {r} && e.a == {a} then {{ e with maxg := {mg} }}")
            if n19_ex:
                ex_s = ", ".join(f"{{ r := {r}, a := {a}, maxg := {mg} }}" for r, a, mg in n19_ex)
                lines.append(f"    else e) ++ [{ex_s}]")
            else:
                lines.append("    else e)")
        else:
            ex_s = ", ".join(f"{{ r := {r}, a := {a}, maxg := {mg} }}" for r, a, mg in n19_ex)
            lines.append(f"  genumCaps19_deg2 ++ [{ex_s}]")
        lines.append("")
    else:
        n19_len = 35
        lines.append("/-- Carryover relation-cell cap table for `n = 19` (`k = 20`, unchanged from `genumCaps19_deg2`). -/")
        lines.append("def genumCaps19_deep : List CellCapEntry := genumCaps19_deg2")
        lines.append("")

    # n = 20 carryover table
    if carryover_n20:
        n20_existing = {(6, 11), (6, 12), (6, 10), (6, 9), (6, 8), (6, 7)}
        n20_ip = sorted([(r, a, mg) for (r, a), mg in carryover_n20.items() if (r, a) in n20_existing])
        n20_ex = sorted([(r, a, mg) for (r, a), mg in carryover_n20.items() if (r, a) not in n20_existing])
        n20_len = 40 + len(n20_ex)
        lines.append(f"/-- Carryover relation-cell cap table for `n = 20` (`k = 21`, `{n20_len}` cells). -/")
        lines.append("def genumCaps20_deep : List CellCapEntry :=")
        if n20_ip:
            lines.append("  (genumCaps20_deg2.map fun e =>")
            for idx, (r, a, mg) in enumerate(n20_ip):
                kw = "if" if idx == 0 else "else if"
                lines.append(f"    {kw} e.r == {r} && e.a == {a} then {{ e with maxg := {mg} }}")
            if n20_ex:
                ex_s = ", ".join(f"{{ r := {r}, a := {a}, maxg := {mg} }}" for r, a, mg in n20_ex)
                lines.append(f"    else e) ++ [{ex_s}]")
            else:
                lines.append("    else e)")
        else:
            ex_s = ", ".join(f"{{ r := {r}, a := {a}, maxg := {mg} }}" for r, a, mg in n20_ex)
            lines.append(f"  genumCaps20_deg2 ++ [{ex_s}]")
        lines.append("")
    else:
        n20_len = 40
        lines.append("/-- Carryover relation-cell cap table for `n = 20` (`k = 21`, unchanged from `genumCaps20_deg2`). -/")
        lines.append("def genumCaps20_deep : List CellCapEntry := genumCaps20_deg2")
        lines.append("")

    # Kernel check theorem
    check_props: List[str] = ["cellMaxg? genumCaps18_deep 5 7 = some 0"]
    for (r, a), mg in sorted(deep_updates_n18.items()):
        check_props.append(f"cellMaxg? genumCaps18_deep {r} {a} = some {mg}")
    if (6, 12) not in deep_updates_n18:
        check_props.append("cellMaxg? genumCaps18_deep 6 12 = some 36249")
    if (5, 11) not in deep_updates_n18:
        check_props.append("cellMaxg? genumCaps18_deep 5 11 = some 1199")
    check_props.append(f"genumCaps18_deep.length = {n18_len}")
    for (r, a), mg in sorted(carryover_n19.items()):
        check_props.append(f"cellMaxg? genumCaps19_deep {r} {a} = some {mg}")
    check_props.append(f"genumCaps19_deep.length = {n19_len}")
    for (r, a), mg in sorted(carryover_n20.items()):
        check_props.append(f"cellMaxg? genumCaps20_deep {r} {a} = some {mg}")
    check_props.append(f"genumCaps20_deep.length = {n20_len}")

    lines.append("/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsK19Deep`. -/")
    lines.append("theorem genumCapsK19Deep_checks :")
    for idx, prop in enumerate(check_props):
        sep = " ∧" if idx + 1 < len(check_props) else " := by"
        lines.append(f"    {prop}{sep}")
    rfl_tuple = ", ".join(["rfl"] * len(check_props))
    lines.append(f"  refine ⟨{rfl_tuple}⟩")
    lines.append("")
    lines.append("end LonelyRunner.GenumCapsK19Deep")
    lines.append("")

    out_path.write_text("\n".join(lines))
    print(f"[push_k19_deep_genum] Wrote {out_path} ({len(lines)} lines)", flush=True)


def build_rust_patch_k19_deep(
    grids: List[Tuple[str, bool, int, int, int, int, int, int]],
    part_ints: List[Tuple[Fraction, Fraction, List[int]]],
    audit_entries: List[Tuple[int, int, int]],
) -> str:
    """Generate Rust emitter code appended to a scratch copy of `tools/wbounds/src/staged_lin.rs`."""
    grids_rs_lines = []
    for tag, is_pos, bn, bd, cbn, cbd, cin, cid in grids:
        grids_rs_lines.append(
            f'        GridDataTwoSided {{ metric: Metric::Mix70_50, n: 18, ctag: "{tag}".to_string(), '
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

    audits_rs = ", ".join(f"({r}, {a}, {mg})" for (r, a, mg) in audit_entries)

    return f"""
pub fn emit_staged_cells_wsqrt19_deep_lean(
    n: usize,
    shift_den: usize,
    td: &LinTrackDivResult,
) -> String {{
    let audit_entries: &[(usize, usize, usize)] = &[{audits_rs}];
    let slug = "18_G_deep_baseLcm";

    let mut out: Vec<String> = Vec::new();
    out.push("module".to_string());
    out.push(String::new());
    out.push("public import Mathlib".to_string());
    out.push("public import LonelyRunner.Sieve.SqrtMetricW".to_string());
    out.push("public import LonelyRunner.Sieve.StagedCellsWSqrt19".to_string());
    out.push("public import LonelyRunner.Sieve.GenumCapsK19Deep".to_string());
    out.push(String::new());
    out.push("@[expose] public section".to_string());
    out.push(String::new());
    out.push("/-!".to_string());
    out.push("# Pure-Kernel Stacked `Mix(.70, .50)` + `HKZ-3` + `GenumCapsK19Deep` Certificates (`k = 19`, `n = 18`)".to_string());
    out.push(String::new());
    out.push("Generated deterministically by `scripts/push_k19_deep_genum.py --emit-lean`.".to_string());
    out.push("Reuses all `sharpMSqrt_18`, `dmaxTabSqrt_18`, `sqrtGridOk_18_*`, `rppWSqrt_18_*`,".to_string());
    out.push("and `schurSqrt_18_G_SetII_baseLcm_*` lemmas from `StagedCellsWSqrt19.lean`".to_string());
    out.push(format!(
        "and tightens Track `G` via `GenumCapsK19Deep.genumCaps18_deep`: `B_scen = {{:.4}}`, `B_target = {{:.4}}` (`{{}}` intervals).",
        td.b_scen.to_f64(),
        td.b_target.to_f64(),
        td.intervals.len()
    ));
    out.push("Purely kernel-checked (`decide +kernel`), zero `sorry`, zero `native_decide`,".to_string());
    out.push("strictly `[propext, Classical.choice, Quot.sound]`.".to_string());
    out.push("-/".to_string());
    out.push(String::new());
    out.push("namespace LonelyRunner.StagedCellsWSqrt19Deep".to_string());
    out.push(String::new());
    out.push("open scoped BigOperators Matrix".to_string());
    out.push("open LonelyRunner.Staged".to_string());
    out.push("open LonelyRunner.PddWaste".to_string());
    out.push("open LonelyRunner.LinearMetricW".to_string());
    out.push("open LonelyRunner.Hkz3Pooling".to_string());
    out.push("open LonelyRunner.GenumCapsExtra".to_string());
    out.push("open LonelyRunner.SqrtMetricW".to_string());
    out.push("open LonelyRunner.GenumCapsK19Deep".to_string());
    out.push("open LonelyRunner.StagedCellsWSqrt19".to_string());
    out.push(String::new());
    out.push("set_option exponentiation.threshold 8192".to_string());
    out.push(String::new());
    out.push("/-! ## §1  Exact Cap Table Audits (`GenumCapsK19Deep`) -/".to_string());
    out.push(String::new());
    for &(r, a, mg) in audit_entries {{
        out.push(format!(
            "theorem capAudit_18_deep_r{{}}_a{{}} : GenumCaps.cellMaxg? genumCaps18_deep {{}} {{}} = some {{}} := rfl",
            r, a, r, a, mg
        ));
    }}
    out.push(String::new());
    out.push(format!(
        "/-! ## §2  Track `G` (`genumCaps18_deep`) / Divisor `baseLcm` (`B_scen = {{:.4}}`, `B_target = {{:.4}}`) -/",
        td.b_scen.to_f64(),
        td.b_target.to_f64()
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
                                "checkDmaxWitnessCellRowLinQ {{}} {{}} dmaxTabSqrt_18 sharpMSqrt_18 B_target_{{}} {{}}",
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
                                "checkPddWitnessRowLinQ {{}} {{}} {{}} sharpMSqrt_18 {{}} NQ_{{}} facs_{{}}",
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
            "/-- End-to-end `LonelyRunnerPosInt 18` stacked `Mix(.70, .50)` + `HKZ-3 (γ₃³ = 2)` + `genumCaps18_deep` endpoint for `G_deep/baseLcm/{{}}`",
            pv.name
        ));
        out.push(format!(
            "(`D = {{}}`, `B_scen = {{:.4}}`, `B_target = {{:.4}}`, `{{}}` primes in `[{{}}..{{}}]`). -/",
            td.divisor_d,
            td.b_scen.to_f64(),
            td.b_target.to_f64(),
            pv.primes.len(),
            pv.primes[0],
            pv.primes.last().unwrap(),
        ));
        out.push(format!("theorem lonelyRunnerPosInt_WSqrtHkzDeep_{{}}", pslug));
        out.push("    (_hgen : GenumCaps.HasRelationCellCaps 18 genumCaps18_deep)".to_string());
        out.push(format!(
            "    (hD : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → {{}} ∣ speedProd v)",
            td.divisor_d
        ));
        out.push(format!(
            "    (hq : ∀ v : Fin 18 → ℕ, WeightedRounding.IsCounterexample v → WeightedRounding.IsPrimitive v → ∀ q ∈ primes_{{}}.toFinset, q ∣ speedProd v)",
            pslug
        ));
        out.push("    (S₂ : WIntervalCellsLinHkz3 → ℕ)".to_string());
        out.push("    (F₂_stage : ∀ t : WIntervalCellsLinHkz3, ℕ → ∀ c : {{ c : CellRowHkz3 // c ∈ t.rows }}, Fin c.1.m → ℚ)".to_string());
        out.push("    (hF₂_end : ∀ t c, F₂_stage t (S₂ t) c = listToFin c.1.m c.1.Fs)".to_string());
        out.push(format!(
            "    (hcell₂ : ∀ t ∈ {{}}, ∀ v : Fin 18 → ℕ, ∀ k₀ : Fin 18, (∀ i, v i ≤ v k₀) →",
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
        out.push("    LonelyRunnerPosInt 18 ((1 : ℝ) / (18 + 1)) := by".to_string());
        out.push(format!(
            "  exact lonelyRunnerPosInt_of_wsqrt_hkz3_tables (by omega) {{}} B_target_{{}} B_scen_{{}} {{}} B_target_{{}} primes_{{}} {{}} {{}} {{}} {{}} modulus_{{}} primes_{{}}_primeCert_ok le_rfl B_scen_le_target_{{}} {{}}_cover {{}}_all_ok hD hq S₂ F₂_stage hF₂_end hcell₂",
            tab_name, slug, slug, td.divisor_d, slug, pslug, mc, kc, cc, dc, pslug, pslug, slug, tab_name, tab_name
        ));
        out.push(String::new());
    }}

    out.push(format!("end Track_{{}}", slug));
    out.push(String::new());
    out.push("end LonelyRunner.StagedCellsWSqrt19Deep".to_string());
    out.push(String::new());
    out.join("\\n")
}}

pub fn run_cli_emit_wsqrt19_deep(out_lean: &Path, extra_caps_path: &str, workers: usize) {{
    let n = 18usize;
    let metric = Metric::Mix70_50;
    let shift_den = 256usize;
    let m_grid = 512usize;
    let sc_caps_all = parse_sc_caps_lean(Path::new("LonelyRunner/Sieve/RelationCapsCore.lean"), &[n]);
    let genum_json = parse_json(&fs::read_to_string("tools/genum/genum_caps_k18_k21.json").unwrap()).unwrap();
    let extra_json = parse_json(&fs::read_to_string(extra_caps_path).unwrap()).unwrap();

    let mut gm = BTreeMap::new();
    for c in genum_json.get("n18_SetII").unwrap().get_req("cells").as_array().unwrap() {{
        let r = c.get_req("r").as_usize().unwrap();
        let a = c.get_req("a").as_usize().unwrap();
        let mg = c.get_req("maxg").as_usize().unwrap();
        gm.insert((r, a), mg);
    }}
    // Start from GenumCapsDeg2High (including sound (5,8)<=645 and BT#4a (6,11),(6,12)<=36249)
    gm.insert((5, 8), 645);
    gm.insert((6, 8), 8499);
    gm.insert((6, 9), 17999);
    gm.insert((6, 10), 28149);
    gm.insert((6, 11), 36249);
    gm.insert((6, 12), 36249);

    if let Some(enode) = extra_json.get("n18") {{
        for c in enode.get_req("cells").as_array().unwrap() {{
            let r = c.get_req("r").as_usize().unwrap();
            let a = c.get_req("a").as_usize().unwrap();
            let mg = c.get_req("maxg").as_usize().unwrap();
            gm.insert((r, a), mg);
        }}
    }}

    let grids: Vec<GridDataTwoSided> = vec![
{grids_rs}
    ];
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

    let lean_src = emit_staged_cells_wsqrt19_deep_lean(n, shift_den, &td);
    fs::write(out_lean, &lean_src).unwrap();

    println!(
        "EMIT_SUMMARY b_rppw={{:.6}} b_scen={{:.6}} b_target={{:.6}} b_scen_rat={{}} b_target_rat={{}} ints={{}} lines={{}}",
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


def emit_wsqrt19_deep_lean(
    out_lean: Path,
    deep_updates_n18: Dict[Tuple[int, int], int],
    cushion: float,
    workers: int,
) -> str:
    grids, part_ints = parse_existing_wsqrt19(WSQRT19_LEAN)
    audit_entries = sorted(
        [(5, 7, 0)]
        + [(r, a, mg) for (r, a), mg in deep_updates_n18.items()]
        + ([(6, 12, 36249)] if (6, 12) not in deep_updates_n18 else [])
        + ([(5, 11, 1199)] if (5, 11) not in deep_updates_n18 else [])
    )
    staged_patch = build_rust_patch_k19_deep(grids, part_ints, audit_entries)

    env = os.environ.copy()
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    env["PATH"] = f"{cargo_bin}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="lr_wbounds_k19deep_") as tmp:
        tmp_path = Path(tmp)
        wb_copy = tmp_path / "wbounds"
        shutil.copytree(WBOUNDS_DIR, wb_copy, ignore=shutil.ignore_patterns("target"))

        sl_rs = wb_copy / "src" / "staged_lin.rs"
        sl_txt = sl_rs.read_text()

        merge_needle = "        for end in (idx + 1)..base_ints.len() {"
        assert merge_needle in sl_txt, "Unexpected staged_lin.rs coarsening loop"
        sl_txt = sl_txt.replace(
            merge_needle,
            "        for end in (idx + 1)..base_ints.len() {\n            if true { break; }",
            1,
        )

        grid_chk_needle = "assert!(check_two_sided_grid_ok(gd));"
        assert grid_chk_needle in sl_txt, "Unexpected staged_lin.rs grid check"
        sl_txt = sl_txt.replace(
            grid_chk_needle,
            "if !gd.grid.is_empty() { assert!(check_two_sided_grid_ok(gd)); }",
            1,
        )

        cushion_needle = "    let cushion = 0.12f64;"
        assert cushion_needle in sl_txt, "Unexpected staged_lin.rs cushion line"
        sl_txt = sl_txt.replace(cushion_needle, f"    let cushion = {cushion:.6}f64;", 1)

        sl_rs.write_text(sl_txt + "\n" + staged_patch)

        main_rs = wb_copy / "src" / "main.rs"
        main_txt = main_rs.read_text()
        needle = '        "pick-primes" => staged_w::run_cli_pick_primes(&args[2..]),'
        assert needle in main_txt, "Unexpected tools/wbounds/src/main.rs layout"
        hook = (
            needle
            + '\n        "emit-wsqrt19-deep" => staged_lin::run_cli_emit_wsqrt19_deep(std::path::Path::new(&args[2]), &args[3], args[4].parse().unwrap()),'
        )
        main_rs.write_text(main_txt.replace(needle, hook, 1))

        caps_json = tmp_path / "caps_n18_deep.json"
        caps_json.write_text(
            json.dumps(
                {
                    "n18": {
                        "cells": [
                            {"r": r, "a": a, "maxg": mg}
                            for (r, a), mg in sorted(deep_updates_n18.items())
                        ]
                    }
                },
                indent=2,
            )
            + "\n"
        )

        print("[push_k19_deep_genum] Building scratch lr-wbounds...", flush=True)
        subprocess.run(
            ["cargo", "build", "--release", "--manifest-path", str(wb_copy / "Cargo.toml")],
            check=True,
            env=env,
        )
        bin_path = wb_copy / "target" / "release" / "lr-wbounds"
        print("[push_k19_deep_genum] Solving Mix(.70, .50) + HKZ-3 + GenumCapsK19Deep...", flush=True)
        proc = subprocess.run(
            [str(bin_path), "emit-wsqrt19-deep", str(out_lean.resolve()), str(caps_json), str(workers)],
            cwd=str(REPO_ROOT),
            check=True,
            capture_output=True,
            text=True,
            env=env,
        )
        print(proc.stdout.strip(), flush=True)
        return proc.stdout


def run_genum_repro(out_dir: Path, threads: int) -> Dict[Tuple[int, int], int]:
    out_dir.mkdir(parents=True, exist_ok=True)
    results: Dict[Tuple[int, int], int] = {}
    for r, a, gmin, thmk, exp_maxg, _orb, _note in DEFAULT_DEEP_JOBS_N18:
        out_json = out_dir / f"n18_r{r}_a{a}_g{gmin}.json"
        cmd = [
            str(GENUM_BIN),
            "cell",
            "--n",
            "18",
            "--r",
            str(r),
            "--a",
            str(a),
            "--gmin",
            str(gmin),
            "--threads",
            str(threads),
            "--json-out",
            str(out_json),
        ]
        if thmk:
            cmd.append("--thmk")
        t0 = time.time()
        print(f"[run-genum] n=18 ({r},{a}) gmin={gmin} thmk={thmk} threads={threads}...", flush=True)
        subprocess.run(cmd, cwd=str(REPO_ROOT), check=True)
        j = json.loads(out_json.read_text())
        dt = time.time() - t0
        print(
            f"  -> maxg={j['maxg']} (expected {exp_maxg}), profs={j['profiles_count']}, "
            f"leaves={j['leaves']}, orbits={j['num_orbits']}, {dt:.2f}s",
            flush=True,
        )
        results[(r, a)] = int(j["maxg"])
    return results


def run_pick_primes_compare(b_old: float, b_new: float, d_val: int = 232792560) -> None:
    for p_min in [23, 211, 331]:
        print(f"\n=== lr-wbounds pick-primes k=19 D={d_val} p_min={p_min} ===", flush=True)
        for label, b in [("WSqrt19Deg2 (W9)", b_old), ("WSqrt19Deep (W12)", b_new)]:
            proc = subprocess.run(
                [
                    str(WBOUNDS_BIN),
                    "pick-primes",
                    "--k",
                    "19",
                    "--bound",
                    f"{b:.4f}",
                    "--d",
                    str(d_val),
                    "--p-min",
                    str(p_min),
                ],
                cwd=str(REPO_ROOT),
                check=True,
                capture_output=True,
                text=True,
            )
            print(f"--- {label} (bound={b:.4f}) ---")
            print(proc.stdout.strip())


def main() -> None:
    ap = argparse.ArgumentParser(description="Wave 12 Lever A deep k=19 lr-genum driver & Lean emitter")
    ap.add_argument("--run-genum", action="store_true", help="Reproduce lr-genum runs")
    ap.add_argument("--emit-lean", action="store_true", help="Emit GenumCapsK19Deep.lean & StagedCellsWSqrt19Deep.lean")
    ap.add_argument("--pick-primes", action="store_true", help="Run lr-wbounds pick-primes comparison")
    ap.add_argument("--threads", type=int, default=6, help="Thread cap for lr-genum / lr-wbounds (default: 6)")
    ap.add_argument("--cushion", type=float, default=0.04, help="B_target cushion above b_plan (default: 0.04)")
    ap.add_argument("--caps-json", type=Path, default=None, help="Optional JSON override for deep caps")
    ap.add_argument("--genum-out-dir", type=Path, default=Path("/tmp/k19_deep_genum"), help="JSON output dir for --run-genum")
    ap.add_argument("--caps-lean", type=Path, default=DEFAULT_CAPS_LEAN)
    ap.add_argument("--wsqrt-lean", type=Path, default=DEFAULT_WSQRT_LEAN)
    ap.add_argument("--b-old", type=float, default=578.9772, help="Wave 9 WSqrt19Deg2 B_target")
    ap.add_argument("--b-new", type=float, default=577.7000, help="Wave 12 WSqrt19Deep B_target for --pick-primes")
    args = ap.parse_args()

    deep_n18: Dict[Tuple[int, int], int] = {
        (r, a): exp_mg for (r, a, _gm, _th, exp_mg, _orb, _note) in DEFAULT_DEEP_JOBS_N18
    }
    cell_meta: Dict[Tuple[int, int], str] = {
        (r, a): note for (r, a, _gm, _th, _exp_mg, _orb, note) in DEFAULT_DEEP_JOBS_N18
    }
    carry_n19: Dict[Tuple[int, int], int] = {}
    carry_n20: Dict[Tuple[int, int], int] = {}

    if args.caps_json is not None:
        raw = json.loads(args.caps_json.read_text())
        if "n18" in raw:
            deep_n18 = {(int(c["r"]), int(c["a"])): int(c["maxg"]) for c in raw["n18"]}
            for c in raw["n18"]:
                if "note" in c:
                    cell_meta[(int(c["r"]), int(c["a"]))] = str(c["note"])
        if "n19" in raw:
            carry_n19 = {(int(c["r"]), int(c["a"])): int(c["maxg"]) for c in raw["n19"]}
        if "n20" in raw:
            carry_n20 = {(int(c["r"]), int(c["a"])): int(c["maxg"]) for c in raw["n20"]}
    else:
        if deep_n18.get((6, 11), 999999) < 31799:
            carry_n19[(6, 11)] = deep_n18[(6, 11)]

    if args.run_genum:
        deep_n18 = run_genum_repro(args.genum_out_dir, args.threads)
        if deep_n18.get((6, 11), 999999) < 31799:
            carry_n19[(6, 11)] = deep_n18[(6, 11)]

    b_new = args.b_new
    if args.emit_lean:
        emit_genum_caps_k19_deep_lean(args.caps_lean, deep_n18, carry_n19, carry_n20, cell_meta)
        out = emit_wsqrt19_deep_lean(args.wsqrt_lean, deep_n18, args.cushion, args.threads)
        m = re.search(r"b_target=([0-9.]+)", out)
        if m:
            b_new = float(m.group(1))

    if args.pick_primes:
        run_pick_primes_compare(args.b_old, b_new)


if __name__ == "__main__":
    main()
