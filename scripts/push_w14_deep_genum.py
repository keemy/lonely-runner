#!/usr/bin/env python3
"""Reproducible Campaign A Wave 14 (W14-C) driver, pure-kernel Lean 4 emitter, and Track G audit.

Capabilities:
  --run-genum   Reproduce all verified Wave 14 deep `lr-genum` runs (`--threads 6` default)
                across `n = 17..20` (`k = 18..21`) and write JSON certificates.
  --emit-lean   Emit `LonelyRunner/Sieve/GenumCapsW14Deep.lean` cleanly on top of
                `LonelyRunner.Sieve.GenumCapsK19Deep` (and `RelationCapsDeg2.genumCaps17_deg2`)
                with pure-kernel `rfl` / `decide +kernel` checks (`0` sorry, `0` native_decide,
                strictly `[propext, Classical.choice, Quot.sound]`).
  --audit       Compute exact stacked Track `G` (`k >= 13`) `log B` waterfall across
                `k = 18..21` stacking Wave 12 Base -> `CubeSharpCore` -> `RelationCapsSpecCone`
                -> `GenumCapsK19Deep` -> `GenumCapsW14Deep` (with Stage-2 `FP_mgn` verification).

Python 3.9+ clean, read-only on all frozen Lean/Rust/fleet files.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import subprocess
import sys
import time
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
GENUM_BIN = REPO_ROOT / "tools" / "genum" / "target" / "release" / "lr-genum"
DEFAULT_CAPS_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsW14Deep.lean"

# Verified Wave 14 (W14-C) deep `lr-genum` / SOS job specification:
# (n, r, a, g_min, run_thmk, old_cap, new_maxg, profiles, leaves, orbits, time_s, sha16, note)
VERIFIED_W14_JOBS: List[Tuple[int, int, int, int, bool, int, int, int, int, int, float, str, str]] = [
    # n = 17 (k = 18) — building on RelationCapsDeg2.genumCaps17_deg2
    (17, 5,  7,    273, True,     531,    272,  9,   2021543, 112, 250.93, "19a1ae05959967a7",
     "112/112 orbits >=273 refuted; lone g=531 cracked by sharp-y_cut deep Putinar SOS (mOut=10)"),
    (17, 5,  8,    820, True,     960,    819,  8,  19958836,   6, 152.16, "ebd82ce4036156fb",
     "6/6 orbits >=820 (869..960) refuted by exact rational mOut=9 SOS"),
    (17, 5,  9,    900, False,   1149,   1021, 16, 136742070,   4,  33.66, "824d3be385c4a500",
     "pure enumeration (4 orbits in [900..1021], max admitted = 1021)"),
    (17, 5, 10,   1150, False,   1399,   1149, 16, 249516275,   0,  64.69, "f65e9ae3a819a04d",
     "0 orbits (pure enumeration)"),
    (17, 5, 11,   1350, False,   1599,   1349, 19, 243530585,   0,  66.96, "6f90406b5d461911",
     "0 orbits (pure enumeration)"),
    (17, 5, 12,   1350, False,   1599,   1406, 19, 194724950,   1,  61.47, "b76a721bebe5af32",
     "pure enumeration (1 orbit at g=1406)"),
    (17, 6,  8,   8200, False,   9499,   8199,  8, 308977048,   0, 158.97, "7d6141350981fb69",
     "0 orbits (pure enumeration)"),
    (17, 6,  9,  17500, False,  21999,  17499,  8,  68320173,   0,  54.71, "ad0f507e040202cb",
     "0 orbits (pure enumeration)"),
    # n = 18 (k = 19) — building strictly below GenumCapsK19Deep.genumCaps18_deep
    (18, 5,  9,    640, False,    725,    639, 17, 187781171,   0,  44.49, "999a576db108095e",
     "0 orbits (pure enumeration)"),
    (18, 5, 10,    830, False,    945,    829, 15, 344533137,   0,  90.38, "ad6af220593af7ff",
     "0 orbits (pure enumeration)"),
    (18, 5, 11,   1000, False,   1199,    999, 18, 287497035,   0,  83.63, "e63efa5eab6ea89e",
     "0 orbits (pure enumeration)"),
    (18, 5, 12,   1000, False,   1199,    999, 18, 190764645,   0,  61.86, "04d49af63203e3c7",
     "0 orbits (pure enumeration)"),
    (18, 6,  9,  16200, False,  16950,  16199,  9, 175275406,   0, 140.13, "48656fe2ae46c2dd",
     "0 orbits (pure enumeration)"),
    (18, 7,  9, 150000, False, 180075, 149999,  6,  44921959,   0, 235.83, "39e4759852c606d0",
     "0 orbits (pure enumeration; universal 0-orbit carryover to n=19 and n=20!)"),
    # n = 19 (k = 20) — building strictly below GenumCapsK19Deep.genumCaps19_deep
    (19, 5, 11,    740, False,    899,    739, 17, 311352890,   0,  88.12, "935fe50f02a46608",
     "0 orbits (pure enumeration)"),
    # n = 20 (k = 21) — building strictly below GenumCapsK19Deep.genumCaps20_deep
    (20, 6, 10,  20500, False,  21999,  20499,  6,  74778351,   0, 193.72, "9b09b1ff5b391b88",
     "0 orbits (pure enumeration; tightens k=21 #1 binding cell)"),
]

# Universal 0-orbit carryover derived from VERIFIED_W14_JOBS (`n_0 = 18 -> n in {19, 20}`):
# surviving_profiles(20,7,9,150000) [3p] subset surviving_profiles(19,7,9,150000) [5p]
# subset surviving_profiles(18,7,9,150000) [6p], and rieszDelta(n) is strictly increasing in n.
CARRYOVER_N19: Dict[Tuple[int, int], int] = {
    (7, 9): 149999,
}
CARRYOVER_N20: Dict[Tuple[int, int], int] = {
    (7, 9): 149999,
}

# Verified `RelationCapsSpecCone` (`1ba51d6`) exact highlights for stacked audit comparison:
SPEC_CONE_EXACT_OVERRIDES: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {(6, 11): 34190, (6, 12): 34190, (7, 10): 371829, (7, 11): 454458},
    18: {(6, 11): 29314, (6, 12): 29314, (7, 10): 307707, (7, 11): 376087},
    19: {(6, 11): 27698, (6, 12): 27698, (7, 10): 298371, (7, 11): 371829},
    20: {(6, 11): 24651, (6, 12): 24651, (7, 9): 172659, (7, 10): 298371, (7, 11): 371829},
}


def build_update_maps() -> Dict[int, Dict[Tuple[int, int], int]]:
    updates: Dict[int, Dict[Tuple[int, int], int]] = {17: {}, 18: {}, 19: {}, 20: {}}
    for n, r, a, _gm, _th, _old, new_mg, *_rest in VERIFIED_W14_JOBS:
        updates[n][(r, a)] = new_mg
    for (r, a), mg in CARRYOVER_N19.items():
        if (r, a) not in updates[19] or mg < updates[19][(r, a)]:
            updates[19][(r, a)] = mg
    for (r, a), mg in CARRYOVER_N20.items():
        if (r, a) not in updates[20] or mg < updates[20][(r, a)]:
            updates[20][(r, a)] = mg
    return updates


def emit_genum_caps_w14_deep_lean(out_path: Path) -> None:
    """Emit `LonelyRunner/Sieve/GenumCapsW14Deep.lean` purely in kernel-checked Lean 4."""
    updates = build_update_maps()
    lines: List[str] = [
        "module",
        "",
        "public import LonelyRunner.Sieve.GenumCapsK19Deep",
        "",
        "@[expose] public section",
        "",
        "/-!",
        "# Campaign A Wave 14 Deep `lr-genum` & Sharp-Putinar SOS Relation-Cell Caps (`GenumCapsW14Deep`)",
        "",
        "Additive pure-kernel module built on top of `LonelyRunner.Sieve.GenumCapsK19Deep`",
        "and `LonelyRunner.RelationCapsDeg2.genumCaps17_deg2` (zero edits to any frozen module).",
        "",
        "## Verified Wave 14 Tightened Cells (`16` direct enumerations + universal `0`-orbit `(7, 9)` carryover)",
        "",
        "### `n = 17` (`k = 18`, `genumCaps17_w14`, `30` cells)",
    ]
    for n, r, a, _gm, _th, old_c, new_c, _p, _l, _o, _t, _sha, note in VERIFIED_W14_JOBS:
        if n == 17:
            lines.append(f"- `({r}, {a})`: `{old_c} → {new_c}` ({note})")
    lines.extend(["", "### `n = 18` (`k = 19`, `genumCaps18_w14`, `35` cells)"])
    for n, r, a, _gm, _th, old_c, new_c, _p, _l, _o, _t, _sha, note in VERIFIED_W14_JOBS:
        if n == 18:
            lines.append(f"- `({r}, {a})`: `{old_c} → {new_c}` ({note})")
    lines.extend([
        "",
        "### `n = 19` (`k = 20`, `genumCaps19_w14`, `35` cells)",
        "- `(5, 11)`: `899 → 739` (0 orbits, pure enumeration at `n = 19`)",
        "- `(7, 9)`: `180075 → 149999` (universal `0`-orbit carryover from `n = 18`: `5p ⊂ 6p`)",
        "",
        "### `n = 20` (`k = 21`, `genumCaps20_w14`, `40` cells)",
        "- `(6, 10)`: `21999 → 20499` (0 orbits, pure enumeration at `n = 20`; `#1` binding cell)",
        "- `(7, 9)`: `180075 → 149999` (universal `0`-orbit carryover from `n = 18`: `3p ⊂ 6p`; beats `SpecCone` `172659`)",
        "",
        "All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),",
        "with zero `sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.",
        "-/",
        "",
        "namespace LonelyRunner.GenumCapsW14Deep",
        "",
        "open LonelyRunner",
        "open LonelyRunner.GenumCaps",
        "open LonelyRunner.GenumCapsExtra",
        "open LonelyRunner.RelationCapsDeg2",
        "open LonelyRunner.GenumCapsDeg2High",
        "open LonelyRunner.GenumCapsK19Deep",
        "",
    ])

    def emit_map_def(name: str, doc: str, base: str, upd: Dict[Tuple[int, int], int]) -> None:
        items = sorted(upd.items())
        lines.append(f"/-- {doc} -/")
        lines.append(f"def {name} : List CellCapEntry :=")
        lines.append(f"  {base}.map fun e =>")
        for idx, ((r, a), mg) in enumerate(items):
            kw = "if" if idx == 0 else "else if"
            lines.append(f"    {kw} e.r == {r} && e.a == {a} then {{ e with maxg := {mg} }}")
        lines.append("    else e")
        lines.append("")

    emit_map_def(
        "genumCaps17_w14",
        "Wave 14 deep 100%-sound relation-cell cap table for `n = 17` (`k = 18`, `30` cells).",
        "genumCaps17_deg2",
        updates[17],
    )
    emit_map_def(
        "genumCaps18_w14",
        "Wave 14 deep 100%-sound relation-cell cap table for `n = 18` (`k = 19`, `35` cells).",
        "genumCaps18_deep",
        updates[18],
    )
    emit_map_def(
        "genumCaps19_w14",
        "Wave 14 deep 100%-sound relation-cell cap table for `n = 19` (`k = 20`, `35` cells).",
        "genumCaps19_deep",
        updates[19],
    )
    emit_map_def(
        "genumCaps20_w14",
        "Wave 14 deep 100%-sound relation-cell cap table for `n = 20` (`k = 21`, `40` cells).",
        "genumCaps20_deep",
        updates[20],
    )

    # Pure-kernel parameter check for exact_params_sharp(17) used to crack (17, 5, 7) g = 531
    lines.extend([
        "/-- Pure-kernel verification that the sharp `n = 17` (`mOut = 10`) rational cutoff",
        "`xHi = 34907/100000`, `yCut = 93969/100000`, `tVal = 193969/6031` used by `thmk_deg3.rs`",
        "to refute `(17, 5, 7)` `g = 531` satisfies every precondition of both",
        "`RelationCapsCore.checkThmKMOutCert` and `RelationCapsDeg2.checkThmKMOutDeg2Cert`. -/",
        "theorem sharpParams17_ok :",
        "    let xHi : ℚ := mkRat 34907 100000",
        "    let yCut : ℚ := mkRat 93969 100000",
        "    let tVal : ℚ := mkRat 193969 6031",
        "    0 < xHi ∧",
        "    xHi ≤ mkRat 3141592 1000000 ∧",
        "    2 * mkRat 3141593 1000000 ≤ xHi * ((17 : ℚ) + 1) ∧",
        "    yCut < 1 ∧",
        "    yCut ≤ 1 - xHi ^ 2 * mkRat 1 2 + xHi ^ 4 * mkRat 1 24 - xHi ^ 6 * mkRat 1 720 ∧",
        "    tVal * (1 - yCut) = 1 + yCut := by",
        "  decide +kernel",
        "",
    ])

    # Pure-kernel table & cap checks
    check_props: List[str] = []
    for (r, a), mg in sorted(updates[17].items()):
        check_props.append(f"cellMaxg? genumCaps17_w14 {r} {a} = some {mg}")
    check_props.append("genumCaps17_w14.length = 30")
    for (r, a), mg in sorted(updates[18].items()):
        check_props.append(f"cellMaxg? genumCaps18_w14 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps18_w14 5 8 = some 418")
    check_props.append("cellMaxg? genumCaps18_w14 6 10 = some 23999")
    check_props.append("cellMaxg? genumCaps18_w14 6 11 = some 31499")
    check_props.append("genumCaps18_w14.length = 35")
    for (r, a), mg in sorted(updates[19].items()):
        check_props.append(f"cellMaxg? genumCaps19_w14 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps19_w14 6 11 = some 31499")
    check_props.append("genumCaps19_w14.length = 35")
    for (r, a), mg in sorted(updates[20].items()):
        check_props.append(f"cellMaxg? genumCaps20_w14 {r} {a} = some {mg}")
    check_props.append("genumCaps20_w14.length = 40")

    lines.append("/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsW14Deep`. -/")
    lines.append("theorem genumCapsW14Deep_checks :")
    for idx, prop in enumerate(check_props):
        sep = " ∧" if idx + 1 < len(check_props) else " := by"
        lines.append(f"    {prop}{sep}")
    rfls = ", ".join(["rfl"] * len(check_props))
    lines.append(f"  refine ⟨{rfls}⟩")
    lines.append("")
    lines.append("/-- Pure-kernel verification that every Wave 14 cap table strictly dominates (`≤`)")
    lines.append("its predecessor (`genumCaps17_deg2`, `genumCaps18_deep`, `genumCaps19_deep`, `genumCaps20_deep`). -/")
    lines.append("theorem genumCapsW14Deep_dominates :")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps17_w14 genumCaps17_deg2).all id = true ∧")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps18_w14 genumCaps18_deep).all id = true ∧")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps19_w14 genumCaps19_deep).all id = true ∧")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps20_w14 genumCaps20_deep).all id = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("end LonelyRunner.GenumCapsW14Deep")
    lines.append("")

    out_path.write_text("\n".join(lines))
    print(f"[emit-lean] Wrote {out_path} ({len(lines)} lines)")


def run_genum_repro(out_dir: Path, threads: int) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    for n, r, a, gmin, thmk, _old, exp_mg, _p, _l, _o, _t, _sha, _note in VERIFIED_W14_JOBS:
        out_json = out_dir / f"n{n}_r{r}_a{a}_g{gmin}.json"
        cmd = [
            str(GENUM_BIN),
            "cell",
            "--n",
            str(n),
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
        print(f"[run-genum] n={n} ({r},{a}) gmin={gmin} thmk={thmk} threads={threads}...", flush=True)
        subprocess.run(cmd, cwd=str(REPO_ROOT), check=True)
        d = json.loads(out_json.read_text())
        dt = time.time() - t0
        assert int(d["maxg"]) == exp_mg, f"Expected maxg={exp_mg}, got {d['maxg']}"
        print(
            f"  -> OK maxg={d['maxg']}, profs={d['profiles_count']}, leaves={d['leaves']}, "
            f"orbs={d['num_orbits']}, {dt:.2f}s, sha={d['sha256'][:16]}",
            flush=True,
        )


def run_stacked_audit() -> Dict[str, object]:
    """Compute exact stacked Track G waterfall across k = 18..21."""
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import audit_campaign_a_frontier as ac
    import probe_campaign_a_levers as pl

    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0)
    updates = build_update_maps()

    k19_deep_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {
        17: {},
        18: {
            (5, 8): (418, "k19deep"),
            (5, 9): (725, "k19deep"),
            (5, 10): (945, "k19deep"),
            (6, 8): (7499, "k19deep"),
            (6, 9): (16950, "k19deep"),
            (6, 10): (23999, "k19deep"),
            (6, 11): (31499, "k19deep"),
            (6, 13): (38999, "k19deep"),
        },
        19: {(6, 11): (31499, "k19deep")},
        20: {},
    }

    cone_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    k19_cone_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    w14_full_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}

    for n in (17, 18, 19, 20):
        cur = ac.load_caps_with_sources(n)
        ov_c: Dict[Tuple[int, int], Tuple[int, str]] = {}
        for r in (6, 7, 8):
            for a in range(r + 1, min(n, 15) + 1):
                c_sc = pl.compute_upgraded_sc_cap(n, r, a, "spectral_cone")
                if (r, a) in SPEC_CONE_EXACT_OVERRIDES[n]:
                    c_sc = min(c_sc, SPEC_CONE_EXACT_OVERRIDES[n][(r, a)])
                if c_sc < cur.get((r, a), (10**18, "scCap"))[0]:
                    ov_c[(r, a)] = (c_sc, "scCone")
        cone_ov[n] = ov_c

        # Combine SpecCone + K19Deep pointwise min
        ov_k19 = dict(ov_c)
        for (r, a), (mg, src) in k19_deep_ov[n].items():
            prev = ov_k19.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_k19[(r, a)] = (mg, src)
        k19_cone_ov[n] = ov_k19

        # Combine SpecCone + K19Deep + W14Deep pointwise min
        ov_w14 = dict(ov_k19)
        for (r, a), mg in updates[n].items():
            prev = ov_w14.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_w14[(r, a)] = (mg, "w14deep")
        w14_full_ov[n] = ov_w14

    stages = [
        ("S0. Wave-12 Base (Mix(.60,1/3)+Vor2D, g40, M512, Q256)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40, fix_k_eq_n=False)),
        ("S3. + CubeSharpCore (2A+2B+2C/D+5C, M2048, Q1024, 1/80)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True)),
        ("S4. + RelationCapsSpecCone (|S|=3,5 scCapCone)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=cone_ov[n])),
        ("S4b. + GenumCapsK19Deep (Wave 12 k=19 carryover)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=k19_cone_ov[n])),
        ("S5. + GenumCapsW14Deep (THIS WORK: W14-C)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w14_full_ov[n])),
    ]

    print(f"\n{'Stage':<56} | {'k=18 (step/cum)':>19} | {'k=19 (step/cum)':>19} | {'k=20 (step/cum)':>19} | {'k=21 (step/cum)':>19} | S2")
    print("-" * 148)
    base_b: Dict[int, float] = {}
    prev_b: Dict[int, float] = {}
    summary: Dict[str, object] = {"stages": []}
    for label, fn in stages:
        cols = []
        rec = {}
        all_ok = True
        for k in (18, 19, 20, 21):
            r = fn(k - 1)
            b = float(r["B_realized"])
            if k not in base_b:
                base_b[k] = b
                prev_b[k] = b
            sd = b - prev_b[k]
            cd = b - base_b[k]
            prev_b[k] = b
            if not r["closed"]:
                all_ok = False
            cols.append(f"{b:6.2f}({sd:+5.2f}/{cd:+5.2f})")
            rec[str(k)] = {
                "B": b,
                "step_delta": sd,
                "cum_delta": cd,
                "FP_mgn": float(r["FP_mgn"]),
                "closed": bool(r["closed"]),
                "peak_cell": list(r["peak_cell"]),
            }
        print(f"{label:<56} | {cols[0]:>19} | {cols[1]:>19} | {cols[2]:>19} | {cols[3]:>19} | {'OK' if all_ok else 'NO'}")
        summary["stages"].append({"label": label, "by_k": rec})

    # Print post-W14 top-10 binding cells per dimension
    print("\n=== Post-Wave-14 Stacked Top-10 Binding Cells (CubeSharpCore + SpecCone + GenumCapsW14Deep) ===")
    top_tables: Dict[str, List[Dict[str, object]]] = {}
    for k in (18, 19, 20, 21):
        n = k - 1
        caps_src = ac.load_caps_with_sources(n, extra_overrides=w14_full_ov[n])
        w_grid = m_cube.w_grid_for_n(n, fine_step=80)
        slices = [(w_grid[i], w_grid[i + 1]) for i in range(len(w_grid) - 1)]
        cs = [ac.flag_c(n, j) for j in range(1, n)]
        log_K = sum(math.log(c) for c in cs)
        log_tau = {rr: sum(math.log(cs[j]) for j in range(n - 1 - rr, n - 1)) for rr in range(0, min(n, 14))}
        cs_cache = (cs, log_K, log_tau)
        cell_max: Dict[Tuple[int, int], Tuple[float, int, str]] = {}
        for W_lo, W_hi in slices:
            avec = pl.compute_rpp_shifts_ext(
                m_cube, n, W_lo, W_hi, shift_den=1024, m_grid=2048, use_wlo_u0=True, fix_k_eq_n=True
            )
            h_cache: Dict[int, float] = {}
            for r in range(5, 9):
                for a in range(r + 1, min(n, 15) + 1):
                    dc, src = caps_src.get((r, a), (0, "missing"))
                    if dc <= 0:
                        continue
                    b, _, _ = ac.eval_single_cell(
                        m_cube, n, r, a, dc, avec, W_lo, W_hi, 1024, "vor2d", 0.0, h_cache, cs_cache, None
                    )
                    if (r, a) not in cell_max or b > cell_max[(r, a)][0]:
                        cell_max[(r, a)] = (b, dc, src)
        ranked = sorted(cell_max.items(), key=lambda kv: -kv[1][0])
        peak = ranked[0][1][0]
        print(f"--- k={k} (n={n}) Peak = {peak:.4f} ---")
        rows = []
        for idx, ((r, a), (b, dc, src)) in enumerate(ranked[:10], 1):
            print(f"  {idx:2d}. ({r},{a:2d}) B={b:8.4f} (d={b-peak:+6.3f}) cap={dc:>9d} [{src}]")
            rows.append({"rank": idx, "r": r, "a": a, "B": b, "delta": b - peak, "cap": dc, "src": src})
        top_tables[str(k)] = rows
    summary["top_tables"] = top_tables
    return summary


def main() -> None:
    ap = argparse.ArgumentParser(description="Campaign A Wave 14 (W14-C) deep lr-genum driver & Lean emitter")
    ap.add_argument("--run-genum", action="store_true", help="Reproduce all verified Wave 14 lr-genum runs")
    ap.add_argument("--emit-lean", action="store_true", help="Emit LonelyRunner/Sieve/GenumCapsW14Deep.lean")
    ap.add_argument("--audit", action="store_true", help="Run exact stacked Track G audit across k = 18..21")
    ap.add_argument("--threads", type=int, default=6, help="Thread cap for lr-genum (default: 6)")
    ap.add_argument("--genum-out-dir", type=Path, default=Path("/tmp/w14_deep_genum_repro"))
    ap.add_argument("--caps-lean", type=Path, default=DEFAULT_CAPS_LEAN)
    args = ap.parse_args()

    if args.run_genum:
        run_genum_repro(args.genum_out_dir, args.threads)
    if args.emit_lean:
        emit_genum_caps_w14_deep_lean(args.caps_lean)
    if args.audit:
        run_stacked_audit()


if __name__ == "__main__":
    main()
