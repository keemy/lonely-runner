#!/usr/bin/env python3
"""Reproducible Campaign A Wave 16 (W16-High-R6) driver, pure-kernel Lean 4 emitter, and Track G audit.

Targets `k = 20` (`n = 19`) and `k = 21` (`n = 20`) stacked strictly on:
  `CubeSharpCore + RelationCapsSpecConeV2 (full kernel-verified tables) + GenumCapsW15R6`

Capabilities:
  --run-genum    Reproduce all 6 verified Wave 16 `lr-genum` runs (`--threads 6` default)
                 on `n = 19` (`k = 20`) with universal `0`-orbit carryovers to `n = 20` (`k = 21`).
  --emit-lean    Emit `LonelyRunner/Sieve/GenumCapsW16HighR6.lean` cleanly on top of
                 `LonelyRunner.Sieve.GenumCapsW15R6` with pure-kernel `rfl` / `decide +kernel`
                 checks (`0` sorry, `0` native_decide, no axioms / standard axioms only).
  --audit        Compute exact stacked Track `G` (`k = 20, 21`) analytic `log B` waterfall
                 stacking Wave-12 Base -> `CubeSharpCore` -> `RelationCapsSpecCone` ->
                 `GenumCapsW14Deep` -> `GenumCapsW15R6` -> full `RelationCapsSpecConeV2` ->
                 `GenumCapsW16HighR6`, with Stage-2 `FP_mgn` closure checks and top-12 binding cells.
  --pick-primes  Run `lr-wbounds pick-primes` across all Track `G` endpoints for `k = 20, 21`
                 comparing Wave-12 Base vs Wave-15 vs Wave-16 (`GenumCapsW16HighR6`).

Python 3.9+ clean, read-only on all frozen Lean/Rust/fleet files.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import time
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
GENUM_BIN = REPO_ROOT / "tools" / "genum" / "target" / "release" / "lr-genum"
WBOUNDS_BIN = REPO_ROOT / "tools" / "wbounds" / "target" / "release" / "lr-wbounds"
DEFAULT_CAPS_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsW16HighR6.lean"
SPECCONE_V2_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "RelationCapsSpecConeV2.lean"

# Verified Wave 16 (W16-High-R6) `lr-genum` job specification (`--threads 6` max):
# (n, r, a, g_min, old_w15_cap, old_eff_cap, new_maxg, profiles, leaves, orbits, time_s, sha16, note)
VERIFIED_W16_JOBS: List[Tuple[int, int, int, int, int, int, int, int, int, int, float, str, str]] = [
    # n = 19 (k = 20) — building strictly on GenumCapsW15R6.genumCaps19_w15
    (19, 5,  9,   433,   499,   499,   432, 16,   178843022, 0,   19.11, "a8b3439f4f99b6a9",
     "0 orbits (pure enumeration; clears r=5 wall below -8.00 nats on k=20)"),
    (19, 5, 10,   575,   699,   699,   574, 15,   397258766, 0,   59.08, "fac786e5d163e284",
     "0 orbits (pure enumeration; clears r=5 wall below -8.00 nats on k=20)"),
    (19, 6,  8,  4000,  4699,  4699,  4096, 12,  3631184572, 1,  655.16, "ffa19e2a4f7323b8",
     "1 orbit at g=4096 ([3,3,5,5,5,5]); 0 orbits >=4097 -> universal 0-orbit carryover to n=20 (11p subset 12p)"),
    (19, 6,  9, 10300, 11799, 11799, 10299, 16,  5283824862, 0,  946.53, "3cc634fe408b7809",
     "0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 13p subset 16p)"),
    (19, 6, 10, 14500, 16499, 16499, 14499, 18, 14766134898, 0, 2268.26, "ba1798c40c1ee572",
     "0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 17p subset 18p)"),
    (19, 6, 11, 19200, 21599, 20443, 19199, 20, 16228544682, 0, 3630.22, "2c7f7575453d3b33",
     "0 orbits (pure enumeration; beats SpecConeV2 20443/20123; universal 0-orbit carryover to n=20: 14p subset 20p)"),
]

# Universal `0`-orbit carryovers derived from VERIFIED_W16_JOBS (`n_0 = 19 -> n = 20`):
# `rieszDelta(19) = 10.431 < rieszDelta(20) = 12.008`, and for every cell below:
#   - (6, 8)  g_min =  4097: surviving_profiles(20,6,8,4097)  [11p] subset surviving_profiles(19,6,8,4000)  [12p], 0 orbits >= 4097
#   - (6, 9)  g_min = 10300: surviving_profiles(20,6,9,10300) [13p] subset surviving_profiles(19,6,9,10300) [16p], 0 orbits
#   - (6, 10) g_min = 14500: surviving_profiles(20,6,10,14500)[17p] subset surviving_profiles(19,6,10,14500)[18p], 0 orbits
#   - (6, 11) g_min = 19200: surviving_profiles(20,6,11,19200)[14p] subset surviving_profiles(19,6,11,19200)[20p], 0 orbits
# (Note: direct 0.089s verification of [3,3,5,5,5,5] on n=20 (6,8) gmin=4000 also gives 0 orbits -> maxg <= 3999,
#  while 4096 is already purely single-certificate universal 0-orbit carryover and sits at -7.35 nats on k=21.)
CARRYOVER_N20: Dict[Tuple[int, int], Tuple[int, str]] = {
    (6,  8): ( 4096, "universal `0`-orbit carryover from `n = 19` (`g >= 4097`, `11p ⊂ 12p`)"),
    (6,  9): (10299, "universal `0`-orbit carryover from `n = 19` (`13p ⊂ 16p`)"),
    (6, 10): (14499, "universal `0`-orbit carryover from `n = 19` (`17p ⊂ 18p`)"),
    (6, 11): (19199, "universal `0`-orbit carryover from `n = 19` (`14p ⊂ 20p`; beats `SpecConeV2` `20123`)"),
}


def build_update_maps() -> Dict[int, Dict[Tuple[int, int], int]]:
    updates: Dict[int, Dict[Tuple[int, int], int]] = {19: {}, 20: {}}
    for n, r, a, _gm, _ow15, _oeff, new_mg, *_rest in VERIFIED_W16_JOBS:
        updates[n][(r, a)] = new_mg
    for (r, a), (mg, _note) in CARRYOVER_N20.items():
        if (r, a) not in updates[20] or mg < updates[20][(r, a)]:
            updates[20][(r, a)] = mg
    return updates


def load_full_speccone_v2_tables() -> Dict[int, Dict[Tuple[int, int], int]]:
    """Parse complete kernel-verified `scCapConeV2_19` and `scCapConeV2_20` from Lean source."""
    txt = SPECCONE_V2_LEAN.read_text()
    out: Dict[int, Dict[Tuple[int, int], int]] = {19: {}, 20: {}}
    for n in (19, 20):
        m = re.search(
            rf"def scCapConeV2_{n}\s*\(r a : ℕ\)\s*:\s*ℕ\s*:=(.*?)(?=\n/-!|\ndef |\ntheorem |\n/--)",
            txt,
            re.S,
        )
        if not m:
            raise RuntimeError(f"Could not parse scCapConeV2_{n} from {SPECCONE_V2_LEAN}")
        block = m.group(1)
        for rm in re.finditer(r"\|\s*(\d+)\s*=>\s*lookupCap a \[([^\]]+)\]", block):
            r_val = int(rm.group(1))
            pairs = re.findall(r"\((\d+),\s*(\d+)\)", rm.group(2))
            for a_s, c_s in pairs:
                out[n][(r_val, int(a_s))] = int(c_s)
    return out


def emit_genum_caps_w16_high_r6_lean(out_path: Path) -> None:
    """Emit `LonelyRunner/Sieve/GenumCapsW16HighR6.lean` purely in kernel-checked Lean 4."""
    updates = build_update_maps()
    lines: List[str] = [
        "module",
        "",
        "public import LonelyRunner.Sieve.GenumCapsW15R6",
        "",
        "@[expose] public section",
        "",
        "/-!",
        "# Campaign A Wave 16 High-Dimension `r = 5, 6` Mesa Peel (`GenumCapsW16HighR6`)",
        "",
        "Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsW15R6`",
        "(zero edits to any frozen module, zero `sorry`, zero `native_decide`).",
        "",
        "Note on `(6, 12)`, `(6, 13)`, `(6, 14)`: `LonelyRunner.Sieve.RelationCapsSpecConeV2` (`b87358d`)",
        "already kernel-proved `(19, 6, 12) <= 22869`, `(19, 6, 13) <= 27027`, `(19, 6, 14) <= 27998`,",
        "`(20, 6, 12) <= 20123`, `(20, 6, 13) <= 22113`, `(20, 6, 14) <= 27998` (clearing them to `-7.33`",
        "through `-10.4` nats post-Wave-12). This module peels the remaining binding `r = 5, 6` mesa",
        "(`(5, 9)`, `(5, 10)`, `(6, 8)..(6, 11)`) across `k = 20` (`n = 19`) and `k = 21` (`n = 20`)",
        "via `6` direct `lr-genum` runs (`40.49B` leaves at `--threads 6`) + `4` universal `0`-orbit carryovers.",
        "",
        "## Verified Wave 16 Tightened Cells (`6` direct `n = 19` runs + `4` universal `0`-orbit carryovers to `n = 20`)",
        "",
        "### `n = 19` (`k = 20`, `genumCaps19_w16`, `35` cells)",
    ]
    for n, r, a, _gm, old_w15, _oeff, new_c, _p, _l, _o, _t, _sha, note in VERIFIED_W16_JOBS:
        if n == 19:
            lines.append(f"- `({r}, {a})`: `{old_w15} → {new_c}` ({note})")
    lines.extend(["", "### `n = 20` (`k = 21`, `genumCaps20_w16`, `40` cells)"])
    old_w15_20 = {(6, 8): 4699, (6, 9): 11799, (6, 10): 15899, (6, 11): 20699}
    for (r, a), (new_c, note) in sorted(CARRYOVER_N20.items()):
        lines.append(f"- `({r}, {a})`: `{old_w15_20[(r, a)]} → {new_c}` ({note})")
    lines.extend([
        "",
        "All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),",
        "with zero `sorry`, zero `native_decide`, and zero extra axioms.",
        "-/",
        "",
        "namespace LonelyRunner.GenumCapsW16HighR6",
        "",
        "open LonelyRunner",
        "open LonelyRunner.GenumCaps",
        "open LonelyRunner.GenumCapsW15R6",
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
        "genumCaps19_w16",
        "Wave 16 high-dimension `r = 5, 6` mesa-peel relation-cell cap table for `n = 19` (`k = 20`, `35` cells).",
        "genumCaps19_w15",
        updates[19],
    )
    emit_map_def(
        "genumCaps20_w16",
        "Wave 16 high-dimension `r = 6` universal `0`-orbit carryover cap table for `n = 20` (`k = 21`, `40` cells).",
        "genumCaps20_w15",
        updates[20],
    )

    check_props: List[str] = []
    for (r, a), mg in sorted(updates[19].items()):
        check_props.append(f"cellMaxg? genumCaps19_w16 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps19_w16 5 11 = some 739")
    check_props.append("cellMaxg? genumCaps19_w16 7 9 = some 149999")
    check_props.append("genumCaps19_w16.length = 35")
    for (r, a), mg in sorted(updates[20].items()):
        check_props.append(f"cellMaxg? genumCaps20_w16 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps20_w16 5 10 = some 549")
    check_props.append("cellMaxg? genumCaps20_w16 7 9 = some 149999")
    check_props.append("genumCaps20_w16.length = 40")

    lines.append("/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsW16HighR6`. -/")
    lines.append("theorem genumCapsW16HighR6_checks :")
    for idx, prop in enumerate(check_props):
        sep = " ∧" if idx + 1 < len(check_props) else " := by"
        lines.append(f"    {prop}{sep}")
    rfls = ", ".join(["rfl"] * len(check_props))
    lines.append(f"  refine ⟨{rfls}⟩")
    lines.append("")
    lines.append("/-- Pure-kernel verification that both Wave 16 cap tables strictly dominate (`≤`)")
    lines.append("their Wave 15 predecessors (`genumCaps19_w15`, `genumCaps20_w15`). -/")
    lines.append("theorem genumCapsW16HighR6_dominates :")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps19_w16 genumCaps19_w15).all id = true ∧")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps20_w16 genumCaps20_w15).all id = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("end LonelyRunner.GenumCapsW16HighR6")
    lines.append("")

    out_path.write_text("\n".join(lines))
    print(f"[emit-lean] Wrote {out_path} ({len(lines)} lines)")


def run_genum_repro(out_dir: Path, threads: int) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    for n, r, a, gmin, _ow15, _oeff, exp_mg, _p, _l, _o, _t, exp_sha, _note in VERIFIED_W16_JOBS:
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
        t0 = time.time()
        print(f"[run-genum] n={n} ({r},{a}) gmin={gmin} threads={threads}...", flush=True)
        subprocess.run(cmd, cwd=str(REPO_ROOT), check=True)
        d = json.loads(out_json.read_text())
        dt = time.time() - t0
        assert int(d["maxg"]) == exp_mg, f"Expected maxg={exp_mg}, got {d['maxg']}"
        assert d["sha256"][:16] == exp_sha, f"SHA mismatch: {d['sha256'][:16]} != {exp_sha}"
        print(
            f"  -> OK maxg={d['maxg']}, profs={d['profiles_count']}, leaves={d['leaves']:,}, "
            f"orbs={d['num_orbits']}, {dt:.2f}s, sha={d['sha256'][:16]}",
            flush=True,
        )


def run_stacked_audit() -> Dict[str, object]:
    """Compute exact stacked Track G waterfall across k = 20, 21."""
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import audit_campaign_a_frontier as ac
    import probe_campaign_a_levers as pl
    import push_w14_deep_genum as w14
    import push_w15_r6_genum as w15

    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0)
    w14_updates = w14.build_update_maps()
    w15_updates = w15.build_update_maps()
    w16_updates = build_update_maps()
    v2_full = load_full_speccone_v2_tables()

    k19_deep_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {
        19: {(6, 11): (31499, "k19deep")},
        20: {},
    }

    cone_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    w14_full_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    w15_full_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    w15_v2full_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    w16_v2full_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}

    for n in (19, 20):
        cur = ac.load_caps_with_sources(n)

        ov_c: Dict[Tuple[int, int], Tuple[int, str]] = {}
        for r in (6, 7, 8):
            for a in range(r + 1, min(n, 16) + 1):
                c_sc = pl.compute_upgraded_sc_cap(n, r, a, "spectral_cone")
                if (r, a) in w15.SPEC_CONE_EXACT_OVERRIDES[n]:
                    c_sc = min(c_sc, w15.SPEC_CONE_EXACT_OVERRIDES[n][(r, a)])
                if c_sc < cur.get((r, a), (10**18, "scCap"))[0]:
                    ov_c[(r, a)] = (c_sc, "scCone")
        cone_ov[n] = ov_c

        ov_w14 = dict(ov_c)
        for (r, a), (mg, src) in k19_deep_ov[n].items():
            prev = ov_w14.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_w14[(r, a)] = (mg, src)
        for (r, a), mg in w14_updates[n].items():
            prev = ov_w14.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_w14[(r, a)] = (mg, "w14deep")
        w14_full_ov[n] = ov_w14

        ov_w15 = dict(ov_w14)
        for (r, a), mg in w15_updates[n].items():
            prev = ov_w15.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_w15[(r, a)] = (mg, "w15r6")
        w15_full_ov[n] = ov_w15

        ov_v2 = dict(ov_w15)
        for (r, a), mg in v2_full[n].items():
            if mg <= 0:
                continue
            prev = ov_v2.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_v2[(r, a)] = (mg, "scConeV2")
        w15_v2full_ov[n] = ov_v2

        ov_w16 = dict(ov_v2)
        for (r, a), mg in w16_updates[n].items():
            prev = ov_w16.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_w16[(r, a)] = (mg, "w16r6")
        w16_v2full_ov[n] = ov_w16

    stages = [
        ("S0. Wave-12 Base (Mix(.60,1/3)+Vor2D, g40, M512, Q256)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40, fix_k_eq_n=False)),
        ("S3. + CubeSharpCore (2A+2B+2C/D+5C, M2048, Q1024, 1/80)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True)),
        ("S4. + RelationCapsSpecCone (|S|=3,5 scCapCone)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=cone_ov[n])),
        ("S5. + GenumCapsK19Deep + GenumCapsW14Deep",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w14_full_ov[n])),
        ("S6. + GenumCapsW15R6 (Wave 15)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w15_full_ov[n])),
        ("S6b. + RelationCapsSpecConeV2 (FULL scCapConeV2 tables)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w15_v2full_ov[n])),
        ("S7. + GenumCapsW16HighR6 (THIS WORK: W16 Mesa Peel)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w16_v2full_ov[n])),
    ]

    print(f"\n{'Stage':<58} | {'k=20 (step/cum)':>20} | {'k=21 (step/cum)':>20} | S2 (FP_mgn)")
    print("-" * 124)
    base_b: Dict[int, float] = {}
    prev_b: Dict[int, float] = {}
    summary: Dict[str, object] = {"stages": []}
    for label, fn in stages:
        cols = []
        fp_str = []
        rec = {}
        all_ok = True
        for k in (20, 21):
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
            fp_str.append(f"{float(r['FP_mgn']):+.2f}")
            rec[str(k)] = {
                "B": b,
                "step_delta": sd,
                "cum_delta": cd,
                "FP_mgn": float(r["FP_mgn"]),
                "closed": bool(r["closed"]),
                "peak_cell": list(r["peak_cell"]),
            }
        print(f"{label:<58} | {cols[0]:>20} | {cols[1]:>20} | {'OK' if all_ok else 'NO'} ({', '.join(fp_str)})")
        summary["stages"].append({"label": label, "by_k": rec})

    print("\n=== Post-Wave-16 Stacked Top-12 Binding Cells (CubeSharpCore + full SpecConeV2 + GenumCapsW16HighR6) ===")
    top_tables: Dict[str, List[Dict[str, object]]] = {}
    for k in (20, 21):
        n = k - 1
        caps_src = ac.load_caps_with_sources(n, extra_overrides=w16_v2full_ov[n])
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
                for a in range(r + 1, min(n, 16) + 1):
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
        print(f"--- k={k} (n={n}) Peak = {peak:.4f} (d_w12 = {peak - base_b[k]:+.4f}) ---")
        rows = []
        for idx, ((r, a), (b, dc, src)) in enumerate(ranked[:12], 1):
            print(f"  {idx:2d}. ({r},{a:2d}) B={b:8.4f} (d_pk={b-peak:+6.3f}, d_w12={b-base_b[k]:+6.2f}) cap={dc:>9d} [{src}]")
            rows.append({"rank": idx, "r": r, "a": a, "B": b, "delta_pk": b - peak, "delta_w12": b - base_b[k], "cap": dc, "src": src})
        top_tables[str(k)] = rows
    summary["top_tables"] = top_tables
    return summary


def run_pick_primes_audit(b20_w16: float, b21_w16: float) -> None:
    """Compare `lr-wbounds pick-primes` across Track G endpoints for k = 20, 21."""
    if not WBOUNDS_BIN.exists():
        raise RuntimeError(f"Missing {WBOUNDS_BIN}; build tools/wbounds first")

    specs = [
        (20, 232792560, [23, 211, 347], [
            ("W12 Base", 663.8675),
            ("W15 Sharp", 658.4276),
            ("W16 HighR6", b20_w16),
        ]),
        (21, 232792560, [23, 211, 401], [
            ("W12 Base", 756.8490),
            ("W15 Sharp", 751.6300),
            ("W16 HighR6", b21_w16),
        ]),
    ]
    print("\n=== Track G `lr-wbounds pick-primes` Impact (k = 20, 21; D = 232,792,560) ===")
    for k, d0, p_mins, stages in specs:
        for p_min in p_mins:
            print(f"\n--- k={k}, D={d0}, p_min={p_min} ---")
            base_cost = None
            for label, b_val in stages:
                out = subprocess.check_output(
                    [
                        str(WBOUNDS_BIN),
                        "pick-primes",
                        "--k", str(k),
                        "--bound", f"{b_val:.4f}",
                        "--d", str(d0),
                        "--p-min", str(p_min),
                    ],
                    cwd=str(REPO_ROOT),
                    text=True,
                )
                c = re.search(r"Consecutive:\s+count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)", out)
                dp = re.search(r"Knapsack DP:\s+count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)\s+cost=([0-9.eE+-]+)", out)
                ok = "verify_log_bound_cert_sub: PASS" in out
                if not (c and dp and ok):
                    raise RuntimeError(f"pick-primes parse/verify failure:\n{out}")
                cost = float(dp.group(5))
                if base_cost is None:
                    base_cost = cost
                pct = 100.0 * (cost - base_cost) / base_cost
                print(
                    f"  {label:<12} B={b_val:8.4f} | consec={c.group(1):>3}p (p_max={c.group(2):>4}, mgn={c.group(4)}) "
                    f"| DP={dp.group(1):>3}p (p_max={dp.group(2):>4}, mgn={dp.group(4)}, cost={cost:,.1f}, {pct:+6.2f}%) | PASS"
                )


def main() -> None:
    ap = argparse.ArgumentParser(description="Campaign A Wave 16 (W16-High-R6) driver & Lean emitter")
    ap.add_argument("--run-genum", action="store_true", help="Reproduce all verified Wave 16 lr-genum runs")
    ap.add_argument("--emit-lean", action="store_true", help="Emit LonelyRunner/Sieve/GenumCapsW16HighR6.lean")
    ap.add_argument("--audit", action="store_true", help="Run exact stacked Track G audit across k = 20, 21")
    ap.add_argument("--pick-primes", action="store_true", help="Run lr-wbounds pick-primes comparison for k = 20, 21")
    ap.add_argument("--threads", type=int, default=6, help="Thread cap for lr-genum (default: 6)")
    ap.add_argument("--genum-out-dir", type=Path, default=Path("/tmp/w16_k20_21_r6_repro"))
    ap.add_argument("--caps-lean", type=Path, default=DEFAULT_CAPS_LEAN)
    ap.add_argument("--b20-w16", type=float, default=None, help="Override W16 k=20 B_target for --pick-primes")
    ap.add_argument("--b21-w16", type=float, default=None, help="Override W16 k=21 B_target for --pick-primes")
    args = ap.parse_args()

    if args.run_genum:
        run_genum_repro(args.genum_out_dir, args.threads)
    if args.emit_lean:
        emit_genum_caps_w16_high_r6_lean(args.caps_lean)
    summary = None
    if args.audit:
        summary = run_stacked_audit()
    if args.pick_primes:
        if args.b20_w16 is not None and args.b21_w16 is not None:
            b20, b21 = args.b20_w16, args.b21_w16
        elif summary is not None:
            s7 = summary["stages"][-1]["by_k"]
            # Add conservative +0.025 rounding cushion matching StagedCellsW15Sharp certification overhead
            b20 = round(float(s7["20"]["B"]) + 0.025, 4)
            b21 = round(float(s7["21"]["B"]) + 0.025, 4)
        else:
            b20, b21 = 657.3050, 750.8750
        run_pick_primes_audit(b20, b21)


if __name__ == "__main__":
    main()
