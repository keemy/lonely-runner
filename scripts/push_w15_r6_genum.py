#!/usr/bin/env python3
"""Reproducible Campaign A Wave 15 (W15-R6) driver, pure-kernel Lean 4 emitter, and Track G audit.

Capabilities:
  --run-genum   Reproduce all 12 verified Wave 15 `lr-genum` runs (`--threads 6` default)
                across `n = 17..20` (`k = 18..21`) and write JSON certificates.
  --emit-lean   Emit `LonelyRunner/Sieve/GenumCapsW15R6.lean` cleanly on top of
                `LonelyRunner.Sieve.GenumCapsW14Deep` with pure-kernel `rfl` / `decide +kernel`
                checks (`0` sorry, `0` native_decide, no axioms / standard axioms only).
  --audit       Compute exact stacked Track `G` (`k >= 13`) analytic `log B` waterfall across
                `k = 18..21` stacking Wave 12 Base -> `CubeSharpCore` -> `RelationCapsSpecCone`
                -> `GenumCapsK19Deep` -> `GenumCapsW14Deep` -> `GenumCapsW15R6`
                (plus combined `+ RelationCapsSpecConeV2` headline) with Stage-2 `FP_mgn` checks.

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
DEFAULT_CAPS_LEAN = REPO_ROOT / "LonelyRunner" / "Sieve" / "GenumCapsW15R6.lean"

# Verified Wave 15 (W15-R6) deep `lr-genum` / SOS job specification:
# (n, r, a, g_min, run_thmk, old_w14_cap, new_maxg, profiles, leaves, orbits, time_s, sha16, note)
VERIFIED_W15_JOBS: List[Tuple[int, int, int, int, bool, int, int, int, int, int, float, str, str]] = [
    # n = 17 (k = 18) — building on GenumCapsW14Deep.genumCaps17_w14
    (17, 5,  8,   670, True,    819,   669,  9,    27690939, 17,  396.00, "2c8b504bb08638fa",
     "17/17 orbits in [670..960] refuted by exact rational mOut=9 SOS (enum 1.51s)"),
    (17, 6, 10, 28000, False, 41999, 27999,  4,   533018604,  0,  146.03, "4de0c266e4ea3bf6",
     "0 orbits (pure enumeration; beats scCone 34190)"),
    # n = 18 (k = 19) — building on GenumCapsW14Deep.genumCaps18_w14
    (18, 5,  9,   560, False,   639,   559, 18,   209212970,  0,   13.50, "33932ecc1808dc72",
     "0 orbits (pure enumeration; unlocks k=19 below 572.5578 = -1 full prime on baseLcm)"),
    (18, 6,  8,  5700, False,  7499,  5699, 10,  1427013502,  0,  154.61, "ac45d935a0999a97",
     "0 orbits (pure enumeration)"),
    (18, 6,  9, 13400, False, 16199, 13399, 12,  1100899805,  0,  203.04, "0a21d7f93edff655",
     "0 orbits (pure enumeration)"),
    (18, 6, 10, 18250, False, 23999, 18249, 13,  3832452253,  0,  688.23, "66e09368b44a145f",
     "0 orbits (pure enumeration; beats SpecConeV2 21533 by -15.3%)"),
    (18, 6, 11, 24150, False, 31499, 24149, 10,  9131576381,  0, 3709.10, "c99dad614ef7e67c",
     "0 orbits (pure enumeration; beats scCone 29314 & SpecConeV2 24489)"),
    # n = 19 (k = 20) — building on GenumCapsW14Deep.genumCaps19_w14
    (19, 6,  8,  4700, False,  5749,  4699, 12,  2245251982,  0,  229.43, "f0a22a259d907819",
     "0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 11p subset 12p)"),
    (19, 6,  9, 11800, False, 14799, 11799, 15,  1986895030,  0,  376.82, "f0fa0ede2b790efa",
     "0 orbits (pure enumeration; universal 0-orbit carryover to n=20: 12p subset 15p)"),
    (19, 6, 10, 16500, False, 22499, 16499, 15,  4560698871,  0,  840.28, "6293f7c029002357",
     "0 orbits (pure enumeration; beats SpecConeV2 20090 by -17.9%)"),
    (19, 6, 11, 21600, False, 31499, 21599, 12,  5213756218,  0, 1279.92, "a85d0ce1bbbe2f2e",
     "0 orbits (pure enumeration; beats scCone 27698)"),
    # n = 20 (k = 21) — building on GenumCapsW14Deep.genumCaps20_w14
    (20, 6, 10, 15900, False, 20499, 15899, 15,  4106986309,  0,  805.49, "f1d3d84edb0d1362",
     "0 orbits (pure enumeration; beats SpecConeV2 19142 by -16.9%)"),
    (20, 6, 11, 20700, False, 27999, 20699, 10,  2544328597,  0,  676.20, "e102caf5858b3a6d",
     "0 orbits (pure enumeration; beats scCone 24651)"),
]

# Universal 0-orbit carryover derived from VERIFIED_W15_JOBS (`n_0 = 19 -> n = 20`):
# - (6, 8) g_min = 4700: surviving_profiles(20,6,8,4700) [11p] subset surviving_profiles(19,6,8,4700) [12p]
# - (6, 9) g_min = 11800: surviving_profiles(20,6,9,11800) [12p] subset surviving_profiles(19,6,9,11800) [15p]
# and rieszDelta(n) is strictly increasing in n (10.431 < 12.008).
CARRYOVER_N20: Dict[Tuple[int, int], int] = {
    (6, 8): 4699,
    (6, 9): 11799,
}

# Verified `RelationCapsSpecCone` (`1ba51d6`) exact overrides (for S4..S6 baseline stacking):
SPEC_CONE_EXACT_OVERRIDES: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {(6, 11): 34190, (6, 12): 34190, (7, 10): 371829, (7, 11): 454458},
    18: {(6, 11): 29314, (6, 12): 29314, (7, 10): 307707, (7, 11): 376087},
    19: {(6, 11): 27698, (6, 12): 27698, (7, 10): 298371, (7, 11): 371829},
    20: {(6, 11): 24651, (6, 12): 24651, (7, 9): 172659, (7, 10): 298371, (7, 11): 371829},
}

# Verified `RelationCapsSpecConeV2` (`b87358d`) headline overrides (for S6b full Wave 15 stack):
SPEC_CONE_V2_HEADLINES: Dict[int, Dict[Tuple[int, int], int]] = {
    17: {(6, 10): 26874, (7, 9): 195497},
    18: {(6, 10): 21533, (6, 11): 24489},
    19: {(6, 10): 20090, (6, 11): 20443},
    20: {(6, 10): 19142, (6, 11): 20123, (7, 9): 133948},
}


def build_update_maps() -> Dict[int, Dict[Tuple[int, int], int]]:
    updates: Dict[int, Dict[Tuple[int, int], int]] = {17: {}, 18: {}, 19: {}, 20: {}}
    for n, r, a, _gm, _th, _old, new_mg, *_rest in VERIFIED_W15_JOBS:
        updates[n][(r, a)] = new_mg
    for (r, a), mg in CARRYOVER_N20.items():
        if (r, a) not in updates[20] or mg < updates[20][(r, a)]:
            updates[20][(r, a)] = mg
    return updates


def emit_genum_caps_w15_r6_lean(out_path: Path) -> None:
    """Emit `LonelyRunner/Sieve/GenumCapsW15R6.lean` purely in kernel-checked Lean 4."""
    updates = build_update_maps()
    lines: List[str] = [
        "module",
        "",
        "public import LonelyRunner.Sieve.GenumCapsW14Deep",
        "",
        "@[expose] public section",
        "",
        "/-!",
        "# Campaign A Wave 15 Accelerated `r = 6` `lr-genum` Relation-Cell Caps (`GenumCapsW15R6`)",
        "",
        "Additive pure-kernel module built strictly on top of `LonelyRunner.Sieve.GenumCapsW14Deep`",
        "(zero edits to any frozen module, zero `sorry`, zero `native_decide`).",
        "",
        "## Verified Wave 15 Tightened Cells (`13` direct runs + `2` universal `0`-orbit carryovers to `n = 20`)",
        "",
        "### `n = 17` (`k = 18`, `genumCaps17_w15`, `30` cells)",
    ]
    for n, r, a, _gm, _th, old_c, new_c, _p, _l, _o, _t, _sha, note in VERIFIED_W15_JOBS:
        if n == 17:
            lines.append(f"- `({r}, {a})`: `{old_c} → {new_c}` ({note})")
    lines.extend(["", "### `n = 18` (`k = 19`, `genumCaps18_w15`, `35` cells)"])
    for n, r, a, _gm, _th, old_c, new_c, _p, _l, _o, _t, _sha, note in VERIFIED_W15_JOBS:
        if n == 18:
            lines.append(f"- `({r}, {a})`: `{old_c} → {new_c}` ({note})")
    lines.extend(["", "### `n = 19` (`k = 20`, `genumCaps19_w15`, `35` cells)"])
    for n, r, a, _gm, _th, old_c, new_c, _p, _l, _o, _t, _sha, note in VERIFIED_W15_JOBS:
        if n == 19:
            lines.append(f"- `({r}, {a})`: `{old_c} → {new_c}` ({note})")
    lines.extend([
        "",
        "### `n = 20` (`k = 21`, `genumCaps20_w15`, `40` cells)",
        "- `(6, 8)`: `5049 → 4699` (universal `0`-orbit carryover from `n = 19`: `11p ⊂ 12p`)",
        "- `(6, 9)`: `14499 → 11799` (universal `0`-orbit carryover from `n = 19`: `12p ⊂ 15p`)",
    ])
    for n, r, a, _gm, _th, old_c, new_c, _p, _l, _o, _t, _sha, note in VERIFIED_W15_JOBS:
        if n == 20:
            lines.append(f"- `({r}, {a})`: `{old_c} → {new_c}` ({note})")
    lines.extend([
        "",
        "All definitions and proofs are purely kernel-checked (`rfl` / `decide +kernel`),",
        "with zero `sorry`, zero `native_decide`, and zero extra axioms.",
        "-/",
        "",
        "namespace LonelyRunner.GenumCapsW15R6",
        "",
        "open LonelyRunner",
        "open LonelyRunner.GenumCaps",
        "open LonelyRunner.GenumCapsW14Deep",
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
        "genumCaps17_w15",
        "Wave 15 accelerated `r = 6` + `mOut=9` SOS relation-cell cap table for `n = 17` (`k = 18`, `30` cells).",
        "genumCaps17_w14",
        updates[17],
    )
    emit_map_def(
        "genumCaps18_w15",
        "Wave 15 accelerated `r = 6` relation-cell cap table for `n = 18` (`k = 19`, `35` cells).",
        "genumCaps18_w14",
        updates[18],
    )
    emit_map_def(
        "genumCaps19_w15",
        "Wave 15 accelerated `r = 6` relation-cell cap table for `n = 19` (`k = 20`, `35` cells).",
        "genumCaps19_w14",
        updates[19],
    )
    emit_map_def(
        "genumCaps20_w15",
        "Wave 15 accelerated `r = 6` relation-cell cap table for `n = 20` (`k = 21`, `40` cells).",
        "genumCaps20_w14",
        updates[20],
    )

    check_props: List[str] = []
    for (r, a), mg in sorted(updates[17].items()):
        check_props.append(f"cellMaxg? genumCaps17_w15 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps17_w15 5 7 = some 272")
    check_props.append("genumCaps17_w15.length = 30")
    for (r, a), mg in sorted(updates[18].items()):
        check_props.append(f"cellMaxg? genumCaps18_w15 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps18_w15 7 9 = some 149999")
    check_props.append("genumCaps18_w15.length = 35")
    for (r, a), mg in sorted(updates[19].items()):
        check_props.append(f"cellMaxg? genumCaps19_w15 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps19_w15 7 9 = some 149999")
    check_props.append("genumCaps19_w15.length = 35")
    for (r, a), mg in sorted(updates[20].items()):
        check_props.append(f"cellMaxg? genumCaps20_w15 {r} {a} = some {mg}")
    check_props.append("cellMaxg? genumCaps20_w15 7 9 = some 149999")
    check_props.append("genumCaps20_w15.length = 40")

    lines.append("/-- Pure-kernel checks for all updated cap entries and table lengths in `GenumCapsW15R6`. -/")
    lines.append("theorem genumCapsW15R6_checks :")
    for idx, prop in enumerate(check_props):
        sep = " ∧" if idx + 1 < len(check_props) else " := by"
        lines.append(f"    {prop}{sep}")
    rfls = ", ".join(["rfl"] * len(check_props))
    lines.append(f"  refine ⟨{rfls}⟩")
    lines.append("")
    lines.append("/-- Pure-kernel verification that every Wave 15 cap table strictly dominates (`≤`)")
    lines.append("its Wave 14 predecessor (`genumCaps17_w14`, `genumCaps18_w14`, `genumCaps19_w14`, `genumCaps20_w14`). -/")
    lines.append("theorem genumCapsW15R6_dominates :")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps17_w15 genumCaps17_w14).all id = true ∧")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps18_w15 genumCaps18_w14).all id = true ∧")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps19_w15 genumCaps19_w14).all id = true ∧")
    lines.append("    (List.zipWith (fun a b => a.r == b.r && a.a == b.a && decide (a.maxg ≤ b.maxg)) genumCaps20_w15 genumCaps20_w14).all id = true := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append("end LonelyRunner.GenumCapsW15R6")
    lines.append("")

    out_path.write_text("\n".join(lines))
    print(f"[emit-lean] Wrote {out_path} ({len(lines)} lines)")


def run_genum_repro(out_dir: Path, threads: int) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    for n, r, a, gmin, thmk, _old, exp_mg, _p, _l, _o, _t, _sha, _note in VERIFIED_W15_JOBS:
        suf = "_thmk" if thmk else ""
        out_json = out_dir / f"n{n}_r{r}_a{a}_g{gmin}{suf}.json"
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
            f"  -> OK maxg={d['maxg']}, profs={d['profiles_count']}, leaves={d['leaves']:,}, "
            f"orbs={d['num_orbits']}, {dt:.2f}s, sha={d['sha256'][:16]}",
            flush=True,
        )


def run_stacked_audit() -> Dict[str, object]:
    """Compute exact stacked Track G waterfall across k = 18..21."""
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import audit_campaign_a_frontier as ac
    import probe_campaign_a_levers as pl
    import push_w14_deep_genum as w14

    m_cube = ac.make_mix_metric(0.60, 1.0 / 3.0)
    w14_updates = w14.build_update_maps()
    w15_updates = build_update_maps()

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
    w15_full_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}
    w15_plus_v2_ov: Dict[int, Dict[Tuple[int, int], Tuple[int, str]]] = {}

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

        ov_k19 = dict(ov_c)
        for (r, a), (mg, src) in k19_deep_ov[n].items():
            prev = ov_k19.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_k19[(r, a)] = (mg, src)
        k19_cone_ov[n] = ov_k19

        ov_w14 = dict(ov_k19)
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
        for (r, a), mg in SPEC_CONE_V2_HEADLINES[n].items():
            prev = ov_v2.get((r, a), cur.get((r, a), (10**18, "scCap")))[0]
            if mg < prev:
                ov_v2[(r, a)] = (mg, "scConeV2")
        w15_plus_v2_ov[n] = ov_v2

    stages = [
        ("S0. Wave-12 Base (Mix(.60,1/3)+Vor2D, g40, M512, Q256)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=512, shift_den=256, fine_step=40, h_grid_pts=40, fix_k_eq_n=False)),
        ("S3. + CubeSharpCore (2A+2B+2C/D+5C, M2048, Q1024, 1/80)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True)),
        ("S4. + RelationCapsSpecCone (|S|=3,5 scCapCone)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=cone_ov[n])),
        ("S4b. + GenumCapsK19Deep (Wave 12 k=19 carryover)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=k19_cone_ov[n])),
        ("S5. + GenumCapsW14Deep (Wave 14)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w14_full_ov[n])),
        ("S6. + GenumCapsW15R6 (THIS WORK: W15-R6)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w15_full_ov[n])),
        ("S6b. + RelationCapsSpecConeV2 (Full Wave 15 Combined)",
         lambda n: pl.eval_config(n, m_cube, "vor2d", m_grid=2048, shift_den=1024, fine_step=80, h_grid_pts=None, fix_k_eq_n=True, w_coupled_pdd=True, cap_overrides=w15_plus_v2_ov[n])),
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

    print("\n=== Post-Wave-15 Stacked Top-10 Binding Cells (CubeSharpCore + SpecCone + GenumCapsW15R6) ===")
    top_tables: Dict[str, List[Dict[str, object]]] = {}
    for k in (18, 19, 20, 21):
        n = k - 1
        caps_src = ac.load_caps_with_sources(n, extra_overrides=w15_full_ov[n])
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
    ap = argparse.ArgumentParser(description="Campaign A Wave 15 (W15-R6) accelerated r=6 lr-genum driver & Lean emitter")
    ap.add_argument("--run-genum", action="store_true", help="Reproduce all verified Wave 15 lr-genum runs")
    ap.add_argument("--emit-lean", action="store_true", help="Emit LonelyRunner/Sieve/GenumCapsW15R6.lean")
    ap.add_argument("--audit", action="store_true", help="Run exact stacked Track G audit across k = 18..21")
    ap.add_argument("--threads", type=int, default=6, help="Thread cap for lr-genum (default: 6)")
    ap.add_argument("--genum-out-dir", type=Path, default=Path("/tmp/w15_r6_genum_repro"))
    ap.add_argument("--caps-lean", type=Path, default=DEFAULT_CAPS_LEAN)
    args = ap.parse_args()

    if args.run_genum:
        run_genum_repro(args.genum_out_dir, args.threads)
    if args.emit_lean:
        emit_genum_caps_w15_r6_lean(args.caps_lean)
    if args.audit:
        run_stacked_audit()


if __name__ == "__main__":
    main()
