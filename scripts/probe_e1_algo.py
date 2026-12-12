#!/usr/bin/env python3
"""Campaign E Wave E1 Algorithmic Tree-Pruning & Hybrid Prefix Probe Harness.

Reproduces the Wave E1 algorithmic research track (`ideas/RESEARCH_e1_algo_20pct.md`)
strictly out-of-tree in `/tmp/lr_e1_algo` (zero edits to tracked `tools/solver/**`
files, zero SSH to remote fleet hosts, strictly `--threads 6` local cap):

  1. Out-of-tree Rust/Metal prototype builder (`--mode build-lab`):
     - Applies the 2-line multiset fix to `handle_rem2_small` (`FAST_REM2`).
     - Adds runtime `LR_METAL_SRC` shader override in `src/metal_gpu.rs`.
     - Adds CPU-prefix branching & candidate-ordering levers (`LR_E1_PBR`,
       `LR_E1_PBR_HI`, `LR_E1_PBR_CAND`):
         * `P18`: Pre-filtered exact 2-step `O3+O4` lookahead weighted by
           remaining super-coverer excess-`cvu` hardness (`rem >= gpu_rem + 2`).
         * `P19`: `O(K)`-scatter Excess-`cvu` Super-Coverer Amputation (`rem == gpu_rem + 1`).
         * `CAND8`: Hybrid candidate ordering (`cvu + 2*lowDeg` DESC at
           `rem >= gpu_rem + 2`, `cvu` DESC at `rem == gpu_rem + 1`).
     - Adds CPU->GPU parent-deduplicated `u8` dual warm-start (`LR_E1_CPU_WARM_W=1`,
       Metal `[[buffer(23)]]`, batch-local `u16` id packed in `items[i]._pad`) and
       `LR_E1_PRE_STEP7=1` (`MW-S5A` step schedule on CPU prefix).
  2. Out-of-tree Metal shader generator (`--mode gen-shaders`):
     - Emits `e1_rprop1.metal` (1-register damp-only Rprop `eff_sh = sh + flip`),
       `e1_rprop1_cw6.metal` (`Rprop + CPU_WARM_W sp0=6`),
       `e1_u8_base.metal` (exact `ded5d4b` CUDA `FastLogWReg8` `u8` simulation), and
       `e1_u8_rprop1_cw6.metal` (`CUDA_U8 + Rprop + CPU_WARM_W sp0=6`).
  3. Full `8/8` bit-exact 128-bit `l1_hash` parity suite (`--mode parity`):
     - Verifies `FAST_REM2=1` (GPU+CPU & pure CPU), `E1_FULL` Metal `u16`
       (`LR_GPU_CPU_STEAL=0` and `1`), and `E1_FULL` `CUDA_U8` simulation.
  4. Warm-cache, direction-reversed, strictly interleaved 8-prime Track `G` A/B
     runners (`--mode ab-gpu`, `--mode ab-prod`, `--mode all`).

Python 3.9+ stdlib only.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
from scripts.bench_solver_1_5x import BENCH_SUITE, PARITY_SUITE, PROD_SOLVER_ENV  # noqa: E402

EXPECTED_PARITY_8: Dict[str, Tuple[str, str, str]] = {
    "par_k12_p67": ("38134", "56a4b80cf2739445ccfbac02baed4baf", "EMPTY"),
    "par_k13_p179": ("108906", "160857f301083cafe9ce3a4a696282b7", "SURVIVOR"),
    "par_k14_p167": ("305971", "8cb8eb612d43fe9bde96df4d15cd896a", "EMPTY"),
    "par_k15_p59": ("19188", "fb35b57f92024ce8929571e8c8eeac12", "SURVIVOR"),
    "par_k18_p647": ("0", "00000000000000000000000000000000", "EMPTY"),
    "par_k19_p683": ("0", "00000000000000000000000000000000", "EMPTY"),
    "par_k20_p797": ("0", "00000000000000000000000000000000", "EMPTY"),
    "par_k21_p941": ("0", "00000000000000000000000000000000", "EMPTY"),
}

PBR_CHAMP_ENV: Dict[str, str] = {
    "LR_E1_PBR_HI": "18",
    "LR_E1_PBR_PAD_HI": "5",
    "LR_E1_PBR_TCAP": "48",
    "LR_E1_PBR_ALPHA": "20",
    "LR_E1_PBR": "19",
    "LR_E1_PBR_PAD": "3",
    "LR_E1_PBR_ALPHA_LO": "35",
    "LR_E1_PBR_K": "32",
    "LR_E1_PBR_CAND": "8",
}

WARM_SHARDS: List[Tuple[int, int, str, Dict[str, str]]] = [
    (17, 701, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "1:10"}),
    (19, 797, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "1:10"}),
    (20, 941, "2,2", {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "1:11"}),
]

RE_SOL = re.compile(r"time=([0-9.]+)ms\s+cover_nodes=(\d+)")
RE_GPU_MS = re.compile(r"GPUTOTAL\s+gpu_ms=([0-9.]+)")
RE_GPU_ITEMS = re.compile(r"GPUSTATS.*?items=(\d+)")
RE_GPU_NODES = re.compile(r"GPUSTATS.*?nodes=(\d+)")
RE_L1 = re.compile(r"l1_covers=(\d+)\s+l1_hash=([0-9a-f]+)")
RE_VERDICT = re.compile(r"^(EMPTY|SURVIVOR|TIMEOUT)\b", re.MULTILINE)
RE_VERDICT_ANY = re.compile(r"\b(EMPTY|SURVIVOR|TIMEOUT)\b")


def rep1(src: str, old: str, new: str) -> str:
    cnt = src.count(old)
    if cnt != 1:
        raise ValueError(f"Expected exactly 1 occurrence of {old[:80]!r}, found {cnt}")
    return src.replace(old, new, 1)


def generate_metal_shader(
    base_src: str,
    out_path: Path,
    rprop: bool = False,
    cpu_warm: bool = False,
    sp0_cap: int = 6,
    u8_sim: bool = False,
) -> Path:
    """Emit an out-of-tree Wave E1 Metal shader from `tools/solver/metal/cover_dfs.metal`."""
    anchor = (
        "template<uint32_t NW, uint32_t MAX_H, uint32_t SGS_PER_TG, bool LOGC>\n"
        "inline void cover_dfs_fast_impl("
    )
    idx = base_src.index(anchor)
    head = base_src[:idx]
    body = base_src[idx:]

    w_pack_init = "(96u << 16) | 96u" if u8_sim else "(512u << 16) | 512u"
    w_max = "255u" if u8_sim else "16383u"

    if u8_sim:
        body = rep1(
            body,
            "for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = (512u << 16) | 512u;",
            f"for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = {w_pack_init};",
        )
        body = rep1(body, "const uint32_t w0_val = 512u;", "const uint32_t w0_val = 96u;")
        body = rep1(body, "(int32_t)(cnt * 512u)", "(int32_t)(cnt * 96u)")
        body = rep1(
            body,
            "(((uint32_t)F.rem <= 6u || use_s6_algo) ? min(max_wr, 12u) : max_wr))))",
            "(((uint32_t)F.rem <= 6u || use_s6_algo) ? min(max_wr, 10u) : max_wr))))",
        )
        body = rep1(
            body,
            "uint32_t sh = min(base_sh + ((best_gap < 64u) ? 1u : 0u) + ((best_gap < 20u) ? 1u : 0u), 6u);",
            "uint32_t sh = min(base_sh + ((best_gap < 64u) ? 1u : 0u) + ((best_gap < 20u) ? 1u : 0u), 5u);",
        )
        body = rep1(
            body,
            "new_wt = min(old_wt + max(1u, old_wt >> sh), 16383u);",
            "new_wt = min(old_wt + max(1u, old_wt >> sh), 255u);",
        )
        body = rep1(
            body,
            "uint32_t d1 = old_wt >> (sh + 1u);",
            "uint32_t d1 = (old_wt + (1u << sh)) >> (sh + 1u);",
        )
        body = rep1(body, "if (g_mw > 12288u) {", "if (g_mw > 240u) {")
        head = rep1(head, "uint32_t tie = min(255u, wk >> 5);", "uint32_t tie = min(255u, wk);")

    if cpu_warm:
        body = rep1(
            body,
            "    device const uint16_t *lc_o3,\n    threadgroup FastSgScratch<NW, MAX_H> &sg,",
            "    device const uint16_t *lc_o3,\n    device const uint8_t *warm_w_buf,\n    threadgroup FastSgScratch<NW, MAX_H> &sg,",
        )
        wv_expr = "max(1u, (uint32_t)wp[raw_t])" if u8_sim else "max(1u, (uint32_t)wp[raw_t]) << 2"
        wv_def = "96u" if u8_sim else "512u"
        body = rep1(
            body,
            f"""        bool w_warm = false;
        uint32_t w_pack[(NW + 1u) >> 1];
        #pragma unroll
        for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = {w_pack_init};""",
            f"""        uint32_t wwid = (uint32_t)items[item_idx]._pad;
        bool w_warm = (LOGC && wwid < 0xFFFEu);
        uint32_t w_pack[(NW + 1u) >> 1];
        if (w_warm) {{
            device const uint8_t *wp = warm_w_buf + (wwid << 9);
            #pragma unroll
            for (uint32_t k = 0u; k < NW; k++) {{
                uint32_t j = (k << 5) + lane;
                uint32_t wv = {wv_def};
                if (j < half_p) {{
                    uint32_t raw_t = (uint32_t)lc_exp[j] - 1u;
                    wv = {wv_expr};
                }}
                w_pack_set(w_pack, k, wv);
            }}
        }} else {{
            #pragma unroll
            for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = {w_pack_init};
        }}""",
        )
        body = rep1(
            body,
            """        masks, coverers_soa, coverers_soa, coverers_soa, coverers_soa, \\
        tg_mem[sg_id], tg_idx, lane, sg_id);""",
            """        masks, coverers_soa, coverers_soa, coverers_soa, coverers_soa, (device const uint8_t *)masks, \\
        tg_mem[sg_id], tg_idx, lane, sg_id);""",
        )
        body = rep1(
            body,
            """    device const uint16_t *lc_L [[buffer(21)]], \\
    device const uint16_t *lc_o3 [[buffer(22)]], \\
    uint tg_idx [[threadgroup_position_in_grid]], \\""",
            """    device const uint16_t *lc_L [[buffer(21)]], \\
    device const uint16_t *lc_o3 [[buffer(22)]], \\
    device const uint8_t *warm_w_buf [[buffer(23)]], \\
    uint tg_idx [[threadgroup_position_in_grid]], \\""",
        )
        body = rep1(
            body,
            """        lc_ld, lc_exp, lc_log, lc_L, lc_o3, \\
        tg_mem[sg_id], tg_idx, lane, sg_id);""",
            """        lc_ld, lc_exp, lc_log, lc_L, lc_o3, warm_w_buf, \\
        tg_mem[sg_id], tg_idx, lane, sg_id);""",
        )

    if sp0_cap != 6:
        body = rep1(
            body,
            "                            ? ((use_s6_algo && sp == 0)\n                                ? min(max_wr, 6u)",
            f"                            ? ((use_s6_algo && sp == 0)\n                                ? min(max_wr, {sp0_cap}u)",
        )

    if rprop:
        body = rep1(
            body,
            "                        uint32_t start_wr = 0u;\n",
            "                        uint32_t start_wr = 0u;\n                        uint32_t prev_dir_lane = 0u;\n",
        )
        old_d1 = (
            "uint32_t d1 = (old_wt + (1u << sh)) >> (sh + 1u);"
            if u8_sim
            else "uint32_t d1 = old_wt >> (sh + 1u);"
        )
        new_d1 = (
            "uint32_t d1 = (old_wt + (1u << eff_sh)) >> (eff_sh + 1u);"
            if u8_sim
            else "uint32_t d1 = old_wt >> (eff_sh + 1u);"
        )
        eff_sh_expr = "min(sh + flip, 6u)" if u8_sim else "sh + flip"
        old_up = f"""                                        if (((zw >> lane) & 1u) != 0u) {{
                                            new_wt = min(old_wt + max(1u, old_wt >> sh), {w_max});
                                        }} else {{
                                            {old_d1}
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }}"""
        new_up = f"""                                        bool is_up = (((zw >> lane) & 1u) != 0u);
                                        uint32_t flip = (tw < 16u) ? (((is_up ? (prev_dir_lane >> 16) : prev_dir_lane) >> tw) & 1u) : 0u;
                                        uint32_t eff_sh = {eff_sh_expr};
                                        if (tw < 16u) {{
                                            uint32_t b_up = 1u << tw;
                                            uint32_t b_dn = 1u << (tw + 16u);
                                            prev_dir_lane = is_up ? ((prev_dir_lane | b_up) & ~b_dn) : ((prev_dir_lane | b_dn) & ~b_up);
                                        }}
                                        if (is_up) {{
                                            new_wt = min(old_wt + max(1u, old_wt >> eff_sh), {w_max});
                                        }} else {{
                                            {new_d1}
                                            uint32_t dec = d1 + ((((g3 >> lane) & 1u) != 0u) ? d1 : 0u);
                                            new_wt = (old_wt > dec + 1u) ? (old_wt - dec) : 1u;
                                        }}"""
        body = rep1(body, old_up, new_up)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(head + body)
    return out_path


def generate_all_shaders(out_dir: Path) -> Dict[str, Path]:
    base_src = (REPO_ROOT / "tools/solver/metal/cover_dfs.metal").read_text()
    return {
        "rprop1": generate_metal_shader(base_src, out_dir / "e1_rprop1.metal", rprop=True),
        "rprop1_cw6": generate_metal_shader(
            base_src, out_dir / "e1_rprop1_cw6.metal", rprop=True, cpu_warm=True, sp0_cap=6
        ),
        "u8_base": generate_metal_shader(base_src, out_dir / "e1_u8_base.metal", u8_sim=True),
        "u8_rprop1_cw6": generate_metal_shader(
            base_src,
            out_dir / "e1_u8_rprop1_cw6.metal",
            rprop=True,
            cpu_warm=True,
            sp0_cap=6,
            u8_sim=True,
        ),
    }


def apply_fast_rem2_fix(solver_rs: Path) -> None:
    """Fix the 2-line multiset bug in `handle_rem2_small` (copy `cand2 = cur_avail` BEFORE clearing `u`)."""
    src = solver_rs.read_text()
    src = rep1(
        src,
        """                let u = (wi << 6) + b;
                cur_avail.w[wi] &= !(1u64 << b);
                acc[depth] = u as u32;
                let mut cand2 = cur_avail;""",
        """                let u = (wi << 6) + b;
                let mut cand2 = cur_avail;
                cur_avail.w[wi] &= !(1u64 << b);
                acc[depth] = u as u32;""",
    )
    src = rep1(
        src,
        """            let u = (wi << 6) + b;
            cur_avail.w[wi] &= !(1u64 << b);
            let rem_u = uncov.and_not_bitset(&ct.masks[u]);
            let mut cand2 = cur_avail;""",
        """            let u = (wi << 6) + b;
            let rem_u = uncov.and_not_bitset(&ct.masks[u]);
            let mut cand2 = cur_avail;
            cur_avail.w[wi] &= !(1u64 << b);""",
    )
    solver_rs.write_text(src)


def run_solver(
    bin_path: str,
    case: Dict[str, Any],
    extra_env: Dict[str, str],
    threads: int,
    shader: Optional[Path] = None,
) -> Dict[str, Any]:
    env = os.environ.copy()
    env.update(PROD_SOLVER_ENV)
    env.update(case["env"])
    env.update(extra_env)
    if shader is not None:
        env["LR_METAL_SRC"] = str(shader)
    cmd = [
        bin_path,
        "solve",
        str(case["n"]),
        str(case["p"]),
        str(case["steps"]),
        "--threads",
        str(threads),
        "--gpu-pct",
        "95",
        "--max-survivors",
        str(case["max_survivors"]),
    ]
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    out = r.stdout + "\n" + r.stderr
    if r.returncode != 0:
        raise RuntimeError(f"Solver failed on {case['id']} (rc={r.returncode}): {r.stderr[-300:]}")
    m_sol = RE_SOL.search(out)
    m_gt = RE_GPU_MS.search(out)
    m_gi = RE_GPU_ITEMS.search(out)
    m_gn = RE_GPU_NODES.search(out)
    m_l1 = RE_L1.search(out)
    m_v = RE_VERDICT.search(out) or RE_VERDICT_ANY.search(out)
    return {
        "sol_ms": float(m_sol.group(1)) if m_sol else 0.0,
        "cpu_nodes": int(m_sol.group(2)) if m_sol else 0,
        "gpu_ms": float(m_gt.group(1)) if m_gt else 0.0,
        "items": int(m_gi.group(1)) if m_gi else 0,
        "gpu_nodes": int(m_gn.group(1)) if m_gn else 0,
        "l1_covers": m_l1.group(1) if m_l1 else "",
        "l1_hash": m_l1.group(2) if m_l1 else "",
        "verdict": m_v.group(1) if m_v else "",
    }


def warm_shader(bin_path: str, shader: Path, threads: int) -> None:
    for n, p, steps, ex in WARM_SHARDS:
        env = os.environ.copy()
        env.update(PROD_SOLVER_ENV)
        env.update(ex)
        env["LR_METAL_SRC"] = str(shader)
        subprocess.run(
            [bin_path, "solve", str(n), str(p), steps, "--threads", str(threads), "--gpu-pct", "95", "--max-survivors", "1000"],
            env=env,
            capture_output=True,
        )


def run_parity_suite(lab_bin: str, shaders: Dict[str, Path], threads: int) -> Dict[str, Any]:
    cfgs = [
        ("FAST_REM2_gpu", {"LR_FAST_REM2": "1", "LR_GPU_CPU_STEAL": "1"}, None),
        ("FAST_REM2_cpu", {"LR_FAST_REM2": "1", "LR_GPU": "0"}, None),
        (
            "E1_FULL_u16_steal0",
            dict(PBR_CHAMP_ENV, LR_E1_CPU_WARM_W="1", LR_E1_PRE_STEP7="1", LR_FAST_REM2="1", LR_GPU_CPU_STEAL="0"),
            shaders["rprop1_cw6"],
        ),
        (
            "E1_FULL_u16_steal1",
            dict(PBR_CHAMP_ENV, LR_E1_CPU_WARM_W="1", LR_E1_PRE_STEP7="1", LR_FAST_REM2="1", LR_GPU_CPU_STEAL="1"),
            shaders["rprop1_cw6"],
        ),
        (
            "E1_FULL_CUDA_U8",
            dict(PBR_CHAMP_ENV, LR_E1_CPU_WARM_W="1", LR_E1_PRE_STEP7="1", LR_FAST_REM2="1", LR_GPU_CPU_STEAL="0"),
            shaders["u8_rprop1_cw6"],
        ),
    ]
    results: Dict[str, Any] = {}
    for name, ex, sh in cfgs:
        if sh is not None:
            warm_shader(lab_bin, sh, threads)
        passed = 0
        cases_out: Dict[str, Any] = {}
        for c in PARITY_SUITE:
            res = run_solver(lab_bin, c, ex, threads, sh)
            got = (res["l1_covers"], res["l1_hash"], res["verdict"])
            exp = EXPECTED_PARITY_8[c["id"]]
            ok = got == exp
            if ok:
                passed += 1
            else:
                print(f"  [PARITY FAIL] {name} {c['id']}: got={got} exp={exp}", flush=True)
            cases_out[c["id"]] = {"got": got, "expected": exp, "ok": ok}
        print(f"  {name:20s}: {passed}/8 PASS", flush=True)
        results[name] = {"passed": passed, "total": len(PARITY_SUITE), "cases": cases_out}
        if passed != len(PARITY_SUITE):
            raise SystemExit(1)
    return results


def run_interleaved_ab(
    title: str,
    cfgs: List[Tuple[str, str, Dict[str, str], Optional[Path]]],
    threads: int,
    reps: int,
) -> Dict[str, Any]:
    print(f"\n=== {title} (interleaved {reps}-rep) ===", flush=True)
    for _, bpath, _, sh in cfgs:
        if sh is not None:
            warm_shader(bpath, sh, threads)
    data: Dict[str, Dict[str, Any]] = {name: {} for name, _, _, _ in cfgs}
    for c in BENCH_SUITE:
        per_rep: Dict[str, List[Dict[str, Any]]] = {name: [] for name, _, _, _ in cfgs}
        for rep_idx in range(reps):
            order = list(range(len(cfgs))) if (rep_idx % 2 == 0) else list(reversed(range(len(cfgs))))
            for idx in order:
                name, bpath, ex, sh = cfgs[idx]
                per_rep[name].append(run_solver(bpath, c, ex, threads, sh))
        for name, _, _, _ in cfgs:
            rs = per_rep[name]
            n_r = float(len(rs))
            data[name][c["id"]] = {
                "sol_ms": sum(x["sol_ms"] for x in rs) / n_r,
                "gpu_ms": sum(x["gpu_ms"] for x in rs) / n_r,
                "items": int(round(sum(x["items"] for x in rs) / n_r)),
                "gpu_nodes": int(round(sum(x["gpu_nodes"] for x in rs) / n_r)),
                "cpu_nodes": int(round(sum(x["cpu_nodes"] for x in rs) / n_r)),
            }
        b = data[cfgs[0][0]][c["id"]]
        parts = [f"{c['id']:9s} BASE {b['gpu_nodes']/1e6:6.2f}M ({b['sol_ms']/1000:5.2f}s / gpu {b['gpu_ms']/1000:5.2f}s)"]
        for name, _, _, _ in cfgs[1:]:
            d = data[name][c["id"]]
            nd_pct = 100.0 * (d["gpu_nodes"] - b["gpu_nodes"]) / max(1, b["gpu_nodes"])
            sp_sol = b["sol_ms"] / max(1e-6, d["sol_ms"])
            sp_gpu = b["gpu_ms"] / max(1e-6, d["gpu_ms"])
            parts.append(f"{name}: nd{nd_pct:+5.1f}% sol{sp_sol:.3f}x gpu{sp_gpu:.3f}x")
        print("  " + " | ".join(parts), flush=True)

    bname = cfgs[0][0]
    b_sol = sum(data[bname][c["id"]]["sol_ms"] for c in BENCH_SUITE)
    b_gpu = sum(data[bname][c["id"]]["gpu_ms"] for c in BENCH_SUITE)
    b_nd = sum(data[bname][c["id"]]["gpu_nodes"] for c in BENCH_SUITE)
    b_it = sum(data[bname][c["id"]]["items"] for c in BENCH_SUITE)
    for name, _, _, _ in cfgs:
        t_sol = sum(data[name][c["id"]]["sol_ms"] for c in BENCH_SUITE)
        t_gpu = sum(data[name][c["id"]]["gpu_ms"] for c in BENCH_SUITE)
        t_nd = sum(data[name][c["id"]]["gpu_nodes"] for c in BENCH_SUITE)
        t_it = sum(data[name][c["id"]]["items"] for c in BENCH_SUITE)
        gm_sol = math.exp(sum(math.log(data[bname][c["id"]]["sol_ms"] / data[name][c["id"]]["sol_ms"]) for c in BENCH_SUITE) / len(BENCH_SUITE))
        gm_gpu = math.exp(sum(math.log(data[bname][c["id"]]["gpu_ms"] / data[name][c["id"]]["gpu_ms"]) for c in BENCH_SUITE) / len(BENCH_SUITE))
        gm_nd = math.exp(sum(math.log(data[name][c["id"]]["gpu_nodes"] / data[bname][c["id"]]["gpu_nodes"]) for c in BENCH_SUITE) / len(BENCH_SUITE))
        print(
            f"  SUMMARY {name:12s}: sol={t_sol/1000:6.3f}s ({b_sol/t_sol:.3f}x, gm {gm_sol:.3f}x) | "
            f"gpu={t_gpu/1000:6.3f}s ({b_gpu/t_gpu:.3f}x, gm {gm_gpu:.3f}x) | "
            f"items={t_it:10,d} ({100*(t_it-b_it)/max(1,b_it):+5.2f}%) | "
            f"nodes={t_nd:11,d} ({100*(t_nd-b_nd)/max(1,b_nd):+6.2f}%, gm {100*(gm_nd-1):+6.2f}%)",
            flush=True,
        )
    return data


def main() -> None:
    ap = argparse.ArgumentParser(description="Campaign E Wave E1 algorithmic tree-pruning probe harness.")
    ap.add_argument(
        "--mode",
        choices=["gen-shaders", "parity", "ab-gpu", "ab-prod", "all"],
        default="all",
    )
    ap.add_argument("--lab-dir", default="/tmp/lr_e1_algo", help="Out-of-tree workspace directory")
    ap.add_argument("--base-bin", default="", help="Path to unmodified ded5d4b lr-solver binary")
    ap.add_argument("--lab-bin", default="", help="Path to patched Wave E1 lab lr-solver binary")
    ap.add_argument("--threads", type=int, default=6, help="CPU thread cap (default: 6)")
    ap.add_argument("--reps", type=int, default=2, help="Direction-reversed interleaved reps (default: 2)")
    ap.add_argument("--out", default="", help="Optional JSON output path")
    args = ap.parse_args()

    lab_dir = Path(args.lab_dir)
    shaders = generate_all_shaders(lab_dir / "shaders")
    print(f"Generated {len(shaders)} Wave E1 Metal shaders in {lab_dir / 'shaders'}", flush=True)
    if args.mode == "gen-shaders":
        return

    base_bin = args.base_bin or str(lab_dir / "base_lr_solver")
    if not Path(base_bin).exists():
        default_bin = REPO_ROOT / "tools/solver/target/release/lr-solver"
        if default_bin.exists():
            base_bin = str(default_bin)
    lab_bin = args.lab_bin or str(lab_dir / "solver/target/release/lr-solver")
    if not Path(lab_bin).exists():
        raise SystemExit(f"Lab binary not found at {lab_bin}; build out-of-tree lab first.")

    report: Dict[str, Any] = {"threads": args.threads, "reps": args.reps}
    if args.mode in ("parity", "all"):
        print("\n=== FULL 8/8 BIT-EXACT PARITY SUITE ===", flush=True)
        report["parity"] = run_parity_suite(lab_bin, shaders, args.threads)

    if args.mode in ("ab-gpu", "all"):
        gpu_cfgs = [
            ("BASE", lab_bin, {"LR_GPU_CPU_STEAL": "0", "LR_E1_MAX_FRONTIER": "8000000", "LR_GPU_DEBUG": "1"}, None),
            ("E1_PREFIX", lab_bin, dict(PBR_CHAMP_ENV, LR_GPU_CPU_STEAL="0", LR_E1_MAX_FRONTIER="8000000", LR_GPU_DEBUG="1"), None),
            ("E1_PR_RP1", lab_bin, dict(PBR_CHAMP_ENV, LR_GPU_CPU_STEAL="0", LR_E1_MAX_FRONTIER="8000000", LR_GPU_DEBUG="1"), shaders["rprop1"]),
            (
                "E1_FULL",
                lab_bin,
                dict(PBR_CHAMP_ENV, LR_E1_CPU_WARM_W="1", LR_E1_PRE_STEP7="1", LR_FAST_REM2="1", LR_GPU_CPU_STEAL="0", LR_E1_MAX_FRONTIER="8000000", LR_GPU_DEBUG="1"),
                shaders["rprop1_cw6"],
            ),
        ]
        report["ab_gpu"] = run_interleaved_ab("8-Prime Track G (--gpu-only, MAX_FRONTIER=8M)", gpu_cfgs, args.threads, args.reps)
        u8_cfgs = [
            ("U8_BASE", lab_bin, {"LR_GPU_CPU_STEAL": "0", "LR_E1_MAX_FRONTIER": "8000000", "LR_GPU_DEBUG": "1"}, shaders["u8_base"]),
            (
                "U8_FULL",
                lab_bin,
                dict(PBR_CHAMP_ENV, LR_E1_CPU_WARM_W="1", LR_E1_PRE_STEP7="1", LR_FAST_REM2="1", LR_GPU_CPU_STEAL="0", LR_E1_MAX_FRONTIER="8000000", LR_GPU_DEBUG="1"),
                shaders["u8_rprop1_cw6"],
            ),
        ]
        report["ab_cuda_u8"] = run_interleaved_ab("8-Prime Track G CUDA_U8 Sim (--gpu-only)", u8_cfgs, args.threads, 1)

    if args.mode in ("ab-prod", "all"):
        prod_cfgs = [
            ("PROD_BASE", base_bin, {"LR_GPU_DEBUG": "1"}, None),
            ("PROD_FREM2", lab_bin, {"LR_FAST_REM2": "1", "LR_GPU_DEBUG": "1"}, None),
            ("PROD_PREFIX", lab_bin, dict(PBR_CHAMP_ENV, LR_FAST_REM2="1", LR_GPU_DEBUG="1"), None),
            (
                "PROD_FULL",
                lab_bin,
                dict(PBR_CHAMP_ENV, LR_E1_CPU_WARM_W="1", LR_E1_PRE_STEP7="1", LR_FAST_REM2="1", LR_GPU_DEBUG="1"),
                shaders["rprop1_cw6"],
            ),
        ]
        report["ab_prod"] = run_interleaved_ab("8-Prime Track G Production 6T (LR_GPU_CPU_STEAL=1)", prod_cfgs, args.threads, args.reps)

    if args.out:
        Path(args.out).write_text(json.dumps(report, indent=2))
        print(f"\nWrote report JSON to {args.out}", flush=True)


if __name__ == "__main__":
    main()
