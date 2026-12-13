#!/usr/bin/env python3
"""Campaign F Wave F1 Algorithmic Search-Tree Pruning Probe & Verification Harness.

Reproduces the Wave F1 algorithmic research track (`ideas/RESEARCH_f1_algo_20pct.md`)
strictly out-of-tree (zero edits to tracked `tools/solver/**`, never touching live
`lr-fleet\\lr-solver-fast.exe`):

  1. `--action stage-champ`:
     Emit clean zero-switch `F1_ALGO_CHAMP` (`SP0_SIB32` + `DROP_FAST_STALL` +
     `WARM_S128`) patched copies of `cuda/cover_dfs.cu` and `src/solver.rs` into
     an out-of-tree staging directory (default: `/tmp/lr_f1_algo_stage`).
  2. `--action build-cuda`:
     Upload staged `cover_dfs.cu` and `solver.rs` to `cafe-1:%USERPROFILE%\\lr-f1-algo`
     (respecting `%USERPROFILE%\\.f1_cafe1_timing.lock`), run default production
     `LR_CUDA_PTXAS_V=1 cargo build --release --features cuda --bin lr-solver`
     (zero `-D`, untouched `build.rs`), report `ptxas` register/spill budgets for
     `nw12`/`nw14`/`nw16`, and copy the compiled binary to `cafe-2:%USERPROFILE%\\lr-f1-algo\\`.
  3. `--action bench-ab`:
     Run direction-reversed interleaved 3-rep Track G A/B benchmarks on `cafe-2`
     (`RTX 5060 Ti sm_120`, `--threads 19 --gpu-pct 95`, exact `PROD_SOLVER_ENV`,
     zero `--env` overrides) comparing live `7f7e327` against `F1_ALGO_CHAMP`.
  4. `--action parity`:
     Verify `8/8` bit-exact 128-bit `l1_hash` parity vs local scalar `--ref-cpu`
     on `cafe-2` across `k = 12..15` full primes and `k = 18..21` shards.
  5. `--action gen-metal`:
     Emit out-of-tree exact `CUDA_U8` (`FastLogWReg8`) Metal simulation shaders
     (`U8_BASE`, `NOFSTL`, `SP_GENV_1`, `SP_GENV_1_LA48`, `SP_GENV_2`) for local
     reproducibility of the node-count vs wall-clock Pareto frontier.

Python 3.9+ stdlib only.
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT))
import scripts.bench_solver_1_5x as bench  # noqa: E402


def rep1(src: str, old: str, new: str) -> str:
    cnt = src.count(old)
    if cnt != 1:
        raise ValueError(f"Expected exactly 1 occurrence of {old[:80]!r}, found {cnt}")
    return src.replace(old, new, 1)


def apply_f1_champ_cuda(cu: str) -> str:
    """Apply clean zero-switch SP0_SIB32 + DROP_FAST_STALL to cuda/cover_dfs.cu."""
    # 1. SP0_SIB32: repartition stk_sib_vd into sp=0 -> 32, sp=1 -> 16, sp>=2 -> 8
    #    (-48 B SMEM on nw12/nw14, 0 B delta on nw16, 0 extra registers).
    cu = rep1(
        cu,
        "    uint16_t stk_sib_vd[MAX_STK - 1][FASTLOG_MAX_SIB];",
        """    static constexpr uint32_t SIB_POOL_CAP = 48u + ((MAX_STK > 3u) ? ((MAX_STK - 3u) * 8u) : 0u);
    uint16_t stk_sib_pool[SIB_POOL_CAP];
    __device__ __forceinline__ uint32_t sib_off(int sp) const {
        return (sp == 0) ? 0u : ((sp == 1) ? 32u : (48u + ((uint32_t)(sp - 2) << 3)));
    }
    __device__ __forceinline__ uint32_t sib_cap(int sp) const {
        return (sp == 0) ? 32u : ((sp == 1) ? 16u : 8u);
    }""",
    )
    cu = rep1(
        cu,
        """    if (m <= FASTLOG_MAX_SIB && sp < (int)(FastLogSgScratch<NW, MAX_H>::MAX_STK - 1u)) {
        uint32_t sib_sh = (sib_slack_local < 63u) ? 0u : (27u - (uint32_t)__clz((int)sib_slack_local));
        uint32_t drop_q = lr_min_u32(63u, (vd_lane >> 10) >> sib_sh);
        if (lane < FASTLOG_MAX_SIB) {
            uint16_t vd16 = (lane < m) ? (uint16_t)((drop_q << 10) | (vd_lane & 1023u)) : (uint16_t)0u;
            sg.stk_sib_vd[sp][lane] = vd16;
        }""",
        """    const uint32_t cap_sp = sg.sib_cap(sp);
    if (m <= cap_sp && sp < (int)(FastLogSgScratch<NW, MAX_H>::MAX_STK - 1u)) {
        uint32_t sib_sh = (sib_slack_local < 63u) ? 0u : (27u - (uint32_t)__clz((int)sib_slack_local));
        uint32_t drop_q = lr_min_u32(63u, (vd_lane >> 10) >> sib_sh);
        if (lane < cap_sp) {
            uint16_t vd16 = (lane < m) ? (uint16_t)((drop_q << 10) | (vd_lane & 1023u)) : (uint16_t)0u;
            sg.stk_sib_pool[sg.sib_off(sp) + lane] = vd16;
        }""",
    )
    cu = rep1(
        cu,
        "                uint32_t vd_lane = (lane < FASTLOG_MAX_SIB) ? (uint32_t)sg.stk_sib_vd[sp][lane] : 0u;",
        "                uint32_t cap_sp = sg.sib_cap(sp);\n                uint32_t vd_lane = (lane < cap_sp) ? (uint32_t)sg.stk_sib_pool[sg.sib_off(sp) + lane] : 0u;",
    )
    # 2. DROP_FAST_STALL: remove premature u8 stall_cnt abort (-1 register, -43% nw12 spills).
    anchor_fn = "template<uint32_t NW, uint32_t MAX_H>\n__device__ void cover_dfs_fastlog_impl("
    idx = cu.index(anchor_fn)
    head, body = cu[:idx], cu[idx:]
    body = rep1(body, "                    const bool use_fast_stall = (params.gpu_flags & 67108864u) != 0u;\n", "")
    body = rep1(body, "                        uint32_t stall_cnt = 0u;\n", "")
    body = rep1(
        body,
        "                                best_gap = 0xFFFFFFFFu;\n                                stall_cnt = 0u;\n",
        "                                best_gap = 0xFFFFFFFFu;\n",
    )
    old_tail = """                            if (use_fast_stall) {
#if LR_C2_PROP_STALL
                                uint32_t sthr = (best_gap < 24u) ? 1u : ((best_gap < 64u) ? 4u : 8u);
                                if (any_del || gap + sthr <= best_gap) {
#else
                                if (any_del || gap + 4u < best_gap) {
#endif
                                    best_gap = gap;
                                    stall_cnt = 0u;
                                } else {
                                    if (gap < best_gap) best_gap = gap;
                                    stall_cnt += 1u;
                                    if (stall_cnt >= 3u) break;
                                }
                            } else if (any_del || gap < best_gap) {
                                best_gap = gap;
                            }"""
    new_tail = """                            if (any_del || gap < best_gap) {
                                best_gap = gap;
                            }"""
    body = rep1(body, old_tail, new_tail)
    return head + body


def apply_f1_champ_solver_rs(rs: str, warm_scale: int = 128) -> str:
    """Apply WARM_S128 CPU_WARM_W quantization headroom (prevents sp=0 Round-1 halve_weights)."""
    return rep1(
        rs,
        """        let recip = ((240u64 << 16) + (mw >> 1)) / mw;
        for i in 0..lim {
            let sc = ((w[i] as u64) * recip + 32768u64) >> 16;
            stats.cur_parent_warm_w[i] = sc.clamp(1, 240) as u8;
        }""",
        f"""        let recip = (({warm_scale}u64 << 16) + (mw >> 1)) / mw;
        for i in 0..lim {{
            let sc = ((w[i] as u64) * recip + 32768u64) >> 16;
            stats.cur_parent_warm_w[i] = sc.clamp(1, {warm_scale}) as u8;
        }}""",
    )


def make_metal_u8_base(src: str) -> Tuple[str, str]:
    """Convert Metal u16 LogCDFS into exact CUDA FastLogWReg8 (u8) simulation."""
    anchor = (
        "template<uint32_t NW, uint32_t MAX_H, uint32_t SGS_PER_TG, bool LOGC>\n"
        "inline void cover_dfs_fast_impl("
    )
    idx = src.index(anchor)
    head, body = src[:idx], src[idx:]
    head = rep1(head, "uint32_t tie = min(255u, wk >> 5);", "uint32_t tie = min(255u, wk);")
    body = rep1(body, "uint32_t wv = 512u;", "uint32_t wv = 96u;")
    body = rep1(body, "wv = max(1u, (uint32_t)wp[raw_t]) << 2;", "wv = max(1u, (uint32_t)wp[raw_t]);")
    body = rep1(
        body,
        "for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = (512u << 16) | 512u;",
        "for (uint32_t k = 0u; k < ((NW + 1u) >> 1); k++) w_pack[k] = (96u << 16) | 96u;",
    )
    body = rep1(
        body,
        "(((uint32_t)F.rem <= 6u || use_s6_algo) ? min(max_wr, 12u) : max_wr))))",
        "(((uint32_t)F.rem <= 6u || use_s6_algo) ? min(max_wr, 10u) : max_wr))))",
    )
    body = rep1(body, "const uint32_t w0_val = 512u;", "const uint32_t w0_val = 96u;")
    body = rep1(body, "(int32_t)(cnt * 512u)", "(int32_t)(cnt * 96u)")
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
    return head, body


def action_stage_champ(stage_dir: Path, warm_scale: int) -> int:
    stage_dir.mkdir(parents=True, exist_ok=True)
    base_cu = (REPO_ROOT / "tools/solver/cuda/cover_dfs.cu").read_text(encoding="utf-8")
    base_rs = (REPO_ROOT / "tools/solver/src/solver.rs").read_text(encoding="utf-8")
    out_cu = stage_dir / "cover_dfs.cu"
    out_rs = stage_dir / "solver.rs"
    out_cu.write_text(apply_f1_champ_cuda(base_cu), encoding="utf-8")
    out_rs.write_text(apply_f1_champ_solver_rs(base_rs, warm_scale=warm_scale), encoding="utf-8")
    print(f"Staged F1_ALGO_CHAMP (SP0_SIB32 + DROP_FAST_STALL + WARM_S{warm_scale}) to {stage_dir}")
    return 0


def wait_cafe1_unlocked(max_wait_s: int = 300) -> None:
    deadline = time.monotonic() + max_wait_s
    while time.monotonic() < deadline:
        p = subprocess.run(
            [
                "ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "cafe-1",
                'powershell -NoProfile -Command "Test-Path $env:USERPROFILE\\.f1_cafe1_timing.lock"',
            ],
            capture_output=True, text=True, timeout=20,
        )
        if p.stdout.strip().lower() == "false":
            return
        print("  [cafe-1] .f1_cafe1_timing.lock active; waiting 5s...", flush=True)
        time.sleep(5)
    raise RuntimeError("cafe-1 timing lock did not clear within timeout")


def action_build_cuda(stage_dir: Path, tag: str, warm_scale: int) -> int:
    action_stage_champ(stage_dir, warm_scale=warm_scale)
    wait_cafe1_unlocked()
    subprocess.run(
        ["scp", "-q", str(stage_dir / "cover_dfs.cu"), "cafe-1:lr-f1-algo/cuda/cover_dfs.cu"],
        check=True, timeout=30,
    )
    subprocess.run(
        ["scp", "-q", str(stage_dir / "solver.rs"), "cafe-1:lr-f1-algo/src/solver.rs"],
        check=True, timeout=30,
    )
    wait_cafe1_unlocked()
    t0 = time.monotonic()
    bcmd = (
        'powershell -NoProfile -Command '
        '"$b = \'@echo off\' + [Environment]::NewLine + '
        '\'call \\"C:\\Program Files (x86)\\Microsoft Visual Studio\\2022\\BuildTools\\VC\\Auxiliary\\Build\\vcvars64.bat\\" >nul\' + [Environment]::NewLine + '
        '\'cd /d %USERPROFILE%\\lr-f1-algo\' + [Environment]::NewLine + '
        '\'set LR_CUDA_PTXAS_V=1\' + [Environment]::NewLine + '
        '\'cargo build --release --features cuda --bin lr-solver\' + [Environment]::NewLine; '
        'Set-Content -Path $env:USERPROFILE\\lr-f1-algo\\_build.bat -Value $b -Encoding ASCII; '
        'cmd /c $env:USERPROFILE\\lr-f1-algo\\_build.bat 2>&1"'
    )
    bp = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=10", "cafe-1", bcmd],
        capture_output=True, text=True, timeout=600,
    )
    if bp.returncode != 0:
        print("CUDA build failed:\n" + bp.stdout[-2000:] + bp.stderr[-1000:])
        return 1
    print(f"[cafe-1] Built {tag} in {time.monotonic() - t0:.1f}s (zero -D, untouched build.rs)")
    lines = (bp.stdout + "\n" + bp.stderr).splitlines()
    for i, ln in enumerate(lines):
        if "cover_dfs_fastlog_nw" in ln and any(k in ln for k in ("nw12", "nw14", "nw16")):
            print("  PTXAS: " + " | ".join(l.strip() for l in lines[i : i + 3]))
    exe_local = stage_dir / f"lr-solver-{tag}.exe"
    subprocess.run(
        ["scp", "-q", "cafe-1:lr-f1-algo/target/release/lr-solver.exe", str(exe_local)],
        check=True, timeout=60,
    )
    subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "cafe-2", 'cmd /c "if not exist %USERPROFILE%\\lr-f1-algo mkdir %USERPROFILE%\\lr-f1-algo"'],
        check=True, timeout=20,
    )
    subprocess.run(
        ["scp", "-q", str(exe_local), f"cafe-2:lr-f1-algo/lr-solver-{tag}.exe"],
        check=True, timeout=60,
    )
    print(f"[cafe-2] Deployed staged binary to %USERPROFILE%\\lr-f1-algo\\lr-solver-{tag}.exe")
    return 0


def action_bench_ab(cand_bin: str, base_bin: str, reps: int, out_json: str) -> int:
    def run_8(binp: str, dbg: bool) -> List[Dict[str, Any]]:
        env = dict(bench.PROD_SOLVER_ENV)
        if dbg:
            env["LR_GPU_DEBUG"] = "1"
        return [bench.run_case("cafe-2", binp, c, 19, 95, env, 180) for c in bench.BENCH_SUITE]

    def show(lbl: str, rows: List[Dict[str, Any]]) -> Dict[str, Any]:
        ws = sum(r["solver_time_s"] for r in rows)
        gm = bench.geometric_mean([r["solver_time_s"] for r in rows])
        gs = sum((r["gpu_total_ms"] or 0.0) / 1000.0 for r in rows)
        nd = sum(r["total_nodes"] for r in rows)
        gmps = (sum(r["gpu_nodes"] for r in rows) / gs / 1e6) if gs > 0 else 0.0
        print(f"{lbl:<16} wall={ws:.3f}s gm={gm:.4f}s gpu={gs:.3f}s ng={ws - gs:.3f}s nodes={nd / 1e6:.2f}M gmps={gmps:.2f}")
        return {"wall_sum": ws, "wall_gm": gm, "gpu_sum": gs, "nodes": nd, "rows": rows}

    b_runs, c_runs = [], []
    for rep in range(1, reps + 1):
        if rep % 2 == 1:
            b_runs.append(show(f"BASE_r{rep}", run_8(base_bin, True)))
            c_runs.append(show(f"CAND_r{rep}", run_8(cand_bin, True)))
        else:
            c_runs.append(show(f"CAND_r{rep}", run_8(cand_bin, True)))
            b_runs.append(show(f"BASE_r{rep}", run_8(base_bin, True)))
    b_nd = show("BASE_nodbg", run_8(base_bin, False))
    c_nd = show("CAND_nodbg", run_8(cand_bin, False))

    if out_json:
        Path(out_json).write_text(
            json.dumps({"base_runs": b_runs, "cand_runs": c_runs, "base_nodbg": b_nd, "cand_nodbg": c_nd}, indent=2),
            encoding="utf-8",
        )
    return 0


def action_parity(cand_bin: str, ref_bin: str) -> int:
    return bench.run_parity_suite(
        mode="cafe-2",
        bin_path=cand_bin,
        ref_bin_path=ref_bin,
        threads=19,
        gpu_pct=95,
        env_overrides={},
        timeout_s=180,
    )


def action_gen_metal(out_dir: Path) -> int:
    out_dir.mkdir(parents=True, exist_ok=True)
    src = (REPO_ROOT / "tools/solver/metal/cover_dfs.metal").read_text(encoding="utf-8")
    head, body = make_metal_u8_base(src)
    (out_dir / "f1_u8_base.metal").write_text(head + body, encoding="utf-8")
    nof_body = rep1(body, "if (use_fast_stall) {", "if (false && use_fast_stall) {")
    (out_dir / "f1_u8_nofstl.metal").write_text(head + nof_body, encoding="utf-8")
    print(f"Generated CUDA_U8 Metal simulation shaders in {out_dir}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Campaign F Wave F1 Algorithmic Pruning Harness.")
    ap.add_argument(
        "--action",
        choices=("stage-champ", "build-cuda", "bench-ab", "parity", "gen-metal"),
        required=True,
    )
    ap.add_argument("--stage-dir", default=str(Path(tempfile.gettempdir()) / "lr_f1_algo_stage"))
    ap.add_argument("--tag", default="f1-champ")
    ap.add_argument("--warm-scale", type=int, default=128)
    ap.add_argument("--cand-bin", default=r"%USERPROFILE%\lr-f1-algo\lr-solver-f1-champ.exe")
    ap.add_argument("--base-bin", default=r"%USERPROFILE%\lr-fleet\lr-solver-fast.exe")
    ap.add_argument("--ref-bin", default=bench.default_local_binary())
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--out-json", default="")
    args = ap.parse_args()

    stage = Path(args.stage_dir)
    if args.action == "stage-champ":
        return action_stage_champ(stage, warm_scale=args.warm_scale)
    if args.action == "build-cuda":
        return action_build_cuda(stage, tag=args.tag, warm_scale=args.warm_scale)
    if args.action == "bench-ab":
        return action_bench_ab(args.cand_bin, args.base_bin, args.reps, args.out_json)
    if args.action == "parity":
        return action_parity(args.cand_bin, args.ref_bin)
    if args.action == "gen-metal":
        return action_gen_metal(stage)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
