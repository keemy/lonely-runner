#!/usr/bin/env python3
"""Wave S5 steady-state anatomy profiler for the LogCDFS `fastlog` GPU kernel (Track G, k = 18..21).

This drives an *instrumented probe build* of `lr-solver` (built OUT OF TREE in /tmp from a copy of
`tools/solver`, with `S5(...)` atomic counters patched into `metal/cover_dfs.metal` and a stats
buffer bound at Metal `[[buffer(23)]]`; see `ideas/RESEARCH_s5_steady_state_1_5x.md` §2 for the
exact patch). The probe dumps `S5STAT <idx> <u64>` lines to the file named by `LR_S5_OUT` at exit.
Optional prototype levers are selected at runtime via `LR_S5_CFG=c0,c1,...` (config words read by the
kernel from stats slots 0..15).

Usage examples:
  # per-rem anatomy for the 8 Track G primes (Metal, 6 CPU threads)
  python3 scripts/profile_steady_state_s5.py --bin /tmp/s5solver/target/release/lr-solver \
      --cases k18_p647,k19_p683,k20_p797,k21_p941 --out /tmp/s5_anatomy.json --markdown

  # A/B a prototype lever (node count + Metal wall time + l1_hash parity)
  python3 scripts/profile_steady_state_s5.py --bin /tmp/s5solver/target/release/lr-solver \
      --cases k18_p647 --cfg 0 --cfg 1 --reps 2

  # just summarize an existing S5STAT dump
  python3 scripts/profile_steady_state_s5.py --parse /tmp/s5_k18.txt

Python 3.9+ stdlib only.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

try:  # reuse the canonical Track G suite + production env from the Campaign B harness
    import bench_solver_1_5x as bench  # type: ignore

    BENCH_SUITE = bench.BENCH_SUITE
    PARITY_SUITE = bench.PARITY_SUITE
    PROD_SOLVER_ENV = bench.PROD_SOLVER_ENV
    parse_solver_output = bench.parse_solver_output
except Exception:  # pragma: no cover - fallback keeps the script self-contained
    BENCH_SUITE = []
    PARITY_SUITE = []
    PROD_SOLVER_ENV = {}
    parse_solver_output = None  # type: ignore

# Field ids patched into the Metal kernel: stat index = 16 + FIELD * 16 + min(rem, 15).
FIELDS: Dict[int, str] = {
    0: "nodes",
    1: "pre_inh_prune",
    2: "pre_inh_ok",
    3: "term_rem01",
    4: "md0_up",
    5: "rem2_solve",
    6: "forced_md1",
    7: "no_uncov",
    8: "wg_nodes",
    9: "wg_rounds",
    10: "wg_prune_sum",
    11: "wg_prune_alive",
    12: "md0_after_wg",
    13: "branched",
    14: "br_md1",
    15: "br_md2",
    16: "br_md3",
    17: "br_md4_5",
    18: "br_md6p",
    19: "sib_m_eff",
    20: "la_pruned",
    21: "la_out_m",
    22: "la_all_pruned",
    23: "uc_sum_wg",
    24: "cvu_sum",
    25: "ch_r0",
    26: "ch_mw",
    27: "ch_la",
    28: "uniform_recount",
    29: "unused29",
    30: "wg_prune_first_round",
    31: "children_pushed",
    32: "wg_del_rounds",
    33: "casc",
    34: "uc_sum_branch",
    35: "wg_prune_round_sum",
    36: "gap_sum_branch",
    37: "wg_rounds_survivors",
    38: "la_evals",
    39: "rem2_u_iters",
    40: "sib_m_raw",
    # histograms: slot = number of wgain rounds executed in the node (15 = 15+)
    41: "hist_prune_rounds_rem5",
    42: "hist_prune_rounds_rem6",
    43: "hist_prune_rounds_rem7",
    44: "hist_prune_rounds_rem8",
    45: "hist_prune_rounds_rem9",
    46: "hist_surv_rounds_rem5",
    47: "hist_surv_rounds_rem6",
    48: "hist_surv_rounds_rem7",
    49: "hist_surv_rounds_rem8",
    50: "hist_surv_rounds_rem9",
    51: "wg_prune_inh_node",
    52: "wg_rounds_inh_node",
}
NAME_TO_FIELD = {v: k for k, v in FIELDS.items()}


def parse_s5stat_text(txt: str) -> Dict[str, Dict[int, int]]:
    out: Dict[str, Dict[int, int]] = {}
    for line in txt.splitlines():
        m = re.match(r"^S5STAT\s+(\d+)\s+(\d+)", line.strip())
        if not m:
            continue
        idx = int(m.group(1))
        val = int(m.group(2))
        if idx < 16:
            continue
        fld = (idx - 16) // 16
        rem = (idx - 16) % 16
        name = FIELDS.get(fld, "f%d" % fld)
        out.setdefault(name, {})[rem] = out.setdefault(name, {}).get(rem, 0) + val
    return out


def g(st: Dict[str, Dict[int, int]], name: str, rem: int) -> int:
    return int(st.get(name, {}).get(rem, 0))


def tot(st: Dict[str, Dict[int, int]], name: str) -> int:
    return int(sum(st.get(name, {}).values()))


def anatomy_markdown(case_id: str, st: Dict[str, Dict[int, int]], max_cov_deg: Optional[int] = None) -> str:
    rems = sorted({r for d in st.values() for r in d.keys()}, reverse=True)
    n_all = max(1, tot(st, "nodes"))
    lines: List[str] = []
    lines.append("#### `%s` — GPU `fastlog` per-`rem` anatomy (`%d` GPU nodes)" % (case_id, n_all))
    lines.append("")
    lines.append(
        "| rem | nodes | % nodes | inh-pre prune | wg prune (sum / alive) | md0 | rem≤1 term | branched | "
        "min_deg 1/2/3/4-5/6+ at branch | avg rounds (pruned / surv) | avg |U| | m_raw → m_eff → LA-out | LA prune % | avg k=cvu |"
    )
    lines.append("|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---|---:|---:|")
    for r in rems:
        n = g(st, "nodes", r)
        if n == 0 and g(st, "forced_md1", r) == 0:
            continue
        pre = g(st, "pre_inh_prune", r)
        wgs = g(st, "wg_prune_sum", r)
        wga = g(st, "wg_prune_alive", r)
        md0 = g(st, "md0_up", r) + g(st, "md0_after_wg", r)
        term = g(st, "term_rem01", r)
        br = g(st, "branched", r)
        mdh = [g(st, k, r) for k in ("br_md1", "br_md2", "br_md3", "br_md4_5", "br_md6p")]
        mdh_s = "/".join("%.0f%%" % (100.0 * x / br) if br else "-" for x in mdh)
        wg_n = max(1, g(st, "wg_nodes", r))
        pr_rounds = g(st, "wg_prune_round_sum", r)
        n_pr = max(1, wgs)
        surv_rounds = g(st, "wg_rounds_survivors", r)
        n_surv = max(1, wg_n - wgs - wga)
        avg_u = g(st, "uc_sum_wg", r) / float(wg_n)
        m_raw = g(st, "sib_m_raw", r) / float(max(1, br))
        m_eff = g(st, "sib_m_eff", r) / float(max(1, br))
        la_out = g(st, "la_out_m", r) / float(max(1, br))
        la_ev = g(st, "la_evals", r)
        la_pr = g(st, "la_pruned", r)
        la_pct = (100.0 * la_pr / la_ev) if la_ev else 0.0
        cvu = g(st, "cvu_sum", r) / float(max(1, g(st, "sib_m_raw", r)))
        lines.append(
            "| %d | %s | %.2f%% | %s | %s / %s | %s | %s | %s | %s | %.2f / %.2f | %.1f | %.1f → %.1f → %.1f | %.1f%% | %.1f |"
            % (
                r, f"{n:,}", 100.0 * n / n_all, f"{pre:,}", f"{wgs:,}", f"{wga:,}", f"{md0:,}", f"{term:,}", f"{br:,}",
                mdh_s, pr_rounds / float(n_pr), surv_rounds / float(n_surv), avg_u, m_raw, m_eff, la_out, la_pct, cvu,
            )
        )
    lines.append("")
    # rounds histograms
    hist_rows: List[str] = []
    for r in range(9, 4, -1):
        hp = st.get("hist_prune_rounds_rem%d" % r, {})
        hs = st.get("hist_surv_rounds_rem%d" % r, {})
        if not hp and not hs:
            continue
        np_ = max(1, sum(hp.values()))
        ns_ = max(1, sum(hs.values()))
        cum = 0
        cells = []
        for b in range(1, 16):
            cum += hp.get(b, 0)
            cells.append("%.0f" % (100.0 * cum / np_))
        hist_rows.append(
            "| %d | pruned (`%s`) cumulative %% by round 1..15+ | %s |" % (r, f"{sum(hp.values()):,}", " / ".join(cells))
        )
        cells = ["%.0f" % (100.0 * hs.get(b, 0) / ns_) for b in range(1, 16)]
        hist_rows.append("| %d | survivors (`%s`) %% with exactly N rounds | %s |" % (r, f"{sum(hs.values()):,}", " / ".join(cells)))
    if hist_rows:
        lines.append("| rem | population | rounds 1 / 2 / ... / 15+ |")
        lines.append("|---:|---|---|")
        lines.extend(hist_rows)
        lines.append("")
    # cost model: SMEM atomic adds by phase (n_ch * max_cov_deg)
    ch_r0 = tot(st, "ch_r0")
    ch_mw = tot(st, "ch_mw")
    ch_la = tot(st, "ch_la")
    uni = tot(st, "uniform_recount")
    tot_ch = max(1, ch_r0 + ch_mw + ch_la)
    lines.append(
        "Sparse coverer-add work (`n_ch` items, each = `max_cov_deg` SMEM `ATOMS.ADD`): "
        "round-0 rebuild `%s` (%.1f%%), MW-delta rounds `%s` (%.1f%%), sibling lookahead `%s` (%.1f%%; CUDA re-adds ⇒ ×2), "
        "uniform popcount recounts `%s`."
        % (f"{ch_r0:,}", 100.0 * ch_r0 / tot_ch, f"{ch_mw:,}", 100.0 * ch_mw / tot_ch, f"{ch_la:,}", 100.0 * ch_la / tot_ch, f"{uni:,}")
    )
    if max_cov_deg:
        lines.append("Approx. SMEM atomics = `%s` (`max_cov_deg = %d`)." % (f"{tot_ch * max_cov_deg:,}", max_cov_deg))
    lines.append("")
    return "\n".join(lines)


def find_case(case_id: str) -> Dict[str, Any]:
    for c in list(BENCH_SUITE) + list(PARITY_SUITE):
        if c["id"] == case_id:
            return c
    raise SystemExit("unknown case id: %s" % case_id)


def run_case(
    bin_path: str,
    case: Dict[str, Any],
    threads: int,
    gpu_pct: int,
    extra_env: Dict[str, str],
    cfg: Optional[str],
    timeout_s: int,
) -> Dict[str, Any]:
    env = os.environ.copy()
    for k in list(env.keys()):
        if k.startswith("LR_"):
            del env[k]
    env.update(PROD_SOLVER_ENV)
    env.update(case.get("env", {}))
    env.update(extra_env)
    fd, stat_path = tempfile.mkstemp(prefix="s5stat_", suffix=".txt")
    os.close(fd)
    env["LR_S5_OUT"] = stat_path
    if cfg is not None:
        env["LR_S5_CFG"] = cfg
    cmd = [
        bin_path, "solve", str(case["n"]), str(case["p"]), case["steps"],
        "--threads", str(threads), "--max-survivors", str(case.get("max_survivors", 1000)),
        "--gpu-pct", str(gpu_pct),
    ]
    t0 = time.monotonic()
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=timeout_s)
    wall = time.monotonic() - t0
    res: Dict[str, Any] = {"id": case["id"], "cfg": cfg, "wall_s": wall, "rc": proc.returncode}
    if parse_solver_output is not None:
        res.update(parse_solver_output(proc.stdout, proc.stderr, wall))
    try:
        with open(stat_path) as f:
            res["s5"] = parse_s5stat_text(f.read())
    except OSError:
        res["s5"] = {}
    finally:
        try:
            os.unlink(stat_path)
        except OSError:
            pass
    return res


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--bin", default="/tmp/s5solver/target/release/lr-solver")
    ap.add_argument("--cases", default="k18_p647,k18_p701,k19_p683,k19_p701,k20_p797,k20_p859,k21_p881,k21_p941")
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--gpu-pct", type=int, default=95)
    ap.add_argument("--env", action="append", default=[], help="extra K=V solver env (repeatable)")
    ap.add_argument("--cfg", action="append", default=None, help="LR_S5_CFG prototype selector (repeatable => A/B)")
    ap.add_argument("--reps", type=int, default=1)
    ap.add_argument("--timeout", type=int, default=900)
    ap.add_argument("--out", default=None, help="write JSON results")
    ap.add_argument("--markdown", action="store_true", help="print per-rem anatomy tables")
    ap.add_argument("--parse", default=None, help="only parse an existing S5STAT dump file")
    ap.add_argument(
        "--gpu-only",
        action="store_true",
        help="deterministic GPU work set: LR_CPU_STEAL=0 LR_GPU_CPU_STEAL=0 LR_GPU_DEBUG=1 (report summed kernel ms)",
    )
    args = ap.parse_args()

    if args.parse:
        with open(args.parse) as f:
            st = parse_s5stat_text(f.read())
        print(anatomy_markdown(os.path.basename(args.parse), st))
        return 0

    extra_env: Dict[str, str] = {}
    if args.gpu_only:
        extra_env.update({"LR_CPU_STEAL": "0", "LR_GPU_CPU_STEAL": "0", "LR_GPU_DEBUG": "1"})
    for kv in args.env:
        k, _, v = kv.partition("=")
        extra_env[k] = v
    cfgs: List[Optional[str]] = list(args.cfg) if args.cfg else [None]
    results: List[Dict[str, Any]] = []
    for cid in [c for c in args.cases.split(",") if c]:
        case = find_case(cid)
        for rep in range(args.reps):
            for cfg in cfgs:  # interleaved A/B/A/B to cancel thermal / shared-host drift
                r = run_case(args.bin, case, args.threads, args.gpu_pct, extra_env, cfg, args.timeout)
                r["rep"] = rep
                results.append(r)
                print(
                    "%-10s cfg=%-14s rep=%d verdict=%-8s t=%.2fs gpu_ms=%s cpu_nodes=%s gpu_nodes=%s s5_nodes=%s l1=%s %s"
                    % (
                        cid, cfg, rep, r.get("verdict"), r.get("solver_time_s", r["wall_s"]),
                        ("%.0f" % r["gpu_total_ms"]) if r.get("gpu_total_ms") is not None else "-",
                        f"{r.get('cpu_nodes', 0):,}", f"{r.get('gpu_nodes', 0):,}", f"{tot(r['s5'], 'nodes'):,}",
                        r.get("l1_covers"), r.get("l1_hash"),
                    ),
                    flush=True,
                )
                if args.markdown and rep == 0:
                    print(anatomy_markdown("%s cfg=%s" % (cid, cfg), r["s5"]))
    # median summary per (case, cfg)
    summ: Dict[Tuple[str, str], List[Dict[str, Any]]] = {}
    for r in results:
        summ.setdefault((r["id"], str(r["cfg"])), []).append(r)
    if len(cfgs) > 1 or args.reps > 1:
        print("\n| case | cfg | reps | median wall s | median gpu_ms | median GPU nodes | verdict/l1_hash |")
        print("|---|---|---:|---:|---:|---:|---|")
        for (cid, cfg), rs in summ.items():
            def med(xs: List[float]) -> float:
                xs = sorted(xs)
                return xs[len(xs) // 2] if xs else float("nan")
            walls = [float(x.get("solver_time_s", x["wall_s"])) for x in rs]
            gms = [float(x["gpu_total_ms"]) for x in rs if x.get("gpu_total_ms") is not None]
            gns = [float(x.get("gpu_nodes", 0)) for x in rs]
            hashes = sorted({"%s/%s" % (x.get("verdict"), x.get("l1_hash")) for x in rs})
            print("| %s | %s | %d | %.3f | %s | %s | %s |" % (
                cid, cfg, len(rs), med(walls), ("%.0f" % med(gms)) if gms else "-", f"{int(med(gns)):,}", ",".join(hashes)))
    if args.out:
        with open(args.out, "w") as f:
            json.dump(results, f, indent=1, sort_keys=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
