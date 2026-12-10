#!/usr/bin/env python3
"""Small-prime cherry-picking sweep across k = 13, 14, 15 (n = 12, 13, 14).

Uses Wave 10 Lean-verified Concrete-Q schedules (`ConcreteQCertsK17` for k=13,
`ConcreteQCertsK12_16` for k=14, 15) built into `lr_tree_pure` and `lr_hybrid`:
  1. Phase 1 (`lr_tree_pure`, 30s timeout, 8T): p in [17..71] for k=13, 14, 15.
  2. Phase 2 (`lr_hybrid --gpu`, 20s timeout): remaining primes up to current floor
     (k=13: <=149, k=14: <=127, k=15: <=181).
  3. Phase 3: bit-exact 128-bit `l1_hash` parity vs `--threads 1 --no-wgain`
     (`--no-gpu` for `lr_hybrid`) on fast confirmed closures.
  4. Phase 4: Track G budget impact via `lr-wbounds pick-primes`
     (`verify_log_bound_cert_sub: PASS`), both `baseLcm`-only and with Wave 11 PP suites.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import math
from pathlib import Path
import re
import subprocess
import time
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
SOLVER_DIR = REPO_ROOT / "tools" / "solver" / "target" / "release"
WBOUNDS_BIN = REPO_ROOT / "tools" / "wbounds" / "target" / "release" / "lr-wbounds"
OUT_JSON = REPO_ROOT / "ideas" / "lists" / "small_prime_cherries_k13_k15.json"

PRIMES_17_181 = [
    17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
    149, 151, 157, 163, 167, 173, 179, 181,
]

PHASE1_PRIMES = [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]
PHASE2_LIMITS = {13: 149, 14: 127, 15: 181}

# Track G bounds (k >= 13 Track G only)
TRACK_G_CFG = {
    13: {
        "n": 12,
        "base_lcm": 360360,
        "b_target": 216.5542,
        "floor_pmin": 157,
        "pp_suite": [169, 243, 512],
        "pp_mult": 13 * 27 * 64,  # 13^2/13=13, 3^5/3^2=27, 2^9/2^3=64
        "lean_mod": "StagedCellsWSqrt13 (Track G)",
    },
    14: {
        "n": 13,
        "base_lcm": 360360,
        "b_target": 263.9565,
        "floor_pmin": 131,
        "pp_suite": [169, 243, 512],
        "pp_mult": 13 * 27 * 64,
        "lean_mod": "StagedCellsWSqrt14 (Track G_deg2)",
    },
    15: {
        "n": 14,
        "base_lcm": 360360,
        "b_target": 312.8515,
        "floor_pmin": 191,
        "pp_suite": [243, 343, 512],
        "pp_mult": 27 * 49 * 64,  # 3^5/3^2=27, 7^3/7=49, 2^9/2^3=64
        "lean_mod": "StagedCellsWSqrt15 (Track G_deg2)",
    },
}


def parse_solver_output(stdout: str, stderr: str) -> Dict[str, Any]:
    for line in reversed(stdout.splitlines()):
        s = line.strip()
        if s.startswith("{") and s.endswith("}"):
            try:
                obj = json.loads(s)
                return {
                    "verdict": str(obj.get("verdict", "UNKNOWN")),
                    "q0": obj.get("q0"),
                    "l1_covers": obj.get("l1_covers"),
                    "nodes": obj.get("nodes", obj.get("cover_nodes")),
                    "survivors": obj.get("survivors"),
                    "l1_hash": obj.get("l1_hash"),
                    "wall_ms": obj.get("wall_ms"),
                    "gpu_ms": obj.get("gpu_ms"),
                    "tail": s,
                }
            except json.JSONDecodeError:
                pass
    text = (stdout + "\n" + stderr).strip()
    return {
        "verdict": "UNKNOWN",
        "q0": None,
        "l1_covers": None,
        "nodes": None,
        "survivors": None,
        "l1_hash": None,
        "wall_ms": None,
        "gpu_ms": None,
        "tail": "\n".join(text.splitlines()[-3:]),
    }


def run_tree_pure(n: int, p: int, timeout_s: int, threads: int = 8, no_wgain: bool = False) -> Dict[str, Any]:
    cmd = [
        str(SOLVER_DIR / "lr_tree_pure"),
        str(n),
        str(p),
        "--threads",
        str(threads),
        "--timeout-ms",
        str(timeout_s * 1000),
    ]
    if no_wgain:
        cmd.append("--no-wgain")
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s + 15)
        wall_s = time.perf_counter() - t0
        parsed = parse_solver_output(proc.stdout, proc.stderr)
        parsed["returncode"] = proc.returncode
    except subprocess.TimeoutExpired as exc:
        wall_s = time.perf_counter() - t0
        parsed = parse_solver_output(
            (exc.stdout or "") if isinstance(exc.stdout, str) else "",
            (exc.stderr or "") if isinstance(exc.stderr, str) else "",
        )
        parsed["verdict"] = "HARD_TIMEOUT"
        parsed["returncode"] = -1
    parsed.update({"engine": "lr_tree_pure", "n": n, "k": n + 1, "p": p, "wall_s": round(wall_s, 3)})
    return parsed


def run_hybrid(n: int, p: int, timeout_s: int, gpu: bool = True, threads: int = 8, no_wgain: bool = False) -> Dict[str, Any]:
    cmd = [
        str(SOLVER_DIR / "lr_hybrid"),
        str(n),
        str(p),
        "--threads",
        str(threads),
        "--timeout-ms",
        str(timeout_s * 1000),
    ]
    if gpu:
        cmd.append("--gpu")
    else:
        cmd.append("--no-gpu")
    if no_wgain:
        cmd.append("--no-wgain")
    t0 = time.perf_counter()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s + 15)
        wall_s = time.perf_counter() - t0
        parsed = parse_solver_output(proc.stdout, proc.stderr)
        parsed["returncode"] = proc.returncode
    except subprocess.TimeoutExpired as exc:
        wall_s = time.perf_counter() - t0
        parsed = parse_solver_output(
            (exc.stdout or "") if isinstance(exc.stdout, str) else "",
            (exc.stderr or "") if isinstance(exc.stderr, str) else "",
        )
        parsed["verdict"] = "HARD_TIMEOUT"
        parsed["returncode"] = -1
    parsed.update({"engine": "lr_hybrid_gpu" if gpu else "lr_hybrid_cpu", "n": n, "k": n + 1, "p": p, "wall_s": round(wall_s, 3)})
    return parsed


def run_pick_primes(k: int, b_target: float, d0: int, p_min: int, extra_primes: List[int], pp_mult: int = 1) -> Dict[str, Any]:
    cmd = [
        str(WBOUNDS_BIN),
        "pick-primes",
        "--k",
        str(k),
        "--bound",
        f"{b_target:.6f}",
        "--d",
        str(d0),
        "--p-min",
        str(p_min),
    ]
    if pp_mult > 1:
        cmd += ["--pp-mult", str(pp_mult)]
    if extra_primes:
        cmd += ["--extras", ",".join(str(p) for p in extra_primes)]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    out = proc.stdout
    cert_pass = "verify_log_bound_cert_sub: PASS" in out
    m_consec = re.search(
        r"Consecutive:\s*count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)\s+cost=([0-9.]+)",
        out,
    )
    m_dp = re.search(
        r"Knapsack DP:\s*count=(\d+)\s+p_max=(\d+)\s+log_n=([0-9.]+)\s+margin=([+-]?[0-9.]+)\s+cost=([0-9.]+)",
        out,
    )
    m_list = re.search(r"Primes:\s*\[([0-9,\s]+)\]", out)
    dp_primes = [int(x.strip()) for x in m_list.group(1).split(",") if x.strip()] if m_list else []
    return {
        "cert_pass": cert_pass,
        "consec": {
            "count": int(m_consec.group(1)),
            "p_max": int(m_consec.group(2)),
            "log_n": float(m_consec.group(3)),
            "margin": float(m_consec.group(4)),
            "cost": float(m_consec.group(5)),
        } if m_consec else None,
        "dp": {
            "count": int(m_dp.group(1)),
            "p_max": int(m_dp.group(2)),
            "log_n": float(m_dp.group(3)),
            "margin": float(m_dp.group(4)),
            "cost": float(m_dp.group(5)),
            "primes": dp_primes,
        } if m_dp else None,
        "raw": out.strip(),
    }


def load_phases_from_log(log_path: Path) -> Tuple[Dict[str, List[Dict[str, Any]]], Dict[str, List[Dict[str, Any]]], Dict[str, List[Dict[str, Any]]], List[Dict[str, Any]]]:
    p1: Dict[str, List[Dict[str, Any]]] = {"13": [], "14": [], "15": []}
    p2: Dict[str, List[Dict[str, Any]]] = {"13": [], "14": [], "15": []}
    closed_map: Dict[str, Dict[int, Dict[str, Any]]] = {"13": {}, "14": {}, "15": {}}
    parity: List[Dict[str, Any]] = []

    re_row = re.compile(
        r"k=(\d+)\s+p=\s*(\d+)\s+(tree_pure|hybrid_gpu)\s+->\s+(\S+)\s+([0-9.]+)s\s+q0=(\S+)\s+l1=(\S+)\s+surv=(\S+)\s+hash=(\S+)"
    )
    re_par = re.compile(
        r"PARITY\s+k=(\d+)\s+p=\s*(\d+)\s+\((\S+)\)\s+->\s+match=(True|False)\s+ref_wall=([0-9.]+)s\s+hash=(\S+)"
    )

    def opt_int(s: str) -> Optional[int]:
        return None if s == "None" else int(s)

    for line in log_path.read_text().splitlines():
        m = re_row.search(line)
        if m:
            k_str, p_s, eng_short, verdict, wall_s, q0_s, l1_s, surv_s, h_s = m.groups()
            k_val = int(k_str)
            p_val = int(p_s)
            eng = "lr_tree_pure" if eng_short == "tree_pure" else "lr_hybrid_gpu"
            rec = {
                "k": k_val,
                "n": k_val - 1,
                "p": p_val,
                "engine": eng,
                "verdict": verdict,
                "wall_s": float(wall_s),
                "q0": opt_int(q0_s),
                "l1_covers": opt_int(l1_s),
                "survivors": opt_int(surv_s),
                "l1_hash": None if h_s == "None" else h_s,
            }
            if eng_short == "tree_pure":
                p1[k_str].append(rec)
            else:
                p2[k_str].append(rec)
            if verdict in ("TIGHT", "EMPTY") and rec["survivors"] in (None, 0):
                closed_map[k_str][p_val] = rec
            continue
        mp = re_par.search(line)
        if mp:
            k_str, p_s, eng, match_s, ref_w, h_s = mp.groups()
            parity.append({
                "k": int(k_str),
                "p": int(p_s),
                "engine": eng,
                "parity_match": match_s == "True",
                "ref_wall_s": float(ref_w),
                "ref_hash": None if h_s == "None" else h_s,
            })

    closed = {k: [closed_map[k][p] for p in sorted(closed_map[k])] for k in ("13", "14", "15")}
    return p1, p2, closed, parity


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--from-log", type=Path, default=None, help="Parse Phases 1-3 from an existing log and run Phase 4 only")
    args = ap.parse_args()

    results: Dict[str, Any] = {
        "meta": {
            "timestamp_utc": datetime.now(timezone.utc).isoformat(),
            "dims": [13, 14, 15],
            "track": "G",
        },
        "phase1_tree_pure": {},
        "phase2_hybrid_gpu": {},
        "confirmed_closed": {},
        "parity_checks": [],
        "budget_impact_track_g": {},
    }

    if args.from_log is not None:
        p1, p2, closed, parity = load_phases_from_log(args.from_log)
        results["phase1_tree_pure"] = p1
        results["phase2_hybrid_gpu"] = p2
        results["confirmed_closed"] = closed
        results["parity_checks"] = parity
    else:
        for k in (13, 14, 15):
            n = k - 1
            print(f"\n================ k={k} (n={n}) Phase 1: lr_tree_pure (30s) ================", flush=True)
            p1_list = []
            closed_k: Dict[int, Dict[str, Any]] = {}
            for p in PHASE1_PRIMES:
                r = run_tree_pure(n, p, timeout_s=30, threads=8)
                p1_list.append(r)
                print(f"  k={k} p={p:3d} tree_pure -> {r['verdict']:8s} {r['wall_s']:6.2f}s q0={r['q0']} l1={r['l1_covers']} surv={r['survivors']} hash={r['l1_hash']}", flush=True)
                if r["verdict"] in ("TIGHT", "EMPTY") and (r["survivors"] in (None, 0)):
                    closed_k[p] = r
            results["phase1_tree_pure"][str(k)] = p1_list

            print(f"\n================ k={k} (n={n}) Phase 2: lr_hybrid --gpu (20s) ================", flush=True)
            p2_list = []
            p_lim = PHASE2_LIMITS[k]
            p2_cands = [p for p in PRIMES_17_181 if 47 <= p <= p_lim and p not in closed_k]
            for p in p2_cands:
                r = run_hybrid(n, p, timeout_s=20, gpu=True, threads=8)
                p2_list.append(r)
                print(f"  k={k} p={p:3d} hybrid_gpu -> {r['verdict']:8s} {r['wall_s']:6.2f}s q0={r['q0']} l1={r['l1_covers']} surv={r['survivors']} hash={r['l1_hash']}", flush=True)
                if r["verdict"] in ("TIGHT", "EMPTY") and (r["survivors"] in (None, 0)):
                    closed_k[p] = r
            results["phase2_hybrid_gpu"][str(k)] = p2_list
            results["confirmed_closed"][str(k)] = [closed_k[p] for p in sorted(closed_k)]

        print("\n================ Phase 3: Scalar 1T --no-wgain Parity Checks ================", flush=True)
        for k in (13, 14, 15):
            n = k - 1
            fast_tp = [r for r in results["confirmed_closed"][str(k)] if r["engine"] == "lr_tree_pure" and r["wall_s"] <= 10.0]
            fast_hy = [r for r in results["confirmed_closed"][str(k)] if r["engine"] == "lr_hybrid_gpu" and r["wall_s"] <= 10.0]
            to_check = fast_tp[:5] + fast_hy[:4]
            for r in to_check:
                p = r["p"]
                if r["engine"] == "lr_tree_pure":
                    ref = run_tree_pure(n, p, timeout_s=60, threads=1, no_wgain=True)
                else:
                    ref = run_hybrid(n, p, timeout_s=60, gpu=False, threads=1, no_wgain=True)
                match = (ref["verdict"] == r["verdict"]) and (ref["l1_hash"] == r["l1_hash"]) and (ref["l1_hash"] is not None)
                entry = {
                    "k": k, "p": p, "engine": r["engine"],
                    "fast_verdict": r["verdict"], "ref_verdict": ref["verdict"],
                    "fast_hash": r["l1_hash"], "ref_hash": ref["l1_hash"],
                    "ref_wall_s": ref["wall_s"], "parity_match": match,
                }
                results["parity_checks"].append(entry)
                print(f"  PARITY k={k} p={p:3d} ({r['engine']}) -> match={match} ref_wall={ref['wall_s']:.2f}s hash={ref['l1_hash']}", flush=True)

    print("\n================ Phase 4: Track G Budget Impact (lr-wbounds) ================", flush=True)
    for k in (13, 14, 15):
        cfg = TRACK_G_CFG[k]
        cherries = [r["p"] for r in results["confirmed_closed"][str(k)]]
        cherries = [p for p in cherries if math.gcd(p, cfg["base_lcm"]) == 1]
        nats_cherries = sum(math.log(p) for p in cherries)
        base_none = run_pick_primes(k, cfg["b_target"], cfg["base_lcm"], cfg["floor_pmin"], [], pp_mult=1)
        base_ch = run_pick_primes(k, cfg["b_target"], cfg["base_lcm"], cfg["floor_pmin"], cherries, pp_mult=1)
        pp_none = run_pick_primes(k, cfg["b_target"], cfg["base_lcm"], cfg["floor_pmin"], [], pp_mult=cfg["pp_mult"])
        pp_ch = run_pick_primes(k, cfg["b_target"], cfg["base_lcm"], cfg["floor_pmin"], cherries, pp_mult=cfg["pp_mult"])
        results["budget_impact_track_g"][str(k)] = {
            "b_target": cfg["b_target"],
            "lean_mod": cfg["lean_mod"],
            "floor_pmin": cfg["floor_pmin"],
            "cherries": cherries,
            "cherry_count": len(cherries),
            "cherry_nats": round(nats_cherries, 4),
            "pp_suite": cfg["pp_suite"],
            "base_only_no_cherries": base_none,
            "base_only_with_cherries": base_ch,
            "pp_no_cherries": pp_none,
            "pp_with_cherries": pp_ch,
        }
        c_base_0 = base_none["dp"]["cost"]
        c_base_1 = base_ch["dp"]["cost"]
        c_pp_0 = pp_none["dp"]["cost"]
        c_pp_1 = pp_ch["dp"]["cost"]
        print(
            f"  k={k} Track G ({cfg['b_target']}): {len(cherries)} cherries (+{nats_cherries:.2f} nats) | "
            f"base p_max {base_none['dp']['p_max']}->{base_ch['dp']['p_max']} ({c_base_0:.0f}->{c_base_1:.0f}, {c_base_0/max(c_base_1,1e-9):.2f}x) | "
            f"pp p_max {pp_none['dp']['p_max']}->{pp_ch['dp']['p_max']} ({c_pp_0:.0f}->{c_pp_1:.0f}, {c_pp_0/max(c_pp_1,1e-9):.2f}x) | "
            f"certs={base_none['cert_pass'] and base_ch['cert_pass'] and pp_none['cert_pass'] and pp_ch['cert_pass']}",
            flush=True,
        )

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(results, indent=2) + "\n")
    print(f"\nWrote {OUT_JSON} (parity={sum(1 for x in results['parity_checks'] if x['parity_match'])}/{len(results['parity_checks'])})", flush=True)


if __name__ == "__main__":
    main()
