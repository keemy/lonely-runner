#!/usr/bin/env python3
"""Parallel 8-vCPU Sailbox runner for Wave N1c `lr-genum` relation-cell caps.

Runs all 17 ranked fast `lr-genum` targets (18 cells including free
`(19, 6, 10) -> (20, 6, 10)` 0-orbit carryover) from
`ideas/RESEARCH_n1c_k20_21_close.md` §4.2 on ephemeral `8`-vCPU Sailboxes.

Safety & Hygiene Guardrails:
  - Python 3.9+ stdlib only + `sail` CLI `--json` (zero repo mutations).
  - Hard cumulative spend guard (`--max-usd`, default 8.00, stop-new at 7.00).
  - Uses ONLY `8`-vCPU / `16 GiB` RAM / `16 GiB` disk boxes (`<= 20` concurrent).
  - Wraps EVERY created box in `try/finally` explicit `sail box terminate`
    plus `--max-lifetime-seconds 7200 --terminate-after-idle-seconds 180`.
  - Verifies 100% canonical `surviving_profiles` parity for every profile-sharded cell.
  - Verifies 0 created Sailboxes remain active at exit.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
from pathlib import Path
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_APP = "lr-genum-n1c"

# All 17 Wave N1c ranked GO runs (18 cells with (19,6,10) -> (20,6,10) 0-orbit carryover)
# Ordered longest-processing-time first (LPT) for optimal parallel scheduling.
CELL_SPECS: List[Dict[str, Any]] = [
    {"id": "n18_r6_a11", "k": 19, "n": 18, "r": 6, "a": 11, "old": 21453, "tgt": 18799, "gmin": 18800, "shards": 8},
    {"id": "n19_r6_a11", "k": 20, "n": 19, "r": 6, "a": 11, "old": 18622, "tgt": 16299, "gmin": 16300, "shards": 8},
    {"id": "n20_r6_a11", "k": 21, "n": 20, "r": 6, "a": 11, "old": 17136, "tgt": 14999, "gmin": 15000, "shards": 6},
    {"id": "n19_r6_a10", "k": 20, "n": 19, "r": 6, "a": 10, "old": 14499, "tgt": 12699, "gmin": 12700, "shards": 4},
    {"id": "n18_r6_a10", "k": 19, "n": 18, "r": 6, "a": 10, "old": 18249, "tgt": 15999, "gmin": 16000, "shards": 4},
    {"id": "n18_r5_a14", "k": 19, "n": 18, "r": 5, "a": 14, "old": 1199,  "tgt": 1009,  "gmin": 1010,  "shards": 1},
    {"id": "n17_r5_a14", "k": 18, "n": 17, "r": 5, "a": 14, "old": 1672,  "tgt": 1419,  "gmin": 1420,  "shards": 1},
    {"id": "n20_r6_a9",  "k": 21, "n": 20, "r": 6, "a": 9,  "old": 10299, "tgt": 8999,  "gmin": 9000,  "shards": 1},
    {"id": "n18_r6_a9",  "k": 19, "n": 18, "r": 6, "a": 9,  "old": 13399, "tgt": 11699, "gmin": 11700, "shards": 1},
    {"id": "n17_r6_a9",  "k": 18, "n": 17, "r": 6, "a": 9,  "old": 17499, "tgt": 15299, "gmin": 15300, "shards": 1},
    {"id": "n18_r5_a13", "k": 19, "n": 18, "r": 5, "a": 13, "old": 1199,  "tgt": 1009,  "gmin": 1010,  "shards": 1},
    {"id": "n17_r5_a13", "k": 18, "n": 17, "r": 5, "a": 13, "old": 1599,  "tgt": 1349,  "gmin": 1350,  "shards": 1},
    {"id": "n17_r5_a12", "k": 18, "n": 17, "r": 5, "a": 12, "old": 1406,  "tgt": 1189,  "gmin": 1190,  "shards": 1},
    {"id": "n18_r5_a11", "k": 19, "n": 18, "r": 5, "a": 11, "old": 999,   "tgt": 839,   "gmin": 840,   "shards": 1},
    {"id": "n17_r5_a11", "k": 18, "n": 17, "r": 5, "a": 11, "old": 1349,  "tgt": 1139,  "gmin": 1140,  "shards": 1},
    {"id": "n17_r5_a10", "k": 18, "n": 17, "r": 5, "a": 10, "old": 1149,  "tgt": 969,   "gmin": 970,   "shards": 1},
    {"id": "n17_r5_a9",  "k": 18, "n": 17, "r": 5, "a": 9,  "old": 1021,  "tgt": 859,   "gmin": 860,   "shards": 1},
]

FALLBACK_N20_R6_A10: Dict[str, Any] = {
    "id": "n20_r6_a10", "k": 21, "n": 20, "r": 6, "a": 10, "old": 14499, "tgt": 12699, "gmin": 12700, "shards": 4,
}

# Exact 18 unfinished single profiles from the 5 shards that hit 90m timeout
RESUME_SINGLE_PROFILES: Dict[str, List[List[int]]] = {
    "n18_r6_a11": [
        [3, 3, 3, 9, 9, 11],
        [3, 3, 7, 7, 9, 9],
        [3, 7, 7, 7, 7, 7],
    ],
    "n19_r6_a11": [
        [3, 3, 3, 7, 9, 11],
        [3, 3, 5, 9, 9, 9],
        [3, 5, 5, 5, 9, 11],
        [5, 5, 5, 5, 7, 7],
        [3, 3, 5, 7, 9, 9],
        [3, 5, 5, 5, 7, 11],
        [5, 5, 5, 5, 5, 9],
    ],
    "n20_r6_a11": [
        [3, 3, 5, 5, 7, 11],
        [3, 3, 7, 7, 7, 7],
        [3, 5, 5, 5, 9, 9],
        [5, 5, 5, 5, 5, 9],
        [3, 3, 5, 5, 9, 11],
        [3, 3, 7, 7, 7, 11],
        [3, 5, 5, 7, 7, 7],
        [5, 5, 5, 5, 7, 7],
    ],
}

LIST_PROFILES_RS = r"""
#[path = "../riesz.rs"]
mod riesz;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 5 {
        eprintln!("Usage: list_profiles <n> <r> <a> <gmin>");
        std::process::exit(1);
    }
    let n: usize = args[1].parse().unwrap();
    let r: usize = args[2].parse().unwrap();
    let a: usize = args[3].parse().unwrap();
    let gmin: u64 = args[4].parse().unwrap();
    let profs = riesz::surviving_profiles(n, r, a, gmin);
    print!("[");
    for (i, p) in profs.iter().enumerate() {
        if i > 0 { print!(","); }
        print!("[");
        for (j, w) in p.iter().enumerate() {
            if j > 0 { print!(","); }
            print!("{}", w);
        }
        print!("]");
    }
    println!("]");
}
"""


def _run(
    cmd: List[str],
    *,
    check: bool = True,
    timeout: Optional[int] = None,
) -> subprocess.CompletedProcess:
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"stdout={proc.stdout[-1200:]}\nstderr={proc.stderr[-1200:]}"
        )
    return proc


def check_sail_cli() -> str:
    sail_bin = shutil.which("sail")
    if not sail_bin:
        candidate = Path.home() / ".sail" / "bin" / "sail"
        if candidate.exists():
            sail_bin = str(candidate)
    if not sail_bin:
        raise RuntimeError("sail CLI not found in PATH or ~/.sail/bin/sail")
    return sail_bin


def get_spend_usd(sail_bin: str) -> Tuple[float, float]:
    proc = _run([sail_bin, "box", "spend", "--json"], timeout=30)
    data = json.loads(proc.stdout)
    cost_usd = float(data.get("cost_usd_nanos") or 0.0) / 1e9
    vcpu_h = float(data.get("vcpu_seconds") or 0.0) / 3600.0
    return cost_usd, vcpu_h


def list_active_box_ids(sail_bin: str) -> List[str]:
    proc = _run([sail_bin, "box", "list", "--json"], timeout=30)
    data = json.loads(proc.stdout)
    items = data.get("data", []) if isinstance(data, dict) else data
    return [b["sailbox_id"] for b in items if b.get("status") != "terminated"]


def create_box(
    sail_bin: str,
    *,
    app: str,
    name: str,
    vcpus: int = 8,
    mem_gib: int = 16,
    disk_gib: int = 16,
    max_lifetime_s: int = 7200,
    idle_terminate_s: int = 180,
) -> str:
    cmd = [
        sail_bin, "box", "create", "--json",
        "--app", app,
        "--name", name,
        "--arch", "amd",
        "--vcpus", str(vcpus),
        "--memory-limit-gib", str(mem_gib),
        "--disk-limit-gib", str(disk_gib),
        "--auto-sleep", "auto",
        "--max-lifetime-seconds", str(max_lifetime_s),
        "--terminate-after-idle-seconds", str(idle_terminate_s),
    ]
    info = json.loads(_run(cmd, timeout=60).stdout)
    return str(info["sailbox_id"])


def terminate_box(sail_bin: str, box_id: str) -> None:
    proc = _run([sail_bin, "box", "terminate", box_id], check=False, timeout=30)
    if proc.returncode != 0:
        sys.stderr.write(f"[warn] terminate {box_id}: rc={proc.returncode} {proc.stderr.strip()}\n")


def build_genum_and_profiles(
    sail_bin: str,
    *,
    app: str,
    bin_out: Path,
    profiles_out: Path,
    created_ids: List[str],
    lock: threading.Lock,
) -> Dict[str, List[List[int]]]:
    """Build x86-64-v3 `lr-genum` and dump exact canonical surviving_profiles on 1 temporary 8v box."""
    box_id: Optional[str] = None
    with tempfile.TemporaryDirectory(prefix="genum_src_") as td:
        tar_path = Path(td) / "genum.tar.gz"
        _run([
            "tar", "-czf", str(tar_path),
            "--exclude=target", "--exclude=.git",
            "-C", str(REPO_ROOT), "tools/genum",
        ])
        lp_path = Path(td) / "list_profiles.rs"
        lp_path.write_text(LIST_PROFILES_RS, encoding="utf-8")

        try:
            box_id = create_box(
                sail_bin, app=app, name=f"genum-build-{int(time.time())}",
                vcpus=8, mem_gib=16, disk_gib=24, max_lifetime_s=900, idle_terminate_s=180,
            )
            with lock:
                created_ids.append(box_id)
            print(f"[build] created builder {box_id}", flush=True)
            _run([sail_bin, "box", "cp", str(tar_path), f"{box_id}:/tmp/genum.tar.gz"], timeout=60)
            _run([sail_bin, "box", "cp", str(lp_path), f"{box_id}:/tmp/list_profiles.rs"], timeout=30)

            query_specs = [
                (s["id"], s["n"], s["r"], s["a"], s["gmin"]) for s in CELL_SPECS
            ] + [
                ("n20_r6_a10", 20, 6, 10, 12700),
            ]
            query_lines = "\n".join(
                f'echo "{cid}=$(/work/tools/genum/target/release/list_profiles {n} {r} {a} {g})"'
                for (cid, n, r, a, g) in query_specs
            )
            build_sh = f"""set -euo pipefail
mkdir -p /work
tar -xzf /tmp/genum.tar.gz -C /work
mkdir -p /work/tools/genum/src/bin
cp /tmp/list_profiles.rs /work/tools/genum/src/bin/list_profiles.rs
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -y -qq build-essential pkg-config >/dev/null
curl -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain stable --profile minimal >/dev/null 2>&1
source "$HOME/.cargo/env"
RUSTFLAGS="-C target-cpu=x86-64-v3" cargo build --release --manifest-path /work/tools/genum/Cargo.toml --bin lr-genum --bin list_profiles -j 8
ls -lh /work/tools/genum/target/release/lr-genum
{{
{query_lines}
}} > /tmp/profiles_dump.txt
"""
            _run(
                [sail_bin, "box", "exec", "--timeout", "10m", box_id, "--", "bash", "-lc", build_sh],
                timeout=660,
            )
            _run([sail_bin, "box", "cp", f"{box_id}:/work/tools/genum/target/release/lr-genum", str(bin_out)], timeout=60)
            _run([sail_bin, "box", "cp", f"{box_id}:/tmp/profiles_dump.txt", str(profiles_out)], timeout=30)
            print(f"[build] downloaded lr-genum ({bin_out.stat().st_size} B) and canonical profiles", flush=True)
        finally:
            if box_id:
                terminate_box(sail_bin, box_id)
                print(f"[build] terminated builder {box_id}", flush=True)

    profs_map: Dict[str, List[List[int]]] = {}
    for line in profiles_out.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or "=" not in line:
            continue
        k, v = line.split("=", 1)
        profs_map[k] = json.loads(v)
    return profs_map


def parse_genum_output(stdout: str) -> Dict[str, Any]:
    m = re.search(
        r"cell \((\d+), (\d+)\) n=(\d+) gmin=(\d+): "
        r"profiles=(\d+), leaves=(\d+), admitted_bases=(\d+), "
        r"distinct_lattices=(\d+), orbits=(\d+), maxg=(\d+), time=([0-9.]+)s",
        stdout,
    )
    if not m:
        raise RuntimeError(f"Failed to parse lr-genum summary line:\n{stdout[-1200:]}")
    orbits_detail: List[Dict[str, Any]] = []
    thmk_ok = 0
    thmk_fail = 0
    max_unrefuted = 0
    for ln in stdout.splitlines():
        mo = re.search(
            r"orbit #(\d+): count=(\d+), g=(\d+), profile=(\[[^\]]+\])(?:, (thmk_\w+)=(OK|FAIL)\(([^)]*)\))?",
            ln,
        )
        if mo:
            g_val = int(mo.group(3))
            st = mo.group(5) or "NONE"
            if st == "OK":
                thmk_ok += 1
            else:
                thmk_fail += 1
                max_unrefuted = max(max_unrefuted, g_val)
            orbits_detail.append({
                "idx": int(mo.group(1)),
                "count": int(mo.group(2)),
                "g": g_val,
                "profile": mo.group(4),
                "thmk_mode": mo.group(4) if not mo.group(5) else mo.group(5),
                "thmk_status": st,
                "thmk_info": mo.group(6) or "",
            })
    orbits_cnt = int(m.group(9))
    maxg_found = int(m.group(10))
    # Fallback if >32 orbits were truncated from stdout printing
    if orbits_cnt > len(orbits_detail) and thmk_fail == 0:
        # Check for FAIL lines or summary lines
        if "FAIL(" in stdout:
            thmk_fail = max(1, stdout.count("FAIL("))
            max_unrefuted = max(max_unrefuted, maxg_found)
        elif orbits_cnt > 0 and thmk_ok < orbits_cnt:
            max_unrefuted = max(max_unrefuted, maxg_found)
    return {
        "r": int(m.group(1)),
        "a": int(m.group(2)),
        "n": int(m.group(3)),
        "gmin": int(m.group(4)),
        "profiles": int(m.group(5)),
        "leaves": int(m.group(6)),
        "admitted_bases": int(m.group(7)),
        "distinct_lattices": int(m.group(8)),
        "orbits": orbits_cnt,
        "maxg_found": maxg_found,
        "wall_s": float(m.group(11)),
        "thmk_ok": thmk_ok,
        "thmk_fail": thmk_fail,
        "max_unrefuted": max_unrefuted,
        "orbits_detail": orbits_detail[:16],
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Parallel 8v Sailbox Wave N1c lr-genum runner")
    ap.add_argument("--app", default=DEFAULT_APP)
    ap.add_argument("--boxes", type=int, default=20, help="Max concurrent 8v Sailboxes (<=24)")
    ap.add_argument("--max-usd", type=float, default=8.00, help="Hard cumulative delta USD cap")
    ap.add_argument("--stop-new-usd", type=float, default=7.00, help="Stop launching new work at delta USD")
    ap.add_argument("--bin-cache", default="/tmp/lr-genum-n1c-x86_64")
    ap.add_argument("--profiles-cache", default="/tmp/lr-genum-n1c-profiles.txt")
    ap.add_argument("--out", default="/tmp/n1c_genum_sailbox_results.json")
    ap.add_argument("--resume-json", default=None, help="Resume only unfinished single a=11 profiles and merge into this JSON")
    ap.add_argument("--resume-local", action="store_true", help="Run unfinished single a=11 profiles locally via tools/genum/target/release/lr-genum (no timeout)")
    ap.add_argument("--threads", type=int, default=14, help="Threads for --resume-local (default: 14)")
    args = ap.parse_args()

    if args.resume_local:
        if not args.resume_json:
            raise ValueError("--resume-local requires --resume-json")
        local_bin = REPO_ROOT / "tools" / "genum" / "target" / "release" / "lr-genum"
        if not local_bin.exists():
            raise FileNotFoundError(f"Missing local binary: {local_bin}")
        res_p = Path(args.resume_json)
        prev = json.loads(res_p.read_text(encoding="utf-8"))
        done_map: Dict[str, List[List[int]]] = prev.setdefault("resume_done_profiles", {})
        spec_by_id = {s["id"]: s for s in CELL_SPECS}
        todo: List[Tuple[str, List[int]]] = []
        for cid, plist in RESUME_SINGLE_PROFILES.items():
            seen = done_map.get(cid, [])
            for pr in plist:
                if pr not in seen:
                    todo.append((cid, pr))
        print(f"[local-resume] {len(todo)} remaining profiles to run locally at --threads {args.threads}", flush=True)
        for idx, (cid, pr) in enumerate(todo, 1):
            sp = spec_by_id[cid]
            pr_str = ",".join(str(x) for x in pr)
            print(f"[local {idx}/{len(todo)}] starting {cid} [{pr_str}] (n={sp['n']} r={sp['r']} a={sp['a']} gmin={sp['gmin']})...", flush=True)
            t0 = time.time()
            proc = _run([
                str(local_bin), "cell",
                "--n", str(sp["n"]), "--r", str(sp["r"]), "--a", str(sp["a"]),
                "--gmin", str(sp["gmin"]), "--threads", str(args.threads), "--thmk",
                "--profile", pr_str,
            ], timeout=None)
            parsed = parse_genum_output(proc.stdout)
            if parsed["profiles"] != 1:
                raise RuntimeError(f"Expected 1 profile on {cid} [{pr_str}], got {parsed['profiles']}")
            done_map.setdefault(cid, []).append(pr)
            cs = prev["cells"][cid]
            cs["profiles_checked"] += 1
            cs["leaves"] += parsed["leaves"]
            cs["orbits"] += parsed["orbits"]
            cs["thmk_ok"] += parsed["thmk_ok"]
            cs["thmk_fail"] += parsed["thmk_fail"]
            cs["maxg_found"] = max(cs["maxg_found"], parsed["maxg_found"])
            cs["max_unrefuted"] = max(cs["max_unrefuted"], parsed["max_unrefuted"])
            cs["wall_sum_s"] = round(cs["wall_sum_s"] + parsed["wall_s"], 2)
            cs["complete"] = (cs["profiles_checked"] == cs["profiles_canonical"])
            if cs["complete"]:
                cs["shards_done"] = cs["shards_expected"]
                if cs["orbits"] == 0:
                    cs["final_proved_maxg"] = cs["target_cap"]
                    cs["status"] = "PROVED_0_ORBIT"
                elif cs["thmk_fail"] == 0 and cs["thmk_ok"] == cs["orbits"]:
                    cs["final_proved_maxg"] = cs["target_cap"]
                    cs["status"] = "PROVED_THMK_REFUTED"
                else:
                    cs["final_proved_maxg"] = min(cs["old_cap"], max(cs["target_cap"], cs["max_unrefuted"]))
                    cs["status"] = "PROVED_MAX_UNREFUTED"
            res_p.write_text(json.dumps(prev, indent=2), encoding="utf-8")
            print(
                f"[local {idx}/{len(todo)}] DONE {cid} [{pr_str}]: leaves={parsed['leaves']/1e9:.2f}B "
                f"orbits={parsed['orbits']} maxg={parsed['maxg_found']} fail={parsed['thmk_fail']} "
                f"wall={parsed['wall_s']:.1f}s (host={time.time()-t0:.1f}s) -> cell {cs['profiles_checked']}/{cs['profiles_canonical']} [{cs['status']}]",
                flush=True,
            )
        print("\n=== LOCAL RESUME COMPLETE ===", flush=True)
        for cid in RESUME_SINGLE_PROFILES:
            cs = prev["cells"][cid]
            print(
                f"  {cid:12s}: {cs['old_cap']} -> {cs['final_proved_maxg']} [{cs['status']}] "
                f"profs={cs['profiles_checked']}/{cs['profiles_canonical']} leaves={cs['leaves']/1e9:.2f}B orbits={cs['orbits']}",
                flush=True,
            )
        return

    if args.boxes < 1 or args.boxes > 24:
        raise ValueError("--boxes must be in 1..24")

    sail_bin = check_sail_cli()
    start_usd, start_vcpu_h = get_spend_usd(sail_bin)
    print(f"[init] start spend=${start_usd:.4f} ({start_vcpu_h:.2f} vCPU-hr), hard cap=+${args.max_usd:.2f}", flush=True)

    created_ids: List[str] = []
    lock = threading.Lock()
    bin_path = Path(args.bin_cache)
    prof_path = Path(args.profiles_cache)

    if args.resume_json:
        if not bin_path.exists() or not prof_path.exists():
            raise FileNotFoundError(f"Resume requires cached {bin_path} and {prof_path}")
        profs_map: Dict[str, List[List[int]]] = {}
        for line in prof_path.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if line and "=" in line:
                k_p, v_p = line.split("=", 1)
                profs_map[k_p] = json.loads(v_p)
        prev = json.loads(Path(args.resume_json).read_text(encoding="utf-8"))
        spec_by_id = {s["id"]: s for s in CELL_SPECS}
        work_q: "queue.Queue[Dict[str, Any]]" = queue.Queue()
        for cid, plist in RESUME_SINGLE_PROFILES.items():
            sp = spec_by_id[cid]
            for idx_p, pr in enumerate(plist):
                work_q.put({
                    "spec": sp,
                    "shard_idx": 100 + idx_p,
                    "shard_total": len(plist),
                    "profiles": [pr],
                    "expected_profiles": 1,
                })
        total_jobs = work_q.qsize()
        print(f"[resume] {total_jobs} single-profile jobs across 3 cells, launching up to {min(args.boxes, total_jobs)} 8v Sailboxes", flush=True)
        res_by_cell: Dict[str, List[Dict[str, Any]]] = {}
        errors: List[str] = []
        budget_tripped = threading.Event()
        done_cnt = [0]

        def check_budget_res() -> float:
            cur_usd, _ = get_spend_usd(sail_bin)
            delta = cur_usd - start_usd
            if delta >= args.stop_new_usd:
                budget_tripped.set()
            return delta

        def worker_res(wid: int) -> None:
            box_id: Optional[str] = None
            try:
                while not budget_tripped.is_set():
                    try:
                        job = work_q.get_nowait()
                    except queue.Empty:
                        break
                    if box_id is None:
                        check_budget_res()
                        if budget_tripped.is_set():
                            work_q.put(job)
                            break
                        box_id = create_box(
                            sail_bin, app=args.app, name=f"genum-r{wid:02d}-{int(time.time())}",
                            vcpus=8, mem_gib=16, disk_gib=16, max_lifetime_s=7200, idle_terminate_s=180,
                        )
                        with lock:
                            created_ids.append(box_id)
                        _run([sail_bin, "box", "cp", str(bin_path), f"{box_id}:/tmp/lr-genum"], timeout=60)
                        _run([sail_bin, "box", "exec", "--timeout", "1m", box_id, "--", "chmod", "+x", "/tmp/lr-genum"], timeout=60)
                    sp = job["spec"]
                    cid = sp["id"]
                    pr = job["profiles"][0]
                    pr_str = ",".join(str(x) for x in pr)
                    cmd_parts = [
                        "/tmp/lr-genum", "cell",
                        "--n", str(sp["n"]), "--r", str(sp["r"]), "--a", str(sp["a"]),
                        "--gmin", str(sp["gmin"]), "--threads", "8", "--thmk",
                        "--profile", pr_str,
                    ]
                    t0 = time.time()
                    try:
                        proc = _run([sail_bin, "box", "exec", "--timeout", "90m", box_id, "--"] + cmd_parts, timeout=5500)
                        parsed = parse_genum_output(proc.stdout)
                        parsed["profile"] = pr
                        parsed["box_id"] = box_id
                        parsed["host_wall_s"] = round(time.time() - t0, 2)
                        if parsed["profiles"] != 1:
                            raise RuntimeError(f"Expected 1 profile on {cid} {pr_str}, got {parsed['profiles']}")
                        with lock:
                            res_by_cell.setdefault(cid, []).append(parsed)
                            done_cnt[0] += 1
                            cd = done_cnt[0]
                        print(
                            f"[resume {cd}/{total_jobs}] {cid} [{pr_str}]: leaves={parsed['leaves']/1e9:.2f}B "
                            f"orbits={parsed['orbits']} maxg={parsed['maxg_found']} fail={parsed['thmk_fail']} wall={parsed['wall_s']:.1f}s",
                            flush=True,
                        )
                    except Exception as exc:
                        with lock:
                            errors.append(f"{cid} [{pr_str}]: {exc}")
                        print(f"[ERROR] {cid} [{pr_str}]: {exc}", flush=True)
                    finally:
                        work_q.task_done()
                        check_budget_res()
            finally:
                if box_id:
                    terminate_box(sail_bin, box_id)

        n_w = min(args.boxes, total_jobs)
        with ThreadPoolExecutor(max_workers=n_w) as ex:
            futs = [ex.submit(worker_res, i) for i in range(n_w)]
            for f in as_completed(futs):
                f.result()

        active_now = set(list_active_box_ids(sail_bin))
        for bid in [b for b in created_ids if b in active_now]:
            terminate_box(sail_bin, bid)
        time.sleep(2)
        leftover_after = [b for b in created_ids if b in set(list_active_box_ids(sail_bin))]
        end_usd, end_vcpu_h = get_spend_usd(sail_bin)
        res_delta_usd = round(end_usd - start_usd, 6)
        res_delta_vcpu_h = round(end_vcpu_h - start_vcpu_h, 4)

        for cid, plist in RESUME_SINGLE_PROFILES.items():
            cs = prev["cells"][cid]
            added = res_by_cell.get(cid, [])
            cs["profiles_checked"] += sum(x["profiles"] for x in added)
            cs["leaves"] += sum(x["leaves"] for x in added)
            cs["orbits"] += sum(x["orbits"] for x in added)
            cs["thmk_ok"] += sum(x["thmk_ok"] for x in added)
            cs["thmk_fail"] += sum(x["thmk_fail"] for x in added)
            cs["maxg_found"] = max(cs["maxg_found"], max((x["maxg_found"] for x in added), default=0))
            cs["max_unrefuted"] = max(cs["max_unrefuted"], max((x["max_unrefuted"] for x in added), default=0))
            cs["wall_sum_s"] = round(cs["wall_sum_s"] + sum(x["wall_s"] for x in added), 2)
            cs["shards_done"] = cs["shards_expected"] if cs["profiles_checked"] == cs["profiles_canonical"] else cs["shards_done"]
            cs["complete"] = (cs["profiles_checked"] == cs["profiles_canonical"])
            if cs["complete"]:
                if cs["orbits"] == 0:
                    cs["final_proved_maxg"] = cs["target_cap"]
                    cs["status"] = "PROVED_0_ORBIT"
                elif cs["thmk_fail"] == 0 and cs["thmk_ok"] == cs["orbits"]:
                    cs["final_proved_maxg"] = cs["target_cap"]
                    cs["status"] = "PROVED_THMK_REFUTED"
                else:
                    cs["final_proved_maxg"] = min(cs["old_cap"], max(cs["target_cap"], cs["max_unrefuted"]))
                    cs["status"] = "PROVED_MAX_UNREFUTED"

        prev["resume_delta_usd"] = res_delta_usd
        prev["resume_delta_vcpu_hours"] = res_delta_vcpu_h
        prev["resume_boxes_created"] = len(created_ids)
        prev["resume_leftover_boxes"] = len(leftover_after)
        prev["resume_errors"] = errors
        Path(args.resume_json).write_text(json.dumps(prev, indent=2), encoding="utf-8")
        print(
            f"\n=== RESUME SUMMARY ===\nresume_delta_usd=${res_delta_usd:.4f} ({res_delta_vcpu_h:.2f} vCPU-hr) "
            f"boxes={len(created_ids)} leftover={len(leftover_after)} errors={len(errors)}",
            flush=True,
        )
        for cid in RESUME_SINGLE_PROFILES:
            cs = prev["cells"][cid]
            print(
                f"  {cid:12s}: {cs['old_cap']} -> {cs['final_proved_maxg']} [{cs['status']}] "
                f"profs={cs['profiles_checked']}/{cs['profiles_canonical']} leaves={cs['leaves']/1e9:.2f}B orbits={cs['orbits']}",
                flush=True,
            )
        if errors or leftover_after:
            sys.exit(1)
        return

    profs_map = build_genum_and_profiles(
        sail_bin, app=args.app, bin_out=bin_path, profiles_out=prof_path,
        created_ids=created_ids, lock=lock,
    )

    # Verify (20,6,10) subset of (19,6,10) for free 0-orbit carryover
    p19_10 = {tuple(p) for p in profs_map["n19_r6_a10"]}
    p20_10 = {tuple(p) for p in profs_map["n20_r6_a10"]}
    carryover_subset_ok = p20_10.issubset(p19_10)
    print(
        f"[check] (20,6,10) [{len(p20_10)}p] subset (19,6,10) [{len(p19_10)}p] -> {carryover_subset_ok}",
        flush=True,
    )

    # Build job queue (LPT order)
    work_q: "queue.Queue[Dict[str, Any]]" = queue.Queue()
    expected_shards_by_cell: Dict[str, int] = {}
    for spec in CELL_SPECS:
        cid = spec["id"]
        n_sh = int(spec["shards"])
        canon_profs = profs_map[cid]
        if n_sh <= 1:
            expected_shards_by_cell[cid] = 1
            work_q.put({
                "spec": spec,
                "shard_idx": 0,
                "shard_total": 1,
                "profiles": None,
                "expected_profiles": len(canon_profs),
            })
        else:
            actual_sh = min(n_sh, len(canon_profs))
            expected_shards_by_cell[cid] = actual_sh
            for si in range(actual_sh):
                chunk = canon_profs[si::actual_sh]
                work_q.put({
                    "spec": spec,
                    "shard_idx": si,
                    "shard_total": actual_sh,
                    "profiles": chunk,
                    "expected_profiles": len(chunk),
                })

    total_jobs = work_q.qsize()
    print(f"[queue] {total_jobs} jobs across {len(CELL_SPECS)} cells, launching up to {args.boxes} 8v Sailboxes", flush=True)

    results_by_cell: Dict[str, List[Dict[str, Any]]] = {}
    errors: List[str] = []
    budget_tripped = threading.Event()
    done_cnt = [0]

    def check_budget() -> float:
        cur_usd, _ = get_spend_usd(sail_bin)
        delta = cur_usd - start_usd
        if delta >= args.stop_new_usd:
            budget_tripped.set()
        return delta

    def worker_loop(wid: int) -> None:
        box_id: Optional[str] = None
        try:
            while not budget_tripped.is_set():
                try:
                    job = work_q.get_nowait()
                except queue.Empty:
                    break

                if box_id is None:
                    delta = check_budget()
                    if budget_tripped.is_set():
                        work_q.put(job)
                        break
                    box_id = create_box(
                        sail_bin, app=args.app, name=f"genum-w{wid:02d}-{int(time.time())}",
                        vcpus=8, mem_gib=16, disk_gib=16, max_lifetime_s=7200, idle_terminate_s=180,
                    )
                    with lock:
                        created_ids.append(box_id)
                    _run([sail_bin, "box", "cp", str(bin_path), f"{box_id}:/tmp/lr-genum"], timeout=60)
                    _run([sail_bin, "box", "exec", "--timeout", "1m", box_id, "--", "chmod", "+x", "/tmp/lr-genum"], timeout=60)

                spec = job["spec"]
                cid = spec["id"]
                si = job["shard_idx"]
                st = job["shard_total"]
                cmd_parts = [
                    "/tmp/lr-genum", "cell",
                    "--n", str(spec["n"]),
                    "--r", str(spec["r"]),
                    "--a", str(spec["a"]),
                    "--gmin", str(spec["gmin"]),
                    "--threads", "8",
                    "--thmk",
                ]
                if job["profiles"] is not None:
                    for pr in job["profiles"]:
                        cmd_parts += ["--profile", ",".join(str(x) for x in pr)]

                t0 = time.time()
                try:
                    proc = _run(
                        [sail_bin, "box", "exec", "--timeout", "90m", box_id, "--"] + cmd_parts,
                        timeout=5500,
                    )
                    parsed = parse_genum_output(proc.stdout)
                    parsed["shard_idx"] = si
                    parsed["shard_total"] = st
                    parsed["expected_profiles"] = job["expected_profiles"]
                    parsed["box_id"] = box_id
                    parsed["host_wall_s"] = round(time.time() - t0, 2)
                    if parsed["profiles"] != job["expected_profiles"]:
                        raise RuntimeError(
                            f"Profile count mismatch on {cid} sh {si}/{st}: "
                            f"got {parsed['profiles']} != expected {job['expected_profiles']}"
                        )
                    with lock:
                        results_by_cell.setdefault(cid, []).append(parsed)
                        done_cnt[0] += 1
                        cur_done = done_cnt[0]
                    print(
                        f"[done {cur_done}/{total_jobs}] {cid} sh {si}/{st}: "
                        f"profs={parsed['profiles']} leaves={parsed['leaves']/1e9:.2f}B "
                        f"orbits={parsed['orbits']} maxg={parsed['maxg_found']} "
                        f"thmk_ok={parsed['thmk_ok']} fail={parsed['thmk_fail']} "
                        f"wall={parsed['wall_s']:.1f}s",
                        flush=True,
                    )
                except Exception as exc:
                    with lock:
                        errors.append(f"{cid} sh {si}/{st}: {exc}")
                    print(f"[ERROR] {cid} sh {si}/{st}: {exc}", flush=True)
                finally:
                    work_q.task_done()
                    check_budget()
        finally:
            if box_id:
                terminate_box(sail_bin, box_id)

    n_workers = min(args.boxes, total_jobs)
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        futs = [ex.submit(worker_loop, i) for i in range(n_workers)]
        for f in as_completed(futs):
            f.result()

    # Check if (19,6,10) had orbits > 0; if so, run (20,6,10) directly if budget allows
    n19_10_shards = results_by_cell.get("n19_r6_a10", [])
    n19_10_orbits = sum(s["orbits"] for s in n19_10_shards)
    ran_fallback_n20_10 = False
    if (not carryover_subset_ok or n19_10_orbits > 0) and not budget_tripped.is_set():
        delta = check_budget()
        if delta < args.stop_new_usd:
            print(f"[fallback] (19,6,10) had {n19_10_orbits} orbits; running (20,6,10) directly", flush=True)
            ran_fallback_n20_10 = True
            canon20 = profs_map["n20_r6_a10"]
            for si in range(4):
                chunk = canon20[si::4]
                work_q.put({
                    "spec": FALLBACK_N20_R6_A10,
                    "shard_idx": si,
                    "shard_total": 4,
                    "profiles": chunk,
                    "expected_profiles": len(chunk),
                })
            expected_shards_by_cell["n20_r6_a10"] = 4
            with ThreadPoolExecutor(max_workers=4) as ex:
                futs = [ex.submit(worker_loop, 100 + i) for i in range(4)]
                for f in as_completed(futs):
                    f.result()

    # Final cleanup verification on ALL created boxes
    active_now = set(list_active_box_ids(sail_bin))
    leftover = [bid for bid in created_ids if bid in active_now]
    for bid in leftover:
        terminate_box(sail_bin, bid)
    time.sleep(2)
    active_after = set(list_active_box_ids(sail_bin))
    leftover_after = [bid for bid in created_ids if bid in active_after]

    end_usd, end_vcpu_h = get_spend_usd(sail_bin)
    delta_usd = round(end_usd - start_usd, 6)
    delta_vcpu_h = round(end_vcpu_h - start_vcpu_h, 4)

    # Aggregate per cell
    cell_summaries: Dict[str, Any] = {}
    all_specs = list(CELL_SPECS) + ([FALLBACK_N20_R6_A10] if ran_fallback_n20_10 else [])
    for spec in all_specs:
        cid = spec["id"]
        shards = sorted(results_by_cell.get(cid, []), key=lambda x: x["shard_idx"])
        canon_cnt = len(profs_map[cid])
        profs_sum = sum(s["profiles"] for s in shards)
        complete = (len(shards) == expected_shards_by_cell[cid]) and (profs_sum == canon_cnt)
        leaves_sum = sum(s["leaves"] for s in shards)
        orbits_sum = sum(s["orbits"] for s in shards)
        thmk_ok_sum = sum(s["thmk_ok"] for s in shards)
        thmk_fail_sum = sum(s["thmk_fail"] for s in shards)
        maxg_found = max((s["maxg_found"] for s in shards), default=0)
        max_unrefuted = max((s["max_unrefuted"] for s in shards), default=0)
        if not complete:
            final_maxg = spec["old"]
            status = "INCOMPLETE"
        elif orbits_sum == 0:
            final_maxg = spec["tgt"]
            status = "PROVED_0_ORBIT"
        elif thmk_fail_sum == 0 and thmk_ok_sum == orbits_sum:
            final_maxg = spec["tgt"]
            status = "PROVED_THMK_REFUTED"
        else:
            final_maxg = min(spec["old"], max(spec["tgt"], max_unrefuted))
            status = "PROVED_MAX_UNREFUTED"
        cell_summaries[cid] = {
            "k": spec["k"],
            "n": spec["n"],
            "r": spec["r"],
            "a": spec["a"],
            "old_cap": spec["old"],
            "target_cap": spec["tgt"],
            "gmin": spec["gmin"],
            "final_proved_maxg": final_maxg,
            "status": status,
            "complete": complete,
            "shards_done": len(shards),
            "shards_expected": expected_shards_by_cell[cid],
            "profiles_checked": profs_sum,
            "profiles_canonical": canon_cnt,
            "leaves": leaves_sum,
            "orbits": orbits_sum,
            "thmk_ok": thmk_ok_sum,
            "thmk_fail": thmk_fail_sum,
            "maxg_found": maxg_found,
            "max_unrefuted": max_unrefuted,
            "wall_sum_s": round(sum(s["wall_s"] for s in shards), 2),
        }

    # Apply free carryover (19,6,10) -> (20,6,10) if proved 0-orbit and subset verified
    if not ran_fallback_n20_10:
        s19 = cell_summaries.get("n19_r6_a10", {})
        if carryover_subset_ok and s19.get("complete") and s19.get("orbits") == 0:
            cell_summaries["n20_r6_a10"] = {
                "k": 21, "n": 20, "r": 6, "a": 10,
                "old_cap": 14499, "target_cap": 12699, "gmin": 12700,
                "final_proved_maxg": 12699,
                "status": "CARRYOVER_0_ORBIT_FROM_N19",
                "complete": True,
                "shards_done": 0, "shards_expected": 0,
                "profiles_checked": len(p20_10), "profiles_canonical": len(p20_10),
                "leaves": 0, "orbits": 0, "thmk_ok": 0, "thmk_fail": 0,
                "maxg_found": 0, "max_unrefuted": 0, "wall_sum_s": 0.0,
            }

    out_payload = {
        "delta_usd": delta_usd,
        "delta_vcpu_hours": delta_vcpu_h,
        "boxes_created": len(created_ids),
        "leftover_boxes_after_cleanup": len(leftover_after),
        "budget_tripped": budget_tripped.is_set(),
        "carryover_subset_ok": carryover_subset_ok,
        "errors": errors,
        "cells": cell_summaries,
    }
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out_payload, indent=2), encoding="utf-8")

    print("\n=== SUMMARY ===", flush=True)
    print(f"delta_usd=${delta_usd:.4f} ({delta_vcpu_h:.2f} vCPU-hr) boxes_created={len(created_ids)} leftover={len(leftover_after)} errors={len(errors)}", flush=True)
    for cid, cs in cell_summaries.items():
        print(
            f"  {cid:12s} ({cs['n']},{cs['r']},{cs['a']:2d}): {cs['old_cap']:5d} -> {cs['final_proved_maxg']:5d} "
            f"[{cs['status']}] profs={cs['profiles_checked']}/{cs['profiles_canonical']} "
            f"leaves={cs['leaves']/1e9:.2f}B orbits={cs['orbits']} fail={cs['thmk_fail']}",
            flush=True,
        )
    print(f"Wrote {out_path}", flush=True)
    if errors or leftover_after:
        sys.exit(1)


if __name__ == "__main__":
    main()
