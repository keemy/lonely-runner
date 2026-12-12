#!/usr/bin/env python3
"""Reproducible Sail Research Sailbox evaluation & benchmark harness.

Probes Sailbox CPU microarchitecture, SIMD flags, KVM steal/throttling,
outbound network/Tailscale readiness, auto-sleep/wake latency, and runs
bit-exact `x86_64` release benchmarks for:
  - `lr_tree_pure` (coupled WShift Band-2 cherries: k=18 p=53, k=19 p=53, k=20 p=59)
  - `lr-genum` (r=6 medium cell n=17 (6,10) gmin=28000)
  - `lr-solver --no-gpu` (CPU_TURBO large primes k=18 p=647, k=19 p=701)
  - Parallel `N x 8`-vCPU vs single `32`/`64`-vCPU scaling

Safety & Hygiene Guardrails:
  - Zero third-party dependencies (Python 3.9+ stdlib + `sail` CLI `--json`).
  - Reads auth strictly via `sail` CLI (`~/.sail/auth.toml`) or `SAIL_API_KEY`
    env (never prints or logs credentials).
  - Wraps EVERY created Sailbox in `try/finally` with explicit `sail box terminate`
    plus `--max-lifetime-seconds` and `--terminate-after-idle-seconds` safety TTLs.
  - Enforces a hard cumulative spend guard (`--max-vcpu-hours`, default 15.0,
    absolute ceiling 100.0) before launching each phase.
  - Read-only on the repository and `tools/fleet/fleet.db`.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_APP = "lr-eval"
HARD_VCPU_HOUR_CAP = 100.0
EXPECTED_K18_P53_HASH = "2db0681bebcf63fd71092e320426442c"
EXPECTED_K19_P53_40_HASH = "2eef6ce7fda72fcfa89e78574da81a90"
EXPECTED_K19_P53_0_HASH = "666f2c5d96a49d1e5d6cb1c236990400"


def _run(
    cmd: List[str],
    *,
    check: bool = True,
    stream: bool = False,
    timeout: Optional[int] = None,
) -> subprocess.CompletedProcess:
    if stream:
        proc = subprocess.run(cmd, timeout=timeout)
        if check and proc.returncode != 0:
            raise RuntimeError(f"Command failed (rc={proc.returncode}): {' '.join(cmd)}")
        return proc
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
        raise RuntimeError(
            "sail CLI not found in PATH or ~/.sail/bin/sail. "
            "Install Sail CLI and authenticate via `sail auth login` or ~/.sail_env."
        )
    return sail_bin


def get_spend_summary(sail_bin: str) -> Dict[str, Any]:
    proc = _run([sail_bin, "box", "spend", "--json"])
    data = json.loads(proc.stdout)
    vcpu_s = float(data.get("vcpu_seconds") or 0.0)
    mem_s = float(data.get("memory_gib_seconds") or 0.0)
    disk_s = float(data.get("state_disk_gib_seconds") or 0.0)
    cost_usd = float(data.get("cost_usd_nanos") or 0.0) / 1e9
    return {
        "vcpu_seconds": round(vcpu_s, 3),
        "vcpu_hours": round(vcpu_s / 3600.0, 4),
        "memory_gib_hours": round(mem_s / 3600.0, 4),
        "state_disk_gib_hours": round(disk_s / 3600.0, 4),
        "running_seconds": round(float(data.get("running_seconds") or 0.0), 2),
        "cost_usd": round(cost_usd, 6),
        "creation_fees_waived": bool(data.get("creation_fees_waived", False)),
        "rates": data.get("rates", {}),
    }


def enforce_budget_guard(sail_bin: str, max_vcpu_hours: float) -> Dict[str, Any]:
    cap = min(max_vcpu_hours, HARD_VCPU_HOUR_CAP)
    spend = get_spend_summary(sail_bin)
    if spend["vcpu_hours"] >= cap:
        raise RuntimeError(
            f"Budget guard tripped: current metered spend {spend['vcpu_hours']:.4f} vCPU-hr "
            f">= cap {cap:.2f} vCPU-hr. Refusing to create additional Sailboxes."
        )
    return spend


def list_active_boxes(sail_bin: str) -> List[Dict[str, Any]]:
    proc = _run([sail_bin, "box", "list", "--json"])
    data = json.loads(proc.stdout)
    return [b for b in data.get("data", []) if b.get("status") != "terminated"]


def create_box(
    sail_bin: str,
    *,
    app: str,
    name: str,
    vcpus: int,
    mem_gib: int,
    disk_gib: int = 16,
    arch: str = "amd",
    max_lifetime_s: int = 900,
    idle_terminate_s: int = 300,
    auto_sleep: str = "auto",
) -> Tuple[str, float, Dict[str, Any]]:
    t0 = time.time()
    cmd = [
        sail_bin,
        "box",
        "create",
        "--json",
        "--app",
        app,
        "--name",
        name,
        "--arch",
        arch,
        "--vcpus",
        str(vcpus),
        "--memory-limit-gib",
        str(mem_gib),
        "--disk-limit-gib",
        str(disk_gib),
        "--auto-sleep",
        auto_sleep,
        "--max-lifetime-seconds",
        str(max_lifetime_s),
        "--terminate-after-idle-seconds",
        str(idle_terminate_s),
    ]
    info = json.loads(_run(cmd).stdout)
    box_id = info["sailbox_id"]
    return box_id, time.time() - t0, info


def terminate_box(sail_bin: str, box_id: str) -> None:
    proc = _run([sail_bin, "box", "terminate", box_id], check=False)
    if proc.returncode != 0:
        sys.stderr.write(
            f"[warn] terminate {box_id} returned rc={proc.returncode}: {proc.stderr.strip()}\n"
        )


def pack_sources(out_tar: Path) -> None:
    _run(
        [
            "tar",
            "-czf",
            str(out_tar),
            "--exclude=target",
            "--exclude=.git",
            "-C",
            str(REPO_ROOT),
            "tools/solver",
            "tools/genum",
        ]
    )


def cmd_probe(args: argparse.Namespace) -> None:
    sail_bin = check_sail_cli()
    enforce_budget_guard(sail_bin, args.max_vcpu_hours)
    box_id: Optional[str] = None
    try:
        name = f"probe-{args.vcpus}v-{int(time.time())}"
        box_id, dt, _ = create_box(
            sail_bin,
            app=args.app,
            name=name,
            vcpus=args.vcpus,
            mem_gib=max(16, args.mem_gib),
            disk_gib=16,
            max_lifetime_s=300,
            idle_terminate_s=180,
        )
        print(f"[probe] created {box_id} ({args.vcpus} vCPUs) in {dt:.2f}s")
        probe_sh = r"""set -u
uname -a
grep -E '^(PRETTY_NAME|VERSION)=' /etc/os-release || true
lscpu | grep -E 'Architecture|CPU\(s\)|On-line|Off-line|Model name|Thread|Core|Socket|BogoMIPS|L1|L2|L3|NUMA|Hypervisor'
grep -m1 '^flags' /proc/cpuinfo
free -h
df -h /
curl -sS -m 5 -o /dev/null -w "https_github=%{http_code} time=%{time_total}s\n" https://api.github.com/zen || true
curl -sS -m 5 -o /dev/null -w "https_tailscale=%{http_code} time=%{time_total}s\n" "https://controlplane.tailscale.com/key?v=1" || true
curl -sS -I -L -m 5 https://releases.lean-lang.org/lean4/v4.37.0-rc1/lean-4.37.0-rc1-linux.tar.zst | grep -iE '^HTTP/|content-length' | tail -n 2 || true
ls -la /dev/net/tun 2>&1 || true
"""
        _run([sail_bin, "box", "exec", "--timeout", "2m", box_id, "--", "bash", "-lc", probe_sh], stream=True)
    finally:
        if box_id:
            terminate_box(sail_bin, box_id)
            print(f"[probe] terminated {box_id}")


def cmd_build(args: argparse.Namespace) -> None:
    sail_bin = check_sail_cli()
    enforce_budget_guard(sail_bin, args.max_vcpu_hours)
    out_dir = Path(args.bins_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    box_id: Optional[str] = None
    with tempfile.TemporaryDirectory(prefix="sail_src_") as td:
        src_tar = Path(td) / "src.tar.gz"
        pack_sources(src_tar)
        try:
            name = f"build-8v-{int(time.time())}"
            box_id, dt, _ = create_box(
                sail_bin,
                app=args.app,
                name=name,
                vcpus=8,
                mem_gib=16,
                disk_gib=32,
                max_lifetime_s=900,
                idle_terminate_s=300,
            )
            print(f"[build] created {box_id} in {dt:.2f}s")
            _run([sail_bin, "box", "cp", str(src_tar), f"{box_id}:/tmp/src.tar.gz"])
            build_sh = r"""set -euo pipefail
mkdir -p /work /out
tar -xzf /tmp/src.tar.gz -C /work
export DEBIAN_FRONTEND=noninteractive
apt-get update -qq
apt-get install -y -qq build-essential pkg-config >/dev/null
curl -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain stable --profile minimal >/dev/null 2>&1
source "$HOME/.cargo/env"
rustc --version
RUSTFLAGS="-C target-cpu=x86-64-v3" cargo build --release --manifest-path /work/tools/solver/Cargo.toml --bin lr_tree_pure --bin lr-solver -j 8
cp /work/tools/solver/target/release/lr_tree_pure /out/lr_tree_pure_v3
cp /work/tools/solver/target/release/lr-solver /out/lr-solver_v3
RUSTFLAGS="-C target-cpu=x86-64-v4" cargo build --release --manifest-path /work/tools/solver/Cargo.toml --bin lr_tree_pure --target-dir /tmp/target_v4 -j 8
cp /tmp/target_v4/release/lr_tree_pure /out/lr_tree_pure_v4
RUSTFLAGS="-C target-cpu=x86-64-v3" cargo build --release --manifest-path /work/tools/genum/Cargo.toml -j 8
cp /work/tools/genum/target/release/lr-genum /out/lr-genum_v3
ls -lh /out/
"""
            _run(
                [sail_bin, "box", "exec", "--timeout", "10m", box_id, "--", "bash", "-lc", build_sh],
                stream=True,
            )
            for fname in ("lr_tree_pure_v3", "lr_tree_pure_v4", "lr-solver_v3", "lr-genum_v3"):
                _run([sail_bin, "box", "cp", f"{box_id}:/out/{fname}", str(out_dir / fname)])
            print(f"[build] downloaded x86_64 binaries to {out_dir}")
        finally:
            if box_id:
                terminate_box(sail_bin, box_id)
                print(f"[build] terminated {box_id}")


def _pack_bins(bins_dir: Path, out_tar: Path) -> None:
    required = ["lr_tree_pure_v3", "lr_tree_pure_v4", "lr-solver_v3", "lr-genum_v3"]
    for fn in required:
        if not (bins_dir / fn).exists():
            raise FileNotFoundError(
                f"Missing binary {bins_dir / fn}. Run `build --bins-dir {bins_dir}` first."
            )
    _run(["tar", "-czf", str(out_tar), "-C", str(bins_dir)] + required)


GUEST_BENCH_SCRIPT = r"""
import json, os, resource, subprocess, sys, time

vcpus = int(sys.argv[1])
include_heavy = bool(int(sys.argv[2]))
os.makedirs("/out", exist_ok=True)
subprocess.run(["tar", "-xzf", "/tmp/bins.tar.gz", "-C", "/out"], check=True)
for fn in os.listdir("/out"):
    os.chmod(f"/out/{fn}", 0o755)

def read_stat():
    with open("/proc/stat") as fh:
        return [int(x) for x in fh.readline().split()[1:]]

def run_case(label, cmd, env_extra=None, allow_nonzero=False):
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    s0 = read_stat()
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.perf_counter() - t0
    s1 = read_stat()
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    d = [b - a for a, b in zip(s0, s1)]
    tot_j = sum(d[:8]) or 1
    busy_pct = 100.0 * (d[0] + d[1] + d[2] + d[5] + d[6]) / tot_j
    steal_pct = 100.0 * d[7] / tot_j
    lines = [ln.strip() for ln in (proc.stdout + "\n" + proc.stderr).splitlines() if ln.strip()]
    rec = {
        "label": label,
        "wall_s": round(dt, 3),
        "rc": proc.returncode,
        "busy_pct": round(busy_pct, 1),
        "steal_pct": round(steal_pct, 2),
        "peak_rss_mb": round(ru.ru_maxrss / 1024.0, 1),
        "output": lines[:4],
    }
    print("BENCH_REC:" + json.dumps(rec), flush=True)
    if not allow_nonzero and proc.returncode != 0:
        raise RuntimeError(f"{label} failed rc={proc.returncode}")
    return rec

t = str(vcpus)
run_case(f"tp_k18_p53_20_128_v3_{t}T", ["/out/lr_tree_pure_v3", "17", "53", "--q0", "848", "--max-e", "7", "--timeout-ms", "600000", "--shard", "20/128", "--threads", t])
run_case(f"tp_k18_p53_20_128_v4_{t}T", ["/out/lr_tree_pure_v4", "17", "53", "--q0", "848", "--max-e", "7", "--timeout-ms", "600000", "--shard", "20/128", "--threads", t])
run_case(f"tp_k19_p53_40_512_v3_{t}T", ["/out/lr_tree_pure_v3", "18", "53", "--q0", "325", "--max-e", "7", "--timeout-ms", "600000", "--shard", "40/512", "--threads", t])
if include_heavy:
    run_case(f"tp_k19_p53_0_512_v3_{t}T", ["/out/lr_tree_pure_v3", "18", "53", "--q0", "325", "--max-e", "7", "--timeout-ms", "600000", "--shard", "0/512", "--threads", t])
for idx in (30, 40, 50):
    run_case(f"tp_k20_p59_{idx}_120_v3_{t}T", ["/out/lr_tree_pure_v3", "19", "59", "--q0", "472", "--max-e", "7", "--timeout-ms", "600000", "--split-level", "1", "--shard", f"{idx}/120", "--threads", t])

run_case(f"genum_n17_r6_a10_g28000_{t}T", ["/out/lr-genum_v3", "cell", "--n", "17", "--r", "6", "--a", "10", "--gmin", "28000", "--threads", t])

turbo_env = {
    "LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1", "LR_BRANCH": "4",
    "LR_WGAIN": "4", "LR_WGAIN_ROUNDS": "9", "LR_WGAIN_PATTAB": "2", "LR_HW": "0",
    "LR_DOM_LIFT": "1", "LR_GPU": "0", "LR_SPLIT_DEPTH": "3", "LR_SHARD_INFO": "1",
    "LR_C3_CPU_TURBO": "1", "LR_DEFER_UP": "1", "LR_WGAIN_FAST_EXIT": "1",
    "LR_WGAIN_STEP": "7", "LR_WGAIN_MIN_REM": "3",
}
run_case(f"solver_k18_p647_0_128_turbo_{t}T", ["/out/lr-solver_v3", "solve", "17", "647", "2,3,3", "--threads", t, "--timeout-ms", "30000"], env_extra={**turbo_env, "LR_SHARD": "0/128"}, allow_nonzero=True)
run_case(f"solver_k19_p701_0_256_turbo_{t}T", ["/out/lr-solver_v3", "solve", "18", "701", "19", "--threads", t, "--timeout-ms", "30000"], env_extra={**turbo_env, "LR_SHARD": "0/256"}, allow_nonzero=True)
"""


def cmd_bench(args: argparse.Namespace) -> None:
    sail_bin = check_sail_cli()
    enforce_budget_guard(sail_bin, args.max_vcpu_hours)
    bins_dir = Path(args.bins_dir).resolve()
    box_id: Optional[str] = None
    with tempfile.TemporaryDirectory(prefix="sail_bins_") as td:
        bins_tar = Path(td) / "bins.tar.gz"
        _pack_bins(bins_dir, bins_tar)
        try:
            mem_gib = max(16, args.vcpus)
            name = f"bench-{args.vcpus}v-{int(time.time())}"
            box_id, dt, _ = create_box(
                sail_bin,
                app=args.app,
                name=name,
                vcpus=args.vcpus,
                mem_gib=mem_gib,
                disk_gib=16,
                max_lifetime_s=600,
                idle_terminate_s=240,
            )
            print(f"[bench] created {box_id} ({args.vcpus} vCPUs) in {dt:.2f}s")
            _run([sail_bin, "box", "cp", str(bins_tar), f"{box_id}:/tmp/bins.tar.gz"])
            proc = _run(
                [
                    sail_bin,
                    "box",
                    "exec",
                    "--timeout",
                    "10m",
                    box_id,
                    "--",
                    "python3",
                    "-u",
                    "-c",
                    GUEST_BENCH_SCRIPT,
                    str(args.vcpus),
                    "1" if args.include_heavy else "0",
                ]
            )
            for line in proc.stdout.splitlines():
                if line.startswith("BENCH_REC:"):
                    rec = json.loads(line[len("BENCH_REC:") :])
                    if rec["label"].startswith("tp_k18_p53_20_128"):
                        joined = " ".join(rec["output"])
                        assert EXPECTED_K18_P53_HASH in joined, f"l1_hash mismatch: {joined}"
                        assert '"survivors":0' in joined, f"unexpected survivors: {joined}"
                    if rec["label"].startswith("tp_k19_p53_40_512"):
                        joined = " ".join(rec["output"])
                        assert EXPECTED_K19_P53_40_HASH in joined, f"l1_hash mismatch: {joined}"
                        assert '"survivors":0' in joined, f"unexpected survivors: {joined}"
                    if rec["label"].startswith("tp_k19_p53_0_512"):
                        joined = " ".join(rec["output"])
                        assert EXPECTED_K19_P53_0_HASH in joined, f"l1_hash mismatch: {joined}"
                        assert '"survivors":0' in joined, f"unexpected survivors: {joined}"
                    print(json.dumps(rec))
        finally:
            if box_id:
                terminate_box(sail_bin, box_id)
                print(f"[bench] terminated {box_id}")


def cmd_scale(args: argparse.Namespace) -> None:
    sail_bin = check_sail_cli()
    enforce_budget_guard(sail_bin, args.max_vcpu_hours)
    bins_dir = Path(args.bins_dir).resolve()
    guest_par = r"""
import json, os, subprocess, sys, time
os.makedirs("/out", exist_ok=True)
subprocess.run(["tar", "-xzf", "/tmp/bins.tar.gz", "-C", "/out"], check=True)
for fn in os.listdir("/out"):
    os.chmod(f"/out/{fn}", 0o755)
t = sys.argv[1]
def run_one(cmd, env_extra=None):
    env = os.environ.copy()
    if env_extra:
        env.update(env_extra)
    t0 = time.perf_counter()
    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
    return {"wall_s": round(time.perf_counter() - t0, 3), "rc": p.returncode,
            "lines": [l.strip() for l in p.stdout.splitlines() if l.strip()][:3]}
r1 = run_one(["/out/lr_tree_pure_v3", "18", "53", "--q0", "325", "--max-e", "7", "--timeout-ms", "600000", "--shard", "40/512", "--threads", t])
env = {
    "LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1", "LR_BRANCH": "4",
    "LR_WGAIN": "4", "LR_WGAIN_ROUNDS": "9", "LR_WGAIN_PATTAB": "2", "LR_HW": "0",
    "LR_DOM_LIFT": "1", "LR_GPU": "0", "LR_SPLIT_DEPTH": "3", "LR_SHARD_INFO": "1",
    "LR_C3_CPU_TURBO": "1", "LR_DEFER_UP": "1", "LR_WGAIN_FAST_EXIT": "1",
    "LR_WGAIN_STEP": "7", "LR_WGAIN_MIN_REM": "3", "LR_SHARD": "0/128",
}
r2 = run_one(["/out/lr-solver_v3", "solve", "17", "647", "2,3,3", "--threads", t, "--timeout-ms", "30000"], env)
print("SCALE_RES:" + json.dumps({"tp_k19_p53_40_512": r1, "solver_k18_p647": r2}))
"""
    with tempfile.TemporaryDirectory(prefix="sail_scale_") as td:
        bins_tar = Path(td) / "bins.tar.gz"
        _pack_bins(bins_dir, bins_tar)
        ts = int(time.time())

        def worker(idx: int) -> Dict[str, Any]:
            bid: Optional[str] = None
            try:
                bid, dt, _ = create_box(
                    sail_bin,
                    app=args.app,
                    name=f"scale-{args.vcpus}v-{idx}-{ts}",
                    vcpus=args.vcpus,
                    mem_gib=max(16, args.vcpus),
                    disk_gib=16,
                    max_lifetime_s=360,
                    idle_terminate_s=180,
                )
                _run([sail_bin, "box", "cp", str(bins_tar), f"{bid}:/tmp/bins.tar.gz"])
                proc = _run(
                    [sail_bin, "box", "exec", "--timeout", "5m", bid, "--", "python3", "-c", guest_par, str(args.vcpus)]
                )
                payload: Dict[str, Any] = {}
                for ln in proc.stdout.splitlines():
                    if ln.startswith("SCALE_RES:"):
                        payload = json.loads(ln[len("SCALE_RES:") :])
                return {"idx": idx, "box_id": bid, "create_s": round(dt, 2), **payload}
            finally:
                if bid:
                    terminate_box(sail_bin, bid)

        with concurrent.futures.ThreadPoolExecutor(max_workers=args.boxes) as ex:
            results = [f.result() for f in [ex.submit(worker, i) for i in range(args.boxes)]]
        for r in results:
            print(json.dumps(r))


def cmd_verify_zero(args: argparse.Namespace) -> None:
    sail_bin = check_sail_cli()
    active = list_active_boxes(sail_bin)
    ckpts = json.loads(_run([sail_bin, "checkpoint", "list", "--json"]).stdout)
    spend = get_spend_summary(sail_bin)
    print(
        json.dumps(
            {
                "active_sailboxes": len(active),
                "active_ids": [b["sailbox_id"] for b in active],
                "checkpoints": len(ckpts),
                "spend": spend,
            },
            indent=2,
        )
    )
    if args.terminate_leaked and active:
        for b in active:
            terminate_box(sail_bin, b["sailbox_id"])
            print(f"[cleanup] terminated leaked box {b['sailbox_id']}")
    elif active:
        sys.exit(1)


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        description="Sail Research Sailbox hardware/benchmark probe for Lonely Runner."
    )
    p.add_argument("--app", default=DEFAULT_APP, help="Sail app name (default: lr-eval)")
    p.add_argument(
        "--max-vcpu-hours",
        type=float,
        default=15.0,
        help="Cumulative vCPU-hour safety cap before launching new boxes (hard max 100.0)",
    )
    sub = p.add_subparsers(dest="cmd", required=True)

    sp_probe = sub.add_parser("probe", help="Inspect CPU, SIMD flags, RAM, disk, and network")
    sp_probe.add_argument("--vcpus", type=int, default=8)
    sp_probe.add_argument("--mem-gib", type=int, default=16)
    sp_probe.set_defaults(func=cmd_probe)

    sp_build = sub.add_parser("build", help="Compile x86_64 release binaries on an 8-vCPU Sailbox")
    sp_build.add_argument("--bins-dir", default="/tmp/sail_eval_bins")
    sp_build.set_defaults(func=cmd_build)

    sp_bench = sub.add_parser("bench", help="Run lr_tree_pure, lr-genum, and lr-solver benchmarks")
    sp_bench.add_argument("--vcpus", type=int, default=8)
    sp_bench.add_argument("--bins-dir", default="/tmp/sail_eval_bins")
    sp_bench.add_argument("--include-heavy", action="store_true", help="Also run k=19 p=53 shard 0/512")
    sp_bench.set_defaults(func=cmd_bench)

    sp_scale = sub.add_parser("scale", help="Run N parallel Sailboxes to measure multi-box scaling")
    sp_scale.add_argument("--boxes", type=int, default=4)
    sp_scale.add_argument("--vcpus", type=int, default=8)
    sp_scale.add_argument("--bins-dir", default="/tmp/sail_eval_bins")
    sp_scale.set_defaults(func=cmd_scale)

    sp_vz = sub.add_parser("verify-zero", help="Verify 0 active Sailboxes/checkpoints and print spend")
    sp_vz.add_argument(
        "--terminate-leaked",
        action="store_true",
        help="Terminate any non-terminated Sailboxes found",
    )
    sp_vz.set_defaults(func=cmd_verify_zero)

    return p


def main() -> None:
    parser = build_parser()
    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
