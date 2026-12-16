#!/usr/bin/env python3
"""Portable fleet worker for lr-solver (Windows CUDA / Linux CUDA / Colab / macOS Metal).

Claims sharded tasks over HTTP from tools/fleet/server.py, sends periodic heartbeats
while lr-solver executes, parses exact l1_covers / lifts / verdict / shard work-item
counts, and reports results back atomically. Zero third-party dependencies (Python 3.9+).
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import re
import signal
import socket
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from typing import Any, Dict, Optional, Tuple


STOP_FLAG = False


def handle_signal(signum: int, _frame: Any) -> None:
    global STOP_FLAG
    STOP_FLAG = True
    print(f"\n[worker] Received signal {signum}; will stop after current shard.", flush=True)


def threads_for_cpu_pct(cpu_count: int, cpu_pct: int) -> int:
    """Compute worker thread count for a target CPU utilization % (0..100).

    Leaves at least 1 logical core free whenever cpu_pct < 100 and cpu_count > 1
    so the host OS, desktop, and remote management stay responsive.
    """
    cores = max(1, int(cpu_count))
    pct = max(0, min(100, int(cpu_pct)))
    if pct == 0:
        return 1
    if pct >= 100:
        return cores
    rounded = (cores * pct + 50) // 100
    if cores > 1:
        return max(1, min(cores - 1, rounded))
    return 1


def _make_nice_fn(increment: int):
    def _apply() -> None:
        try:
            os.nice(increment)
        except OSError:
            pass

    return _apply


def subprocess_priority_kwargs(priority: str) -> Dict[str, Any]:
    if priority == "normal":
        return {}
    if os.name == "nt":
        if priority == "idle":
            return {"creationflags": getattr(subprocess, "IDLE_PRIORITY_CLASS", 0x00000040)}
        return {"creationflags": getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0x00004000)}
    inc = 19 if priority == "idle" else 10
    return {"preexec_fn": _make_nice_fn(inc)}


def _parse_int_env(local_env: Dict[str, str], key: str) -> Optional[int]:
    if key not in local_env:
        return None
    raw = str(local_env[key]).strip()
    if not raw:
        return None
    try:
        return int(raw)
    except ValueError as exc:
        raise ValueError(f"--env {key} must be an integer (got {local_env[key]!r})") from exc


def resolve_resource_config(
    *,
    cpu_count: int,
    util_pct: Optional[int] = None,
    cpu_pct: Optional[int] = None,
    gpu_pct: Optional[int] = None,
    threads: Optional[int] = None,
    cpu_steal: Optional[bool] = None,
    require_gpu: bool = False,
    local_env: Optional[Dict[str, str]] = None,
) -> Dict[str, Any]:
    local_env = local_env or {}
    env_util = _parse_int_env(local_env, "LR_UTIL")
    env_cpu = _parse_int_env(local_env, "LR_CPU_UTIL")
    env_gpu = _parse_int_env(local_env, "LR_GPU_UTIL")
    env_gpu_flag = _parse_int_env(local_env, "LR_GPU")
    env_steal = _parse_int_env(local_env, "LR_GPU_CPU_STEAL")

    for name, val in [
        ("--util-pct", util_pct),
        ("--cpu-pct", cpu_pct),
        ("--gpu-pct", gpu_pct),
        ("--env LR_UTIL", env_util),
        ("--env LR_CPU_UTIL", env_cpu),
        ("--env LR_GPU_UTIL", env_gpu),
    ]:
        if val is not None and not (0 <= val <= 100):
            raise ValueError(f"{name} must be between 0 and 100 (got {val})")
    if threads is not None and threads < 1:
        raise ValueError(f"--threads must be >= 1 (got {threads})")

    base_util = util_pct if util_pct is not None else (env_util if env_util is not None else 85)
    eff_cpu_pct = cpu_pct if cpu_pct is not None else (env_cpu if env_cpu is not None else base_util)
    eff_gpu_pct = gpu_pct if gpu_pct is not None else (env_gpu if env_gpu is not None else base_util)

    if eff_cpu_pct == 0 and eff_gpu_pct == 0 and threads is None:
        raise ValueError("Cannot set both CPU and GPU utilization to 0% without --threads")

    eff_threads = threads if threads is not None else threads_for_cpu_pct(cpu_count, eff_cpu_pct)

    if cpu_steal is not None:
        eff_cpu_steal = 1 if cpu_steal else 0
    elif env_steal is not None:
        eff_cpu_steal = 1 if env_steal != 0 else 0
    else:
        eff_cpu_steal = 0 if (eff_cpu_pct == 0 and threads is None) else 1

    if require_gpu and (eff_gpu_pct == 0 or env_gpu_flag == 0):
        raise ValueError("--require-gpu cannot be combined with 0% GPU utilization or LR_GPU=0")

    resource_env: Dict[str, str] = {
        "LR_CPU_UTIL": str(eff_cpu_pct),
        "LR_GPU_UTIL": str(eff_gpu_pct),
        "LR_GPU_CPU_STEAL": str(eff_cpu_steal),
    }
    if "LR_CPU_STEAL" not in local_env:
        resource_env["LR_CPU_STEAL"] = "1" if eff_threads > 1 else "0"
    if eff_gpu_pct == 0:
        resource_env["LR_GPU"] = "0"

    return {
        "cpu_count": max(1, cpu_count),
        "cpu_pct": eff_cpu_pct,
        "gpu_pct": eff_gpu_pct,
        "threads": eff_threads,
        "cpu_steal": eff_cpu_steal,
        "resource_env": resource_env,
    }


def detect_gpu_name() -> str:
    try:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-gpu=name", "--format=csv,noheader"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        if out:
            return out.splitlines()[0].strip()
    except Exception:
        pass
    if platform.system() == "Darwin":
        return "Apple Metal"
    return "CPU"


_NO_PROXY_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))


def http_json(
    base_url: str,
    path: str,
    payload: Optional[Dict[str, Any]] = None,
    token: Optional[str] = None,
    timeout: float = 20.0,
) -> Tuple[int, Dict[str, Any]]:
    url = base_url.rstrip("/") + path
    headers = {"Content-Type": "application/json"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    req = urllib.request.Request(url, data=data, headers=headers, method="POST" if data is not None else "GET")
    try:
        with _NO_PROXY_OPENER.open(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8")
            return resp.status, json.loads(raw) if raw else {}
    except urllib.error.HTTPError as e:
        raw = e.read().decode("utf-8", errors="replace")
        try:
            body = json.loads(raw)
        except Exception:
            body = {"error": raw}
        return e.code, body


_BIN_SHA_CACHE: Dict[str, str] = {}
_GIT_SHA_CACHE: Optional[str] = None


def file_sha256(path: str) -> str:
    ap = os.path.abspath(path)
    if ap in _BIN_SHA_CACHE:
        return _BIN_SHA_CACHE[ap]
    h = hashlib.sha256()
    try:
        with open(ap, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        digest = h.hexdigest()
    except OSError:
        digest = "unknown"
    _BIN_SHA_CACHE[ap] = digest
    return digest


def detect_git_sha() -> str:
    global _GIT_SHA_CACHE
    if _GIT_SHA_CACHE is not None:
        return _GIT_SHA_CACHE
    env_sha = os.environ.get("LR_GIT_SHA", "").strip()
    if env_sha:
        _GIT_SHA_CACHE = env_sha
        return _GIT_SHA_CACHE
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        _GIT_SHA_CACHE = out or "unknown"
    except Exception:
        _GIT_SHA_CACHE = "unknown"
    return _GIT_SHA_CACHE


def resolve_engine_binary(
    solver_bin: str,
    engine: str,
    solver_hybrid: Optional[str] = None,
    solver_tree_pure: Optional[str] = None,
) -> str:
    """Resolve the executable path for `engine` ('lr-solver', 'hybrid', or 'tree-pure')."""
    if engine == "hybrid":
        if solver_hybrid:
            return solver_hybrid
        base_dir = os.path.dirname(os.path.abspath(solver_bin))
        exe = "lr_hybrid.exe" if os.name == "nt" else "lr_hybrid"
        return os.path.join(base_dir, exe)
    if engine == "tree-pure":
        if solver_tree_pure:
            return solver_tree_pure
        base_dir = os.path.dirname(os.path.abspath(solver_bin))
        exe = "lr_tree_pure.exe" if os.name == "nt" else "lr_tree_pure"
        return os.path.join(base_dir, exe)
    return solver_bin


def build_engine_cmd(
    bin_path: str,
    engine: str,
    n: int,
    p: int,
    chain: str,
    threads: int,
    max_surv: int,
    shard_idx: int,
    shard_total: int,
    task_env: Optional[Dict[str, str]] = None,
    ref_cpu: bool = False,
    use_gpu: Optional[bool] = None,
    modulus_kind: str = "prime",
) -> list[str]:
    """Build the CLI argv for `lr-solver`, `lr_hybrid`, or `lr_tree_pure`."""
    tenv = task_env or {}
    if engine == "hybrid":
        cmd = [
            bin_path,
            str(n),
            str(p),
            "--threads",
            str(1 if ref_cpu else threads),
            "--shard",
            f"{shard_idx}/{shard_total}",
        ]
        if modulus_kind == "semiprime_units":
            cmd.append("--units-only")
        if tenv.get("LR_HYBRID_S0"):
            cmd += ["--s0", str(tenv["LR_HYBRID_S0"])]
        if tenv.get("LR_MAX_E"):
            cmd += ["--max-e", str(tenv["LR_MAX_E"])]
        if tenv.get("LR_Q0"):
            cmd += ["--q0", str(tenv["LR_Q0"])]
        if ref_cpu:
            cmd += ["--no-gpu", "--no-wgain"]
        elif use_gpu is True:
            cmd.append("--gpu")
        elif use_gpu is False:
            cmd.append("--no-gpu")
        elif "LR_GPU" in tenv:
            cmd.append("--gpu" if str(tenv["LR_GPU"]).strip() not in ("", "0") else "--no-gpu")
        return cmd
    if engine == "tree-pure":
        cmd = [
            bin_path,
            str(n),
            str(p),
            "--threads",
            str(1 if ref_cpu else threads),
            "--shard",
            f"{shard_idx}/{shard_total}",
            "--timeout-ms",
            str(tenv.get("LR_TIMEOUT_MS", "3600000")),
        ]
        if tenv.get("LR_MAX_E"):
            cmd += ["--max-e", str(tenv["LR_MAX_E"])]
        if tenv.get("LR_Q0"):
            cmd += ["--q0", str(tenv["LR_Q0"])]
        if ref_cpu:
            cmd.append("--no-wgain")
        return cmd
    cmd = [
        bin_path,
        "solve",
        str(n),
        str(p),
        str(chain),
        "--threads",
        str(threads),
        "--max-survivors",
        str(max_surv),
    ]
    if modulus_kind == "semiprime_units":
        cmd.append("--units-only")
    return cmd


def parse_solver_output(stdout: str, stderr: str) -> Dict[str, Any]:
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]

    work_items: Optional[int] = None
    total_work_items: Optional[int] = None
    m_sh = re.search(r"SHARD\s+\d+/\d+:\s+(\d+)\s+of\s+(\d+)\s+work items", stderr)
    if m_sh:
        work_items = int(m_sh.group(1))
        total_work_items = int(m_sh.group(2))

    # Support JSON output lines from lr_hybrid and lr_tree_pure
    for ln in reversed(lines):
        if ln.startswith("{") and ln.endswith("}"):
            try:
                d = json.loads(ln)
                if "verdict" in d:
                    verdict = str(d["verdict"]).upper()
                    surv = int(d.get("survivors", 0))
                    tight_only: Optional[int] = 1 if verdict == "TIGHT" else (0 if verdict == "SURVIVOR" else None)
                    non_tight: Optional[int] = 0 if verdict in ("EMPTY", "TIGHT") else surv
                    lh_raw = d.get("l1_hash")
                    l1_hash = str(lh_raw).lower() if lh_raw else None
                    wi = int(d["work_items"]) if "work_items" in d and d["work_items"] is not None else work_items
                    twi = (
                        int(d["total_work_items"])
                        if "total_work_items" in d and d["total_work_items"] is not None
                        else total_work_items
                    )
                    cov_nodes = int(d.get("cover_nodes", d.get("nodes", 0)))
                    used_gpu = bool(int(d.get("gpu", 0)))
                    gpu_nodes = (
                        int(d["gpu_nodes"])
                        if d.get("gpu_nodes") is not None
                        else (cov_nodes if used_gpu else 0)
                    )
                    return {
                        "verdict": verdict,
                        "tight_only": tight_only,
                        "non_tight": non_tight,
                        "l1_covers": int(d["l1_covers"]) if "l1_covers" in d else None,
                        "l1_hash": l1_hash,
                        "lifts": int(d.get("lifts", d.get("census_covers", 0))),
                        "cover_nodes": cov_nodes,
                        "gpu_nodes": gpu_nodes,
                        "used_gpu": used_gpu,
                        "gpu_ms": float(d["gpu_ms"]) if d.get("gpu_ms") is not None else None,
                        "cpu_steal_items": None,
                        "cpu_steal_nodes": None,
                        "gpu_util": None,
                        "work_items": wi,
                        "total_work_items": twi,
                        "stdout_line": ln[:1500],
                    }
            except Exception:
                pass

    l0 = lines[0] if lines else ""
    verdict = l0.split()[0] if l0 else "NONE"

    def grab_int(pattern: str, text: str) -> Optional[int]:
        m = re.search(pattern, text)
        return int(m.group(1)) if m else None

    l1_covers = grab_int(r"l1_covers=(\d+)", stdout)
    m_lh = re.search(r"l1_hash=([0-9a-fA-F]{32})", stdout)
    l1_hash = m_lh.group(1).lower() if m_lh else None
    lifts = grab_int(r"lifts=(\d+)", stdout)
    cover_nodes = grab_int(r"cover_nodes=(\d+)", stdout)
    gpu_nodes = grab_int(r"GPUSTATS[^\n]*\bnodes=(\d+)", stdout)
    cpu_steal_items = grab_int(r"GPUSTATS[^\n]*\bsteal_items=(\d+)", stdout)
    cpu_steal_nodes = grab_int(r"GPUSTATS[^\n]*\bsteal_cnt=(\d+)", stdout)
    gpu_util = grab_int(r"GPUSTATS[^\n]*\bgpu_util=(\d+)", stdout)

    tight_only = None
    non_tight = None
    if "tight_only=true" in stdout:
        tight_only = 1
    elif "tight_only=false" in stdout:
        tight_only = 0
    non_tight = grab_int(r"non_tight=(\d+)", stdout)

    summary_parts = [l0]
    for ln in lines[1:]:
        if ln.startswith("GPUSTATS") or "tight_only=" in ln:
            summary_parts.append(ln)
    return {
        "verdict": verdict,
        "tight_only": tight_only,
        "non_tight": non_tight,
        "l1_covers": l1_covers,
        "l1_hash": l1_hash,
        "lifts": lifts,
        "cover_nodes": cover_nodes,
        "gpu_nodes": gpu_nodes,
        "cpu_steal_items": cpu_steal_items,
        "cpu_steal_nodes": cpu_steal_nodes,
        "gpu_util": gpu_util,
        "work_items": work_items,
        "total_work_items": total_work_items,
        "stdout_line": " | ".join(summary_parts)[:1500],
    }


def run_task(
    solver_bin: str,
    task: Dict[str, Any],
    threads: int,
    local_env_overrides: Dict[str, str],
    require_gpu: bool,
    server_url: str,
    token: Optional[str],
    worker_id: str,
    heartbeat_s: float,
    hard_timeout_s: Optional[float],
    resource_env: Optional[Dict[str, str]] = None,
    priority: str = "below-normal",
    engine_override: str = "auto",
    solver_hybrid: Optional[str] = None,
    solver_tree_pure: Optional[str] = None,
) -> Dict[str, Any]:
    engine = task.get("engine") or "lr-solver"
    if engine_override != "auto":
        engine = engine_override
    bin_path = resolve_engine_binary(solver_bin, engine, solver_hybrid, solver_tree_pure)

    env = os.environ.copy()
    task_env = {str(k): str(v) for k, v in (task.get("env") or {}).items()}
    env.update(task_env)
    # Apply explicit local hardware-specific overrides (--env KEY=VAL)
    env.update(local_env_overrides)
    # Apply resolved worker resource policy (already reconciles CLI flags & --env LR_*_UTIL)
    if resource_env and engine == "lr-solver":
        env.pop("LR_UTIL", None)
        env.update(resource_env)
    elif resource_env and engine == "hybrid" and resource_env.get("LR_GPU") == "0":
        env["LR_GPU"] = "0"
    if task.get("modulus_kind") == "semiprime_units":
        env["LR_UNITS_ONLY"] = "1"
    # Default prime-power moduli q^e to LR_ORDERLY=0 only if not explicitly configured in task env
    if engine == "lr-solver" and task.get("modulus_kind") == "prime_power":
        if "LR_ORDERLY" not in task_env:
            env["LR_ORDERLY"] = "0"
        if "LR_ORDERLY_LEAF" not in task_env:
            env["LR_ORDERLY_LEAF"] = "0"
    env["LR_SPLIT_DEPTH"] = str(task["split_depth"])
    env["LR_SHARD_INFO"] = "1"
    shard_idx = int(task["shard_idx"])
    shard_total = int(task["shard_total"])
    if shard_total > 1:
        env["LR_SHARD"] = f"{shard_idx}/{shard_total}"
    else:
        env["LR_SHARD"] = "0/1"

    try:
        eff_gpu_util = int(env.get("LR_GPU_UTIL", "85").strip())
    except ValueError:
        eff_gpu_util = 85
    if engine == "hybrid":
        if "LR_GPU" in local_env_overrides:
            gpu_requested = local_env_overrides["LR_GPU"].strip() not in ("", "0")
        elif resource_env and resource_env.get("LR_GPU") == "0":
            gpu_requested = False
        elif "LR_GPU" in task_env:
            gpu_requested = task_env["LR_GPU"].strip() not in ("", "0")
        else:
            gpu_requested = bool(task.get("use_gpu"))
        hybrid_use_gpu = gpu_requested and (eff_gpu_util > 0)
        env["LR_GPU"] = "1" if hybrid_use_gpu else "0"
    else:
        hybrid_use_gpu = False
        try:
            gpu_requested = int(env.get("LR_GPU", "0").strip()) != 0
        except ValueError:
            gpu_requested = env.get("LR_GPU", "0").strip() != "0"

    max_surv = 1 if task["expect"] == "EMPTY" else 1000
    cmd = build_engine_cmd(
        bin_path=bin_path,
        engine=engine,
        n=int(task["n"]),
        p=int(task["p"]),
        chain=str(task["chain"]),
        threads=threads,
        max_surv=max_surv,
        shard_idx=shard_idx,
        shard_total=shard_total,
        task_env=task_env,
        ref_cpu=False,
        use_gpu=hybrid_use_gpu if engine == "hybrid" else None,
        modulus_kind=str(task.get("modulus_kind") or "prime"),
    )

    hb_stop = threading.Event()
    eff_hb_s = min(heartbeat_s, max(2.0, float(task.get("lease_ttl_s", 180.0)) / 3.0))

    def hb_loop() -> None:
        while not hb_stop.wait(eff_hb_s):
            try:
                http_json(
                    server_url,
                    "/heartbeat",
                    {
                        "task_id": task["task_id"],
                        "lease_token": task["lease_token"],
                        "worker_id": worker_id,
                    },
                    token=token,
                    timeout=10.0,
                )
            except Exception:
                pass

    hb_thread = threading.Thread(target=hb_loop, daemon=True)
    hb_thread.start()

    t0 = time.perf_counter()
    prio_kwargs = subprocess_priority_kwargs(priority)
    try:
        proc = subprocess.run(
            cmd,
            env=env,
            capture_output=True,
            text=True,
            timeout=hard_timeout_s,
            **prio_kwargs,
        )
        wall_s = time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        hb_stop.set()
        hb_thread.join(timeout=2.0)
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": time.perf_counter() - t0,
            "error_msg": f"hard timeout after {hard_timeout_s}s",
        }
    except Exception as exc:
        hb_stop.set()
        hb_thread.join(timeout=2.0)
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": time.perf_counter() - t0,
            "error_msg": f"exec error: {exc}",
        }
    finally:
        hb_stop.set()
        hb_thread.join(timeout=2.0)

    if proc.returncode != 0:
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": wall_s,
            "error_msg": f"exit={proc.returncode}: {proc.stderr.strip()[:1000]}",
        }

    use_gpu = (engine in ("lr-solver", "hybrid")) and gpu_requested and eff_gpu_util > 0
    if engine in ("lr-solver", "hybrid") and gpu_requested and require_gpu and eff_gpu_util <= 0:
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": wall_s,
            "error_msg": f"GPU required but LR_GPU_UTIL={eff_gpu_util}",
        }
    if use_gpu and require_gpu and (
        "init failed" in proc.stderr
        or "init/run failed" in proc.stderr
        or "falling back to CPU" in proc.stderr
        or "running on CPU" in proc.stderr
    ):
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": wall_s,
            "error_msg": f"GPU required but init failed: {proc.stderr.strip()[:500]}",
        }

    parsed = parse_solver_output(proc.stdout, proc.stderr)
    if (
        engine == "lr-solver"
        and use_gpu
        and require_gpu
        and parsed["gpu_nodes"] is None
        and (parsed["work_items"] or 0) > 0
        and (parsed["cover_nodes"] or 0) > 0
    ):
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": wall_s,
            "error_msg": "GPU required but GPUSTATS missing from solver output",
        }
    if (
        engine == "hybrid"
        and use_gpu
        and require_gpu
        and not parsed.get("used_gpu")
        and (parsed["work_items"] or 0) > 0
    ):
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": wall_s,
            "error_msg": "GPU required but lr_hybrid executed on CPU (gpu=0)",
        }
    if parsed["verdict"] not in ("EMPTY", "TIGHT", "SURVIVOR"):
        return {
            "task_id": task["task_id"],
            "lease_token": task["lease_token"],
            "worker_id": worker_id,
            "ok": False,
            "wall_s": wall_s,
            "error_msg": f"unexpected verdict={parsed['verdict']} stdout={proc.stdout[:400]}",
        }

    result = {
        "task_id": task["task_id"],
        "lease_token": task["lease_token"],
        "worker_id": worker_id,
        "ok": True,
        "wall_s": wall_s,
        "binary_sha256": file_sha256(bin_path),
        "git_sha": detect_git_sha(),
    }
    result.update(parsed)
    return result


def main() -> None:
    signal.signal(signal.SIGINT, handle_signal)
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, handle_signal)

    ap = argparse.ArgumentParser(description="Portable lr-solver fleet worker")
    ap.add_argument("--server", required=True, help="Fleet server base URL, e.g. http://<coordinator-ip>:8765")
    ap.add_argument("--solver", required=True, help="Path to lr-solver / lr-solver.exe binary")
    ap.add_argument(
        "--engine",
        choices=["auto", "lr-solver", "hybrid", "tree-pure"],
        default="auto",
        help="Solver engine override (default: auto = follow task.engine from server)",
    )
    ap.add_argument("--solver-hybrid", default=None, help="Optional explicit path to lr_hybrid binary")
    ap.add_argument("--solver-tree-pure", default=None, help="Optional explicit path to lr_tree_pure binary")
    ap.add_argument("--worker-id", default=socket.gethostname())
    ap.add_argument("--run-id", default=None, help="Optional filter to claim only tasks from one run_id")
    ap.add_argument(
        "--util-pct",
        type=int,
        default=None,
        help="Target CPU+GPU utilization percentage 0..100 (default: 85)",
    )
    ap.add_argument(
        "--cpu-pct",
        type=int,
        default=None,
        help="Target CPU utilization percentage 0..100 (default: inherits --util-pct)",
    )
    ap.add_argument(
        "--gpu-pct",
        type=int,
        default=None,
        help="Target GPU utilization percentage 0..100 (default: inherits --util-pct; 0 disables GPU)",
    )
    ap.add_argument(
        "--threads",
        type=int,
        default=None,
        help="Explicit CPU worker thread count override (default: derived from --cpu-pct)",
    )
    steal_grp = ap.add_mutually_exclusive_group()
    steal_grp.add_argument(
        "--cpu-steal",
        dest="cpu_steal",
        action="store_true",
        default=None,
        help="Enable CPU+GPU hybrid frontier work-stealing (default: enabled when CPU active)",
    )
    steal_grp.add_argument(
        "--no-cpu-steal",
        dest="cpu_steal",
        action="store_false",
        help="Disable CPU+GPU hybrid frontier work-stealing",
    )
    ap.add_argument(
        "--priority",
        choices=["below-normal", "idle", "normal"],
        default="below-normal",
        help="OS process priority for lr-solver child processes (default: below-normal)",
    )
    ap.add_argument("--token", default=os.environ.get("LR_FLEET_TOKEN"))
    gpu_grp = ap.add_mutually_exclusive_group()
    gpu_grp.add_argument("--gpu", dest="gpu", action="store_true", default=None, help="Force LR_GPU=1 for lr-solver/hybrid tasks")
    gpu_grp.add_argument("--no-gpu", dest="gpu", action="store_false", help="Force LR_GPU=0 for all tasks")
    ap.add_argument("--require-gpu", action="store_true")
    ap.add_argument("--heartbeat-s", type=float, default=30.0)
    ap.add_argument("--poll-s", type=float, default=5.0)
    ap.add_argument("--hard-timeout-s", type=float, default=None)
    ap.add_argument(
        "--supports-semiprime",
        action="store_true",
        default=False,
        help="Advertise support for modulus_kind='semiprime_units' (--units-only binaries required)",
    )
    ap.add_argument("--exit-when-empty", action="store_true")
    ap.add_argument("--max-tasks", type=int, default=0, help="Stop after N tasks (0 = unlimited)")
    ap.add_argument("--env", action="append", default=[], help="Local worker env override KEY=VAL")
    args = ap.parse_args()

    local_env: Dict[str, str] = {}
    for kv in args.env:
        if "=" not in kv:
            ap.error(f"--env must be in KEY=VAL format (got {kv!r})")
        k, v = kv.split("=", 1)
        if not k.strip():
            ap.error(f"--env key must be non-empty (got {kv!r})")
        local_env[k.strip()] = v

    if args.gpu is True:
        local_env["LR_GPU"] = "1"
    elif args.gpu is False:
        local_env["LR_GPU"] = "0"

    try:
        rcfg = resolve_resource_config(
            cpu_count=os.cpu_count() or 4,
            util_pct=args.util_pct,
            cpu_pct=args.cpu_pct,
            gpu_pct=args.gpu_pct,
            threads=args.threads,
            cpu_steal=args.cpu_steal,
            require_gpu=args.require_gpu,
            local_env=local_env,
        )
    except ValueError as exc:
        ap.error(str(exc))

    eff_threads = rcfg["threads"]
    resource_env = rcfg["resource_env"]

    hostname = socket.gethostname()
    gpu_name = detect_gpu_name()
    os_name = f"{platform.system()}-{platform.machine()}"

    print(
        f"[worker:{args.worker_id}] Starting on {hostname} ({os_name}, GPU={gpu_name}, "
        f"threads={eff_threads}/{rcfg['cpu_count']}, cpu_pct={rcfg['cpu_pct']}%, "
        f"gpu_pct={rcfg['gpu_pct']}%, cpu_steal={rcfg['cpu_steal']}, priority={args.priority}) "
        f"-> {args.server} solver={args.solver}",
        flush=True,
    )

    done_count = 0
    backoff = args.poll_s
    while not STOP_FLAG:
        if args.max_tasks > 0 and done_count >= args.max_tasks:
            print(f"[worker:{args.worker_id}] Reached --max-tasks={args.max_tasks}; exiting.", flush=True)
            break

        try:
            code, resp = http_json(
                args.server,
                "/claim",
                {
                    "worker_id": args.worker_id,
                    "hostname": hostname,
                    "gpu_name": gpu_name,
                    "threads": eff_threads,
                    "os_name": os_name,
                    "run_id": args.run_id,
                    "supports_semiprime": bool(args.supports_semiprime),
                },
                token=args.token,
            )
        except Exception as exc:
            print(f"[worker:{args.worker_id}] Server unreachable ({exc}); retrying in {backoff:.1f}s...", flush=True)
            time.sleep(backoff)
            backoff = min(30.0, backoff * 1.5)
            continue

        if code != 200:
            print(f"[worker:{args.worker_id}] /claim HTTP {code}: {resp}; retrying in {backoff:.1f}s...", flush=True)
            time.sleep(backoff)
            backoff = min(30.0, backoff * 1.5)
            continue

        backoff = args.poll_s
        task = resp.get("task")
        if task is None:
            if args.exit_when_empty:
                print(f"[worker:{args.worker_id}] Queue empty; exiting.", flush=True)
                break
            time.sleep(args.poll_s)
            continue

        mod_tag = (
            "sp"
            if task.get("modulus_kind") == "semiprime_units"
            else ("pp" if task.get("modulus_kind") == "prime_power" else "p")
        )
        tag = f"task={task['task_id']} run={task['run_id']} n={task['n']} {mod_tag}={task['p']} [{task['chain']}] shard={task['shard_idx']}/{task['shard_total']} (d={task['split_depth']})"
        print(f"[worker:{args.worker_id}] CLAIM {tag}", flush=True)

        res = run_task(
            solver_bin=args.solver,
            task=task,
            threads=eff_threads,
            local_env_overrides=local_env,
            require_gpu=args.require_gpu,
            server_url=args.server,
            token=args.token,
            worker_id=args.worker_id,
            heartbeat_s=args.heartbeat_s,
            hard_timeout_s=args.hard_timeout_s,
            resource_env=resource_env,
            priority=args.priority,
            engine_override=args.engine,
            solver_hybrid=args.solver_hybrid,
            solver_tree_pure=args.solver_tree_pure,
        )

        # Retry reporting result up to 5 times in case of transient network blip
        reported = False
        for attempt in range(5):
            try:
                rcode, rresp = http_json(args.server, "/complete", res, token=args.token, timeout=20.0)
                if rcode in (200, 409):
                    reported = True
                    break
                print(f"[worker:{args.worker_id}] /complete HTTP {rcode}: {rresp}", flush=True)
            except Exception as exc:
                print(f"[worker:{args.worker_id}] /complete retry {attempt+1}/5 failed: {exc}", flush=True)
            time.sleep(2.0 * (attempt + 1))

        if res["ok"]:
            done_count += 1
            steal_info = ""
            if res.get("cpu_steal_items") is not None:
                steal_info = f" steal={res['cpu_steal_items']}"
            print(
                f"[worker:{args.worker_id}] DONE  {tag} -> {res['verdict']} "
                f"wall={res['wall_s']:.2f}s l1={res.get('l1_covers')} lifts={res.get('lifts')} "
                f"items={res.get('work_items')}/{res.get('total_work_items')}{steal_info} reported={reported}",
                flush=True,
            )
        else:
            print(
                f"[worker:{args.worker_id}] FAIL  {tag} -> {res.get('error_msg')} reported={reported}",
                flush=True,
            )


if __name__ == "__main__":
    main()
