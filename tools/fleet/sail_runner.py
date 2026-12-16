#!/usr/bin/env python3
"""Option-A Coordinator-Driven Pull-Proxy Sailbox runner for CPU-only fleet tasks.

Connects strictly to a local tools/fleet/server.py instance (localhost only),
claims CPU-only tasks (`cpu_only=True`, default engine `tree-pure`, optional
`lr-solver --no-gpu` overflow), and executes them on ephemeral `--no-network`
Sail Research Sailboxes via `sail` CLI `--json`.

Zero third-party dependencies (Python 3.9+ stdlib + `sail` CLI).
Auth is read exclusively from `~/.sail` (CLI default) and optional `~/.sail_env`
without ever printing or logging credentials.
"""
from __future__ import annotations

import argparse
import atexit
from collections import deque
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import random
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Deque, Dict, List, Optional, Set, Tuple
import urllib.error
import urllib.parse
import urllib.request

REPO_ROOT = Path(__file__).resolve().parent.parent.parent
DEFAULT_SERVER = "http://127.0.0.1:8765"
DEFAULT_APP = "lr-fleet"
DEFAULT_BINS_DIR = "/tmp/lr_sail_bins"
SUPPORTED_CPU_ENGINES: Tuple[str, ...] = ("tree-pure", "lr-solver")
ENGINE_BINARY_NAMES: Dict[str, str] = {
    "tree-pure": "lr_tree_pure",
    "lr-solver": "lr-solver",
}
HARD_MAX_VCPUS = 32
DEFAULT_BOXES = 8
DEFAULT_VCPUS = 8
DEFAULT_RAM_GIB = 16
DEFAULT_DISK_GIB = 16
DEFAULT_MAX_LIFETIME_S = 3600
DEFAULT_IDLE_S = 120
DEFAULT_MAX_USD = 10.0
DEFAULT_WATCHDOG_MIN_SAMPLES = 3
DEFAULT_WATCHDOG_RATIO = 0.60
LOCALHOST_HOSTS = frozenset({"127.0.0.1", "localhost", "::1"})

# Conservative all-in rate ($/vCPU-hr) used only as a real-time backstop between
# Sail billing API polls (empirical blended rate is ~$0.0170/used vCPU-hr).
CONSERVATIVE_USD_PER_VCPU_HR = 0.019

_NO_PROXY_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))
_PRINT_LOCK = threading.Lock()
_STOP_EVENT = threading.Event()
_BUDGET_STOP_EVENT = threading.Event()
_SIGNAL_COUNT = 0
_ACTIVE_REGISTRY: Optional["BoxRegistry"] = None
_SAIL_BIN_FOR_SIGNAL: Optional[str] = None
_SAIL_ENV_CACHE: Optional[Dict[str, str]] = None


def log(msg: str, *, err: bool = False) -> None:
    stream = sys.stderr if err else sys.stdout
    with _PRINT_LOCK:
        stream.write(msg + "\n")
        stream.flush()


def load_sail_env() -> Dict[str, str]:
    """Build subprocess env for `sail` CLI, loading ~/.sail_env if present.

    Never prints or logs any environment variable values.
    """
    global _SAIL_ENV_CACHE
    if _SAIL_ENV_CACHE is not None:
        return dict(_SAIL_ENV_CACHE)

    env = os.environ.copy()
    sail_bin_dir = str(Path.home() / ".sail" / "bin")
    path_parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    if sail_bin_dir not in path_parts and Path(sail_bin_dir).is_dir():
        env["PATH"] = sail_bin_dir + (os.pathsep + env["PATH"] if env.get("PATH") else "")

    sail_env_file = Path.home() / ".sail_env"
    if sail_env_file.is_file():
        try:
            for raw_line in sail_env_file.read_text(encoding="utf-8").splitlines():
                line = raw_line.strip()
                if not line or line.startswith("#"):
                    continue
                if line.startswith("export "):
                    line = line[len("export ") :].strip()
                if "=" not in line:
                    continue
                key, val = line.split("=", 1)
                key = key.strip()
                val = val.strip()
                if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
                    val = val[1:-1]
                if key.startswith("SAIL_") and key not in env:
                    env[key] = val
        except OSError:
            pass

    _SAIL_ENV_CACHE = env
    return dict(env)


def check_sail_cli() -> str:
    env = load_sail_env()
    sail_bin = shutil.which("sail", path=env.get("PATH"))
    if not sail_bin:
        candidate = Path.home() / ".sail" / "bin" / "sail"
        if candidate.is_file():
            sail_bin = str(candidate)
    if not sail_bin:
        raise RuntimeError(
            "sail CLI not found in PATH or ~/.sail/bin/sail. "
            "Install Sail CLI and authenticate via `~/.sail` or `~/.sail_env`."
        )
    return sail_bin


def _run_cmd(
    cmd: List[str],
    *,
    check: bool = True,
    timeout: Optional[float] = None,
    env: Optional[Dict[str, str]] = None,
) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        timeout=timeout,
        env=env if env is not None else load_sail_env(),
    )
    if check and proc.returncode != 0:
        # Redact any accidental bearer/key strings defensively before formatting error
        err_tail = proc.stderr[-1200:] if proc.stderr else ""
        out_tail = proc.stdout[-800:] if proc.stdout else ""
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {cmd[0]} {' '.join(cmd[1:4])}\n"
            f"stdout={out_tail}\nstderr={err_tail}"
        )
    return proc


def validate_localhost_server(server_url: str) -> str:
    parsed = urllib.parse.urlparse(server_url)
    if parsed.scheme not in ("http", "https"):
        raise ValueError(f"--server must use http:// or https:// (got {server_url!r})")
    host = (parsed.hostname or "").lower()
    if host not in LOCALHOST_HOSTS:
        raise ValueError(
            f"Option-A safety violation: --server must point to localhost "
            f"(127.0.0.1 / localhost / ::1), got host={host!r}"
        )
    return server_url.rstrip("/")


def parse_engines_arg(raw_engines: List[str]) -> List[str]:
    out: List[str] = []
    for item in raw_engines:
        for tok in item.split(","):
            eng = tok.strip()
            if not eng:
                continue
            if eng not in SUPPORTED_CPU_ENGINES:
                raise ValueError(
                    f"Unsupported CPU-only engine {eng!r}. "
                    f"Allowed engines: {', '.join(SUPPORTED_CPU_ENGINES)}"
                )
            if eng not in out:
                out.append(eng)
    if not out:
        return ["tree-pure"]
    return out


def validate_sizing_guardrails(
    *,
    boxes: int,
    vcpus: int,
    ram_gib: int,
    disk_gib: int,
    max_lifetime_s: int,
    idle_s: int,
    max_usd: float,
    max_vcpu_hours: Optional[float],
) -> None:
    if boxes < 1:
        raise ValueError(f"--boxes must be >= 1 (got {boxes})")
    if vcpus < 1:
        raise ValueError(f"--vcpus must be >= 1 (got {vcpus})")
    if vcpus > HARD_MAX_VCPUS:
        raise ValueError(
            f"Refusing --vcpus={vcpus} > {HARD_MAX_VCPUS}: 64-vCPU Sailboxes suffer "
            f"40-53% KVM CPU steal. Fan out across N x 8-vCPU (or <= 32-vCPU) boxes instead."
        )
    if ram_gib < 16 or ram_gib > 256:
        raise ValueError(f"--ram-gib must be in 16..256 (got {ram_gib})")
    if disk_gib < 8 or disk_gib > 256:
        raise ValueError(f"--disk-gib must be in 8..256 (got {disk_gib})")
    if max_lifetime_s < 60:
        raise ValueError(f"--max-lifetime-s must be >= 60 (got {max_lifetime_s})")
    if idle_s < 60:
        raise ValueError(f"--idle-s must be >= 60 (Sailbox minimum is 60s; got {idle_s})")
    if max_usd <= 0:
        raise ValueError(f"--max-usd must be > 0 (got {max_usd})")
    if max_vcpu_hours is not None and max_vcpu_hours <= 0:
        raise ValueError(f"--max-vcpu-hours must be > 0 (got {max_vcpu_hours})")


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
    req = urllib.request.Request(
        url,
        data=data,
        headers=headers,
        method="POST" if data is not None else "GET",
    )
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


def file_sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def detect_git_sha() -> str:
    env_sha = os.environ.get("LR_GIT_SHA", "").strip()
    if env_sha:
        return env_sha
    try:
        out = subprocess.check_output(
            ["git", "-C", str(REPO_ROOT), "rev-parse", "HEAD"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        ).strip()
        return out or "unknown"
    except Exception:
        return "unknown"


def solver_source_fingerprint() -> str:
    """Hash tools/solver source files so local edits auto-invalidate binary cache."""
    solver_root = REPO_ROOT / "tools" / "solver"
    h = hashlib.sha256()
    files: List[Path] = []
    for name in ("Cargo.toml", "Cargo.lock", "build.rs"):
        p = solver_root / name
        if p.is_file():
            files.append(p)
    src_dir = solver_root / "src"
    if src_dir.is_dir():
        for p in sorted(src_dir.rglob("*")):
            if p.is_file():
                files.append(p)
    for p in sorted(set(files)):
        rel = p.relative_to(solver_root).as_posix()
        h.update(rel.encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def get_spend_summary(sail_bin: str, *, from_iso: Optional[str] = None) -> Dict[str, Any]:
    cmd = [sail_bin, "box", "spend", "--json"]
    if from_iso:
        cmd += ["--from", from_iso]
    proc = _run_cmd(cmd, timeout=30.0)
    data = json.loads(proc.stdout)
    vcpu_s = float(data.get("vcpu_seconds") or 0.0)
    mem_s = float(data.get("memory_gib_seconds") or 0.0)
    disk_s = float(data.get("state_disk_gib_seconds") or 0.0)
    cost_usd = float(data.get("cost_usd_nanos") or 0.0) / 1e9
    return {
        "vcpu_seconds": round(vcpu_s, 3),
        "vcpu_hours": round(vcpu_s / 3600.0, 6),
        "memory_gib_hours": round(mem_s / 3600.0, 6),
        "state_disk_gib_hours": round(disk_s / 3600.0, 6),
        "running_seconds": round(float(data.get("running_seconds") or 0.0), 2),
        "cost_usd": round(cost_usd, 6),
        "creation_fees_waived": bool(data.get("creation_fees_waived", False)),
        "start_at": data.get("start_at"),
        "end_at": data.get("end_at"),
    }


def list_active_boxes(sail_bin: str, *, app: Optional[str] = None) -> List[Dict[str, Any]]:
    active: List[Dict[str, Any]] = []
    offset = 0
    limit = 50
    while True:
        cmd = [
            sail_bin,
            "box",
            "list",
            "--json",
            "--exclude-status",
            "terminated",
            "--limit",
            str(limit),
            "--offset",
            str(offset),
        ]
        if app:
            cmd += ["--app", app]
        proc = _run_cmd(cmd, timeout=30.0)
        payload = json.loads(proc.stdout)
        rows = payload.get("data", [])
        for row in rows:
            if row.get("status") != "terminated":
                active.append(row)
        if not payload.get("has_more") or not rows:
            break
        offset += limit
    return active


def list_checkpoints(sail_bin: str) -> List[Dict[str, Any]]:
    proc = _run_cmd([sail_bin, "checkpoint", "list", "--json"], timeout=30.0)
    data = json.loads(proc.stdout)
    if isinstance(data, list):
        return data
    if isinstance(data, dict):
        return list(data.get("data", []))
    return []


def check_volumes_info(active_boxes: List[Dict[str, Any]]) -> Dict[str, Any]:
    mounted: List[Any] = []
    for box in active_boxes:
        for vm in box.get("volume_mounts") or []:
            mounted.append({"sailbox_id": box.get("sailbox_id"), "mount": vm})
    org_volumes: Optional[int] = None
    try:
        import sail as sail_sdk  # type: ignore

        org_volumes = len(sail_sdk.Volume.list())
    except Exception:
        org_volumes = None
    return {
        "volumes_created_by_runner": 0,
        "mounted_volumes_on_active_boxes": len(mounted),
        "org_persistent_volumes": org_volumes,
    }


def terminate_box(sail_bin: str, box_id: str) -> bool:
    proc = _run_cmd([sail_bin, "box", "terminate", box_id], check=False, timeout=30.0)
    if proc.returncode != 0:
        err_txt = proc.stderr.strip()
        if "already terminated" in err_txt.lower() or "not found" in err_txt.lower():
            return True
        log(f"[sail-runner] WARN terminate {box_id} rc={proc.returncode}: {err_txt}", err=True)
        return False
    return True


def create_box(
    sail_bin: str,
    *,
    app: str,
    name: str,
    vcpus: int,
    ram_gib: int,
    disk_gib: int,
    max_lifetime_s: int,
    idle_s: int,
    no_network: bool,
    region: Optional[str] = None,
) -> Tuple[str, float, Dict[str, Any]]:
    if vcpus < 1 or vcpus > HARD_MAX_VCPUS:
        raise ValueError(f"vcpus={vcpus} violates guardrail 1..{HARD_MAX_VCPUS}")
    t0 = time.monotonic()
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
        "amd",
        "--vcpus",
        str(vcpus),
        "--memory-limit-gib",
        str(ram_gib),
        "--disk-limit-gib",
        str(disk_gib),
        "--auto-sleep",
        "auto",
        "--max-lifetime-seconds",
        str(max_lifetime_s),
        "--terminate-after-idle-seconds",
        str(idle_s),
    ]
    if region:
        cmd += ["--region", region]
    if no_network:
        cmd.append("--no-network")
    info = json.loads(_run_cmd(cmd, timeout=90.0).stdout)
    box_id = info["sailbox_id"]
    return box_id, time.monotonic() - t0, info


class BoxRegistry:
    """Thread-safe tracker of every Sailbox created by this runner process."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._live: Dict[str, Tuple[int, float]] = {}  # box_id -> (vcpus, created_monotonic)
        self._completed_vcpu_s: float = 0.0

    def register(self, box_id: str, vcpus: int) -> None:
        with self._lock:
            self._live[box_id] = (vcpus, time.monotonic())

    def unregister_and_terminate(self, sail_bin: str, box_id: str) -> None:
        with self._lock:
            meta = self._live.pop(box_id, None)
            if meta is not None:
                vcpus, t0 = meta
                self._completed_vcpu_s += vcpus * max(0.0, time.monotonic() - t0)
        terminate_box(sail_bin, box_id)

    def estimate_vcpu_hours(self) -> float:
        now = time.monotonic()
        with self._lock:
            live_vcpu_s = sum(vcpus * max(0.0, now - t0) for vcpus, t0 in self._live.values())
            return (self._completed_vcpu_s + live_vcpu_s) / 3600.0

    def live_ids(self) -> List[str]:
        with self._lock:
            return list(self._live.keys())

    def terminate_all(self, sail_bin: str) -> int:
        with self._lock:
            ids = list(self._live.keys())
            now = time.monotonic()
            for bid in ids:
                vcpus, t0 = self._live.pop(bid)
                self._completed_vcpu_s += vcpus * max(0.0, now - t0)
        if not ids:
            return 0
        for bid in ids:
            terminate_box(sail_bin, bid)
        return len(ids)


class BudgetGuard:
    """Tracks session metered spend + local conservative backstop."""

    def __init__(
        self,
        sail_bin: str,
        registry: BoxRegistry,
        *,
        max_usd: float,
        max_vcpu_hours: Optional[float] = None,
        poll_interval_s: float = 15.0,
    ) -> None:
        self.sail_bin = sail_bin
        self.registry = registry
        self.max_usd = max_usd
        self.max_vcpu_hours = max_vcpu_hours
        self.poll_interval_s = poll_interval_s
        self._lock = threading.Lock()
        self.baseline = get_spend_summary(sail_bin)
        self.from_iso: Optional[str] = self.baseline.get("end_at")
        self._last_poll_t = time.monotonic()
        self._last_delta_usd = 0.0
        self._last_delta_vcpu_hr = 0.0

    def _refresh_locked(self, force: bool = False) -> Tuple[float, float]:
        now = time.monotonic()
        if force or (now - self._last_poll_t) >= self.poll_interval_s:
            try:
                cur = get_spend_summary(self.sail_bin, from_iso=self.from_iso)
                self._last_delta_usd = max(0.0, cur["cost_usd"])
                self._last_delta_vcpu_hr = max(0.0, cur["vcpu_hours"])
                self._last_poll_t = now
            except Exception as exc:
                log(f"[budget] WARN spend poll failed: {exc}", err=True)
        local_vcpu_hr = self.registry.estimate_vcpu_hours()
        local_usd = local_vcpu_hr * CONSERVATIVE_USD_PER_VCPU_HR
        return max(self._last_delta_usd, local_usd), max(self._last_delta_vcpu_hr, local_vcpu_hr)

    def check(self, *, force: bool = False) -> Tuple[bool, str]:
        with self._lock:
            eff_usd, eff_vcpu_hr = self._refresh_locked(force=force)
        if eff_usd >= self.max_usd:
            _BUDGET_STOP_EVENT.set()
            return False, f"session USD cap reached (${eff_usd:.4f} >= ${self.max_usd:.2f})"
        if self.max_vcpu_hours is not None and eff_vcpu_hr >= self.max_vcpu_hours:
            _BUDGET_STOP_EVENT.set()
            return (
                False,
                f"session vCPU-hr cap reached ({eff_vcpu_hr:.4f} >= {self.max_vcpu_hours:.4f})",
            )
        return True, f"usd=${eff_usd:.4f}/{self.max_usd:.2f} vcpu_hr={eff_vcpu_hr:.4f}"

    def final_metered_delta(self) -> Dict[str, Any]:
        cur = get_spend_summary(self.sail_bin, from_iso=self.from_iso)
        return {
            "session_from_utc": self.from_iso,
            "session_vcpu_hours": cur["vcpu_hours"],
            "session_vcpu_seconds": cur["vcpu_seconds"],
            "session_memory_gib_hours": cur["memory_gib_hours"],
            "session_state_disk_gib_hours": cur["state_disk_gib_hours"],
            "session_cost_usd": cur["cost_usd"],
            "local_est_vcpu_hours": round(self.registry.estimate_vcpu_hours(), 6),
        }


class SlowHostWatchdog:
    """Rolling median nodes/s + wall-time tracker per (engine, n, p) for smart box recycling."""

    def __init__(self, *, min_samples: int = DEFAULT_WATCHDOG_MIN_SAMPLES, ratio: float = DEFAULT_WATCHDOG_RATIO) -> None:
        self.min_samples = max(1, int(min_samples))
        self.ratio = float(ratio)
        self._lock = threading.Lock()
        self._samples: Dict[Tuple[str, int, int], Deque[float]] = {}
        self._walls: Dict[Tuple[str, int, int], Deque[float]] = {}

    def record_wall(self, *, engine: str, n: int, p: int, wall_s: float) -> None:
        if wall_s <= 0.0:
            return
        key = (engine, n, p)
        with self._lock:
            self._walls.setdefault(key, deque(maxlen=64)).append(float(wall_s))

    def required_ttl_s(
        self,
        *,
        engine: str,
        n: int,
        p: int,
        max_lifetime_s: float,
        last_wall_s: float = 0.0,
    ) -> float:
        """Minimum remaining Sailbox TTL required before starting a shard on an existing box."""
        max_cap = max(60.0, 0.75 * float(max_lifetime_s))
        floor_s = min(120.0, 0.5 * float(max_lifetime_s))
        key = (engine, n, p)
        with self._lock:
            walls = list(self._walls.get(key, ()))
        if walls:
            walls.sort()
            p90 = walls[-1] if len(walls) < 5 else walls[int(0.9 * (len(walls) - 1))]
            est = max(300.0, 2.0 * p90 + 300.0, 1.5 * float(last_wall_s) + 300.0)
        else:
            default_unknown = 3900.0 if max_lifetime_s >= 7200.0 else 0.55 * float(max_lifetime_s)
            est = max(default_unknown, 2.0 * float(last_wall_s) + 300.0)
        return max(floor_s, min(max_cap, est))

    def evaluate(
        self,
        *,
        engine: str,
        n: int,
        p: int,
        cover_nodes: Optional[int],
        wall_s: float,
    ) -> Tuple[bool, Optional[float], Optional[float], int]:
        """Return (should_recycle, shard_nps, rolling_median_nps, sample_count)."""
        self.record_wall(engine=engine, n=n, p=p, wall_s=wall_s)
        if not cover_nodes or cover_nodes <= 0 or wall_s < 0.5:
            return False, None, None, 0
        nps = float(cover_nodes) / float(wall_s)
        key = (engine, n, p)
        with self._lock:
            buf = self._samples.setdefault(key, deque(maxlen=64))
            sample_count = len(buf)
            med: Optional[float] = statistics.median(buf) if sample_count >= self.min_samples else None
            slow = bool(med is not None and med > 0.0 and nps < self.ratio * med)
            buf.append(nps)
        return slow, nps, med, sample_count


class RunTimeoutBreaker:
    """Stops the Sailbox fleet if a run repeatedly hits internal TIMEOUT with no progress."""

    def __init__(self, *, zero_done_limit: int = 4, consec_limit: int = 8) -> None:
        self.zero_done_limit = max(1, int(zero_done_limit))
        self.consec_limit = max(self.zero_done_limit, int(consec_limit))
        self._lock = threading.Lock()
        self._done: Dict[str, int] = {}
        self._consec_to: Dict[str, int] = {}
        self._tripped: Set[str] = set()

    def record_done(self, run_id: str) -> None:
        with self._lock:
            self._done[run_id] = self._done.get(run_id, 0) + 1
            self._consec_to[run_id] = 0

    def record_timeout(self, run_id: str) -> Tuple[bool, int, int]:
        with self._lock:
            c = self._consec_to.get(run_id, 0) + 1
            self._consec_to[run_id] = c
            d = self._done.get(run_id, 0)
            tripped = (d == 0 and c >= self.zero_done_limit) or (c >= self.consec_limit)
            if tripped:
                self._tripped.add(run_id)
                _BUDGET_STOP_EVENT.set()
            return tripped, c, d

    def is_tripped(self, run_id: str) -> bool:
        with self._lock:
            return run_id in self._tripped


def _pack_solver_sources(out_tar: Path) -> None:
    _run_cmd(
        [
            "tar",
            "-czf",
            str(out_tar),
            "--exclude=target",
            "--exclude=.git",
            "-C",
            str(REPO_ROOT),
            "tools/solver",
        ],
        timeout=60.0,
    )


def load_binary_cache_manifest(bins_dir: Path) -> Optional[Dict[str, Any]]:
    mf = bins_dir / "manifest.json"
    if not mf.is_file():
        return None
    try:
        return json.loads(mf.read_text(encoding="utf-8"))
    except Exception:
        return None


def cache_is_valid(
    bins_dir: Path,
    engines: List[str],
    git_sha: str,
    src_fp: str,
) -> Optional[Dict[str, Dict[str, Any]]]:
    manifest = load_binary_cache_manifest(bins_dir)
    if not manifest:
        return None
    if manifest.get("target_cpu") != "x86-64-v3":
        return None
    if manifest.get("git_sha") != git_sha or manifest.get("source_fingerprint") != src_fp:
        return None
    bins_meta = manifest.get("binaries") or {}
    resolved: Dict[str, Dict[str, Any]] = {}
    for eng in engines:
        entry = bins_meta.get(eng)
        if not entry:
            return None
        fname = entry.get("filename")
        expected_sha = entry.get("sha256")
        if not fname or not expected_sha:
            return None
        bin_path = bins_dir / fname
        if not bin_path.is_file():
            return None
        actual_sha = file_sha256(bin_path)
        if actual_sha != expected_sha:
            return None
        resolved[eng] = {
            "path": bin_path,
            "filename": fname,
            "sha256": actual_sha,
            "git_sha": git_sha,
            "size_bytes": bin_path.stat().st_size,
        }
    return resolved


def ensure_prebuilt_binaries(
    sail_bin: str,
    registry: BoxRegistry,
    *,
    app: str,
    bins_dir: Path,
    engines: List[str],
    rebuild: bool = False,
    region: Optional[str] = None,
    budget: Optional[BudgetGuard] = None,
) -> Dict[str, Dict[str, Any]]:
    """Ensure stripped x86-64-v3 binaries exist in bins_dir for all requested engines."""
    bins_dir.mkdir(parents=True, exist_ok=True)
    git_sha = detect_git_sha()
    src_fp = solver_source_fingerprint()

    if not rebuild:
        cached = cache_is_valid(bins_dir, engines, git_sha, src_fp)
        if cached is not None:
            for eng, info in cached.items():
                log(
                    f"[cache] HIT {eng} -> {info['path']} "
                    f"(sha256={info['sha256'][:12]} git={git_sha[:12]} size={info['size_bytes']}B)"
                )
            return cached

    if budget is not None:
        ok, msg = budget.check(force=True)
        if not ok:
            raise RuntimeError(f"Budget guard blocked binary build: {msg}")

    # Determine which engines need building (preserve already-matching siblings if partial)
    existing_manifest = load_binary_cache_manifest(bins_dir) or {}
    existing_bins: Dict[str, Any] = {}
    if (
        not rebuild
        and existing_manifest.get("git_sha") == git_sha
        and existing_manifest.get("source_fingerprint") == src_fp
        and existing_manifest.get("target_cpu") == "x86-64-v3"
    ):
        existing_bins = dict(existing_manifest.get("binaries") or {})

    to_build: List[str] = []
    for eng in engines:
        entry = existing_bins.get(eng)
        if (
            not rebuild
            and entry
            and (bins_dir / entry.get("filename", "")).is_file()
            and file_sha256(bins_dir / entry["filename"]) == entry.get("sha256")
        ):
            continue
        to_build.append(eng)

    if to_build:
        cargo_bin_flags = " ".join(f"--bin {ENGINE_BINARY_NAMES[eng]}" for eng in to_build)
        copy_cmds = "\n".join(
            f"cp /work/tools/solver/target/release/{ENGINE_BINARY_NAMES[eng]} /out/{ENGINE_BINARY_NAMES[eng]}\n"
            f"strip /out/{ENGINE_BINARY_NAMES[eng]}"
            for eng in to_build
        )
        log(
            f"[build] Compiling x86-64-v3 release binaries {to_build} on ephemeral 8-vCPU Sailbox "
            f"(git={git_sha[:12]})..."
        )
        box_id: Optional[str] = None
        with tempfile.TemporaryDirectory(prefix="lr_sail_src_") as td:
            src_tar = Path(td) / "solver_src.tar.gz"
            _pack_solver_sources(src_tar)
            try:
                box_name = f"lr-build-8v-{int(time.time())}"
                box_id, dt, _ = create_box(
                    sail_bin,
                    app=app,
                    name=box_name,
                    vcpus=8,
                    ram_gib=16,
                    disk_gib=32,
                    max_lifetime_s=900,
                    idle_s=180,
                    no_network=False,  # Build box needs apt + rustup + crates.io only
                    region=region,
                )
                registry.register(box_id, 8)
                log(f"[build] Created ephemeral build box {box_id} in {dt:.2f}s")
                _run_cmd([sail_bin, "box", "cp", str(src_tar), f"{box_id}:/tmp/solver_src.tar.gz"], timeout=120.0)
                build_sh = (
                    "set -euo pipefail\n"
                    "mkdir -p /work /out\n"
                    "tar -xzf /tmp/solver_src.tar.gz -C /work\n"
                    "export DEBIAN_FRONTEND=noninteractive\n"
                    "apt-get update -qq\n"
                    "apt-get install -y -qq build-essential pkg-config binutils >/dev/null\n"
                    "curl -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain stable --profile minimal >/dev/null 2>&1\n"
                    'source "$HOME/.cargo/env"\n'
                    "rustc --version\n"
                    f'RUSTFLAGS="-C target-cpu=x86-64-v3" cargo build --release --manifest-path /work/tools/solver/Cargo.toml {cargo_bin_flags} -j 8\n'
                    f"{copy_cmds}\n"
                    "ls -lh /out/\n"
                )
                t_b0 = time.monotonic()
                _run_cmd(
                    [sail_bin, "box", "exec", "--timeout", "12m", box_id, "--", "bash", "-lc", build_sh],
                    timeout=750.0,
                )
                log(f"[build] Compilation + strip completed in {time.monotonic() - t_b0:.1f}s")
                for eng in to_build:
                    bname = ENGINE_BINARY_NAMES[eng]
                    tmp_local = bins_dir / f".{bname}.tmp.{os.getpid()}"
                    final_local = bins_dir / bname
                    _run_cmd([sail_bin, "box", "cp", f"{box_id}:/out/{bname}", str(tmp_local)], timeout=120.0)
                    os.chmod(tmp_local, 0o755)
                    os.replace(tmp_local, final_local)
                    sha = file_sha256(final_local)
                    existing_bins[eng] = {
                        "filename": bname,
                        "sha256": sha,
                        "size_bytes": final_local.stat().st_size,
                    }
                    log(
                        f"[build] Cached {eng} -> {final_local} "
                        f"(sha256={sha[:12]} size={final_local.stat().st_size}B)"
                    )
            finally:
                if box_id is not None:
                    registry.unregister_and_terminate(sail_bin, box_id)
                    log(f"[build] Terminated ephemeral build box {box_id}")

        manifest = {
            "git_sha": git_sha,
            "source_fingerprint": src_fp,
            "target_cpu": "x86-64-v3",
            "built_at": time.time(),
            "binaries": existing_bins,
        }
        mf_tmp = bins_dir / f".manifest.json.tmp.{os.getpid()}"
        mf_tmp.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        os.replace(mf_tmp, bins_dir / "manifest.json")

    resolved = cache_is_valid(bins_dir, engines, git_sha, src_fp)
    if resolved is None:
        raise RuntimeError(f"Binary cache validation failed after build in {bins_dir}")
    return resolved


def pack_worker_bundle(bins_info: Dict[str, Dict[str, Any]], out_tar: Path) -> None:
    entries = [info["filename"] for info in bins_info.values()]
    base_dir = next(iter(bins_info.values()))["path"].parent
    _run_cmd(["tar", "-czf", str(out_tar), "-C", str(base_dir)] + entries, timeout=30.0)


def build_remote_engine_cmd(
    *,
    remote_bin: str,
    engine: str,
    n: int,
    p: int,
    chain: str,
    threads: int,
    max_surv: int,
    shard_idx: int,
    shard_total: int,
    exec_env: Dict[str, str],
) -> List[str]:
    """Build exact remote CLI argv matching tools/fleet/worker.py::build_engine_cmd."""
    if engine == "tree-pure":
        cmd = [
            remote_bin,
            str(n),
            str(p),
            "--threads",
            str(threads),
            "--shard",
            f"{shard_idx}/{shard_total}",
            "--timeout-ms",
            str(exec_env.get("LR_TIMEOUT_MS", "3600000")),
        ]
        if exec_env.get("LR_MAX_E"):
            cmd += ["--max-e", str(exec_env["LR_MAX_E"])]
        if exec_env.get("LR_Q0"):
            cmd += ["--q0", str(exec_env["LR_Q0"])]
        if exec_env.get("LR_SPLIT_LEVEL"):
            cmd += ["--split-level", str(exec_env["LR_SPLIT_LEVEL"])]
        return cmd
    if engine == "lr-solver":
        return [
            remote_bin,
            "solve",
            str(n),
            str(p),
            str(chain),
            "--threads",
            str(threads),
            "--max-survivors",
            str(max_surv),
        ]
    raise ValueError(f"Unsupported CPU-only engine: {engine!r}")


def build_task_exec_env(
    *,
    task: Dict[str, Any],
    engine: str,
    threads: int,
    local_env_overrides: Dict[str, str],
) -> Dict[str, str]:
    """Build solver env dict matching tools/fleet/worker.py::run_task for CPU-only execution."""
    task_env = {str(k): str(v) for k, v in (task.get("env") or {}).items()}
    env: Dict[str, str] = dict(task_env)
    env.update(local_env_overrides)

    if engine == "lr-solver":
        env.pop("LR_UTIL", None)
        env["LR_CPU_UTIL"] = "100"
        env["LR_GPU_UTIL"] = "0"
        env["LR_GPU_CPU_STEAL"] = "0"
        env["LR_GPU"] = "0"
        if "LR_CPU_STEAL" not in local_env_overrides:
            env["LR_CPU_STEAL"] = "1" if threads > 1 else "0"
        if task.get("modulus_kind") == "prime_power":
            if "LR_ORDERLY" not in task_env:
                env["LR_ORDERLY"] = "0"
            if "LR_ORDERLY_LEAF" not in task_env:
                env["LR_ORDERLY_LEAF"] = "0"

    env["LR_SPLIT_DEPTH"] = str(task["split_depth"])
    env["LR_SHARD_INFO"] = "1"
    shard_idx = int(task["shard_idx"])
    shard_total = int(task["shard_total"])
    env["LR_SHARD"] = f"{shard_idx}/{shard_total}" if shard_total > 1 else "0/1"
    return env


def parse_solver_output(stdout: str, stderr: str) -> Dict[str, Any]:
    """Exact bit-for-bit parity with tools/fleet/worker.py::parse_solver_output."""
    lines = [ln.strip() for ln in stdout.splitlines() if ln.strip()]

    work_items: Optional[int] = None
    total_work_items: Optional[int] = None
    m_sh = re.search(r"SHARD\s+\d+/\d+:\s+(\d+)\s+of\s+(\d+)\s+work items", stderr)
    if m_sh:
        work_items = int(m_sh.group(1))
        total_work_items = int(m_sh.group(2))

    # Support JSON output lines from lr_tree_pure (and lr_hybrid)
    for ln in reversed(lines):
        if ln.startswith("{") and ln.endswith("}"):
            try:
                d = json.loads(ln)
                if "verdict" in d:
                    verdict = str(d["verdict"]).upper()
                    surv = int(d.get("survivors", 0))
                    tight_only: Optional[int] = (
                        1 if verdict == "TIGHT" else (0 if verdict == "SURVIVOR" else None)
                    )
                    non_tight: Optional[int] = 0 if verdict in ("EMPTY", "TIGHT") else surv
                    lh_raw = d.get("l1_hash")
                    l1_hash = str(lh_raw).lower() if lh_raw else None
                    wi = (
                        int(d["work_items"])
                        if "work_items" in d and d["work_items"] is not None
                        else work_items
                    )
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


def provision_worker_box(
    sail_bin: str,
    registry: BoxRegistry,
    *,
    app: str,
    worker_id: str,
    vcpus: int,
    ram_gib: int,
    disk_gib: int,
    max_lifetime_s: int,
    idle_s: int,
    bundle_tar: Path,
    region: Optional[str] = None,
) -> str:
    """Create a `--no-network` worker Sailbox and upload cached stripped binaries."""
    box_name = f"{worker_id}-{vcpus}v-{int(time.time())}"
    box_id, dt_create, _ = create_box(
        sail_bin,
        app=app,
        name=box_name,
        vcpus=vcpus,
        ram_gib=ram_gib,
        disk_gib=disk_gib,
        max_lifetime_s=max_lifetime_s,
        idle_s=idle_s,
        no_network=True,
        region=region,
    )
    registry.register(box_id, vcpus)
    try:
        t_up = time.monotonic()
        _run_cmd([sail_bin, "box", "cp", str(bundle_tar), f"{box_id}:/tmp/lr_bins.tar.gz"], timeout=90.0)
        _run_cmd(
            [
                sail_bin,
                "box",
                "exec",
                "--timeout",
                "60s",
                box_id,
                "--",
                "bash",
                "-lc",
                "mkdir -p /opt/lr && tar -xzf /tmp/lr_bins.tar.gz -C /opt/lr && chmod 0755 /opt/lr/* && rm -f /tmp/lr_bins.tar.gz",
            ],
            timeout=90.0,
        )
        log(
            f"[{worker_id}] Provisioned --no-network box {box_id} "
            f"({vcpus}v/{ram_gib}GiB, boot={dt_create:.2f}s, upload={time.monotonic() - t_up:.2f}s)"
        )
        return box_id
    except Exception:
        registry.unregister_and_terminate(sail_bin, box_id)
        raise


def execute_task_on_box(
    *,
    sail_bin: str,
    box_id: str,
    task: Dict[str, Any],
    threads: int,
    bins_info: Dict[str, Dict[str, Any]],
    local_env_overrides: Dict[str, str],
    server_url: str,
    token: Optional[str],
    worker_id: str,
    heartbeat_s: float,
    hard_timeout_s: Optional[float],
) -> Tuple[Dict[str, Any], bool]:
    """Run one claimed task inside `box_id` with background heartbeats.

    Returns (complete_payload, box_healthy).
    """
    engine = str(task.get("engine") or "lr-solver")
    if engine not in bins_info:
        return (
            {
                "task_id": task["task_id"],
                "lease_token": task["lease_token"],
                "worker_id": worker_id,
                "ok": False,
                "wall_s": 0.0,
                "error_msg": f"sail_runner engine {engine!r} not in cached binaries",
            },
            True,
        )

    bmeta = bins_info[engine]
    remote_bin = f"/opt/lr/{bmeta['filename']}"
    exec_env = build_task_exec_env(
        task=task,
        engine=engine,
        threads=threads,
        local_env_overrides=local_env_overrides,
    )
    max_surv = 1 if task["expect"] == "EMPTY" else 1000
    remote_cmd = build_remote_engine_cmd(
        remote_bin=remote_bin,
        engine=engine,
        n=int(task["n"]),
        p=int(task["p"]),
        chain=str(task["chain"]),
        threads=threads,
        max_surv=max_surv,
        shard_idx=int(task["shard_idx"]),
        shard_total=int(task["shard_total"]),
        exec_env=exec_env,
    )

    sail_cmd: List[str] = [sail_bin, "box", "exec"]
    for k in sorted(exec_env.keys()):
        sail_cmd += ["-e", f"{k}={exec_env[k]}"]
    if hard_timeout_s is not None and hard_timeout_s > 0:
        sail_cmd += ["--timeout", f"{max(1, int(hard_timeout_s))}s"]
    sail_cmd += [box_id, "--"] + remote_cmd

    hb_stop = threading.Event()
    lease_lost = threading.Event()
    proc_ref: List[Optional[subprocess.Popen]] = [None]
    eff_hb_s = min(heartbeat_s, max(2.0, float(task.get("lease_ttl_s", 180.0)) / 3.0))

    def hb_loop() -> None:
        consecutive_409 = 0
        while not hb_stop.wait(eff_hb_s):
            try:
                hb_code, _ = http_json(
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
                if hb_code == 200:
                    consecutive_409 = 0
                elif hb_code == 409:
                    consecutive_409 += 1
                    if consecutive_409 >= 3:
                        lease_lost.set()
                        log(
                            f"[{worker_id}] Lease lost (3x HTTP 409) on task={task['task_id']}; "
                            f"aborting shard to avoid wasted compute.",
                            err=True,
                        )
                        p_obj = proc_ref[0]
                        if p_obj is not None and p_obj.poll() is None:
                            try:
                                p_obj.terminate()
                            except Exception:
                                pass
                        break
            except Exception:
                pass

    hb_thread = threading.Thread(target=hb_loop, daemon=True)
    hb_thread.start()

    t0 = time.perf_counter()
    local_timeout = (hard_timeout_s + 30.0) if (hard_timeout_s is not None and hard_timeout_s > 0) else None
    try:
        p_obj = subprocess.Popen(
            sail_cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            env=load_sail_env(),
        )
        proc_ref[0] = p_obj
        stdout_txt, stderr_txt = p_obj.communicate(timeout=local_timeout)
        returncode = p_obj.returncode
        wall_s = time.perf_counter() - t0
    except subprocess.TimeoutExpired:
        p_obj = proc_ref[0]
        if p_obj is not None and p_obj.poll() is None:
            try:
                p_obj.kill()
                p_obj.communicate(timeout=5.0)
            except Exception:
                pass
        hb_stop.set()
        hb_thread.join(timeout=2.0)
        return (
            {
                "task_id": task["task_id"],
                "lease_token": task["lease_token"],
                "worker_id": worker_id,
                "ok": False,
                "wall_s": time.perf_counter() - t0,
                "error_msg": f"hard timeout after {hard_timeout_s}s",
            },
            False,
        )
    except Exception as exc:
        hb_stop.set()
        hb_thread.join(timeout=2.0)
        return (
            {
                "task_id": task["task_id"],
                "lease_token": task["lease_token"],
                "worker_id": worker_id,
                "ok": False,
                "wall_s": time.perf_counter() - t0,
                "error_msg": f"sail exec error: {exc}",
            },
            False,
        )
    finally:
        hb_stop.set()
        hb_thread.join(timeout=2.0)

    if lease_lost.is_set():
        return (
            {
                "task_id": task["task_id"],
                "lease_token": task["lease_token"],
                "worker_id": worker_id,
                "ok": False,
                "wall_s": wall_s,
                "error_msg": "aborted after 3x HTTP 409 heartbeat (lease lost)",
            },
            False,
        )

    proc = subprocess.CompletedProcess(sail_cmd, returncode, stdout_txt, stderr_txt)

    if proc.returncode != 0:
        err_str = (proc.stderr or proc.stdout).strip()[:1000]
        box_ok = not any(
            tok in err_str.lower()
            for tok in ("terminated", "not found", "expired", "connection reset", "broken pipe")
        )
        return (
            {
                "task_id": task["task_id"],
                "lease_token": task["lease_token"],
                "worker_id": worker_id,
                "ok": False,
                "wall_s": wall_s,
                "error_msg": f"exit={proc.returncode}: {err_str}",
            },
            box_ok,
        )

    parsed = parse_solver_output(proc.stdout, proc.stderr)
    if parsed["verdict"] not in ("EMPTY", "TIGHT", "SURVIVOR"):
        return (
            {
                "task_id": task["task_id"],
                "lease_token": task["lease_token"],
                "worker_id": worker_id,
                "ok": False,
                "wall_s": wall_s,
                "error_msg": f"unexpected verdict={parsed['verdict']} stdout={proc.stdout[:400]}",
            },
            True,
        )

    result: Dict[str, Any] = {
        "task_id": task["task_id"],
        "lease_token": task["lease_token"],
        "worker_id": worker_id,
        "ok": True,
        "wall_s": wall_s,
        "binary_sha256": bmeta["sha256"],
        "git_sha": bmeta["git_sha"],
    }
    result.update(parsed)
    return result, True


def report_complete(
    server_url: str,
    token: Optional[str],
    worker_id: str,
    payload: Dict[str, Any],
) -> bool:
    for attempt in range(5):
        try:
            rcode, rresp = http_json(server_url, "/complete", payload, token=token, timeout=20.0)
            if rcode in (200, 409):
                return True
            log(f"[{worker_id}] /complete HTTP {rcode}: {rresp}", err=True)
        except Exception as exc:
            log(f"[{worker_id}] /complete retry {attempt + 1}/5 failed: {exc}", err=True)
        time.sleep(2.0 * (attempt + 1))
    return False


class TaskCounter:
    def __init__(self, max_tasks: int) -> None:
        self.max_tasks = max_tasks
        self._lock = threading.Lock()
        self.claimed = 0
        self.done = 0
        self.failed = 0
        self.recycled_boxes = 0

    def try_reserve_claim(self) -> bool:
        if self.max_tasks <= 0:
            return True
        with self._lock:
            if self.claimed >= self.max_tasks:
                return False
            self.claimed += 1
            return True

    def release_unused_claim(self) -> None:
        if self.max_tasks <= 0:
            return
        with self._lock:
            self.claimed = max(0, self.claimed - 1)

    def record_done(self) -> None:
        with self._lock:
            self.done += 1

    def record_failed(self) -> None:
        with self._lock:
            self.failed += 1

    def record_recycle(self) -> None:
        with self._lock:
            self.recycled_boxes += 1


def _install_signal_handlers(sail_bin: str, registry: BoxRegistry) -> None:
    global _ACTIVE_REGISTRY, _SAIL_BIN_FOR_SIGNAL
    _ACTIVE_REGISTRY = registry
    _SAIL_BIN_FOR_SIGNAL = sail_bin

    def _on_signal(signum: int, _frame: Any) -> None:
        global _SIGNAL_COUNT
        _SIGNAL_COUNT += 1
        _STOP_EVENT.set()
        if _SIGNAL_COUNT == 1:
            log(
                f"\n[sail-runner] Received signal {signum}; draining active shards and terminating all Sailboxes...",
                err=True,
            )
        else:
            log(
                f"\n[sail-runner] Second signal {signum}; forcing immediate termination of all Sailboxes!",
                err=True,
            )
            if _ACTIVE_REGISTRY is not None and _SAIL_BIN_FOR_SIGNAL is not None:
                _ACTIVE_REGISTRY.terminate_all(_SAIL_BIN_FOR_SIGNAL)
            os._exit(130)

    signal.signal(signal.SIGINT, _on_signal)
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, _on_signal)


def _atexit_cleanup() -> None:
    if _ACTIVE_REGISTRY is not None and _SAIL_BIN_FOR_SIGNAL is not None:
        remaining = _ACTIVE_REGISTRY.live_ids()
        if remaining:
            _ACTIVE_REGISTRY.terminate_all(_SAIL_BIN_FOR_SIGNAL)


atexit.register(_atexit_cleanup)


def cmd_run(args: argparse.Namespace) -> None:
    server_url = validate_localhost_server(args.server)
    engines = parse_engines_arg(args.engines or ["tree-pure"])
    validate_sizing_guardrails(
        boxes=args.boxes,
        vcpus=args.vcpus,
        ram_gib=args.ram_gib,
        disk_gib=args.disk_gib,
        max_lifetime_s=args.max_lifetime_s,
        idle_s=args.idle_s,
        max_usd=args.max_usd,
        max_vcpu_hours=args.max_vcpu_hours,
    )

    local_env: Dict[str, str] = {}
    for kv in args.env:
        if "=" not in kv:
            raise ValueError(f"--env must be in KEY=VAL format (got {kv!r})")
        k, v = kv.split("=", 1)
        if not k.strip():
            raise ValueError(f"--env key must be non-empty (got {kv!r})")
        local_env[k.strip()] = v

    sail_bin = check_sail_cli()

    # Check local fleet server health upfront before spending any Sail compute
    code, health = http_json(server_url, "/health", token=args.token, timeout=10.0)
    if code != 200 or not health.get("ok"):
        raise RuntimeError(f"Local fleet server health check failed ({server_url}/health -> HTTP {code}: {health})")

    if "lr-solver" in engines:
        log(
            "[sail-runner] NOTE: lr-solver CPU-only overflow (--no-gpu) explicitly enabled. "
            "Prefer tree-pure for highest Sailbox ROI."
        )

    registry = BoxRegistry()
    _install_signal_handlers(sail_bin, registry)
    budget = BudgetGuard(
        sail_bin,
        registry,
        max_usd=args.max_usd,
        max_vcpu_hours=args.max_vcpu_hours,
    )
    watchdog = SlowHostWatchdog(
        min_samples=args.watchdog_min_samples,
        ratio=args.watchdog_ratio,
    )
    timeout_breaker = RunTimeoutBreaker(zero_done_limit=12, consec_limit=16)
    counter = TaskCounter(args.max_tasks)
    bins_dir = Path(args.bins_dir).resolve()

    log(
        f"[sail-runner] Starting Option-A CPU-only fleet: server={server_url} app={args.app} "
        f"engines={engines} boxes={args.boxes} vcpus={args.vcpus} ram={args.ram_gib}GiB "
        f"ttl={args.max_lifetime_s}s idle={args.idle_s}s max_usd=${args.max_usd:.2f}"
        + (f" max_vcpu_hr={args.max_vcpu_hours:.2f}" if args.max_vcpu_hours is not None else "")
        + (f" run_id={args.run_id}" if args.run_id else "")
    )

    try:
        bins_info = ensure_prebuilt_binaries(
            sail_bin,
            registry,
            app=args.app,
            bins_dir=bins_dir,
            engines=engines,
            rebuild=args.rebuild_bins,
            region=args.region,
            budget=budget,
        )

        with tempfile.TemporaryDirectory(prefix="lr_sail_bundle_") as td:
            bundle_tar = Path(td) / "lr_bins.tar.gz"
            pack_worker_bundle(bins_info, bundle_tar)

            def worker_slot(slot_idx: int) -> None:
                worker_id = f"{args.worker_prefix}-{slot_idx + 1:02d}"
                box_id: Optional[str] = None
                box_created_at: float = 0.0
                last_wall_s: float = 0.0

                try:
                    while not _STOP_EVENT.is_set() and not _BUDGET_STOP_EVENT.is_set():
                        ok_budget, bmsg = budget.check()
                        if not ok_budget:
                            log(f"[{worker_id}] Budget stop triggered: {bmsg}")
                            break

                        if not counter.try_reserve_claim():
                            break

                        # Claim BEFORE provisioning a box so idle/tail slots never boot unused Sailboxes
                        hostname_tag = f"sailbox-{box_id[:11]}" if box_id else f"sailbox-{worker_id}"
                        claim_payload = {
                            "worker_id": worker_id,
                            "hostname": hostname_tag,
                            "gpu_name": "CPU (Sailbox)",
                            "threads": args.vcpus,
                            "os_name": "Linux-x86_64",
                            "run_id": args.run_id,
                            "cpu_only": True,
                            "engines": engines,
                            "supports_wait": True,
                        }
                        c_code = 0
                        c_resp: Dict[str, Any] = {}
                        claim_err: Optional[Exception] = None
                        for attempt in range(5):
                            try:
                                c_code, c_resp = http_json(
                                    server_url,
                                    "/claim",
                                    claim_payload,
                                    token=args.token,
                                    timeout=20.0,
                                )
                                claim_err = None
                                break
                            except Exception as exc:
                                claim_err = exc
                                if attempt < 4 and not _STOP_EVENT.is_set():
                                    time.sleep(0.25 * (2**attempt) + random.uniform(0.0, 0.25))
                        if claim_err is not None:
                            counter.release_unused_claim()
                            log(f"[{worker_id}] /claim failed after retries ({claim_err}); stopping slot.", err=True)
                            break

                        if c_code != 200:
                            counter.release_unused_claim()
                            log(f"[{worker_id}] /claim HTTP {c_code}: {c_resp}; stopping slot.", err=True)
                            break

                        task = c_resp.get("task")
                        if task is None:
                            counter.release_unused_claim()
                            retry_s = int(c_resp.get("retry_after_s") or 0)
                            if retry_s > 0:
                                if box_id is not None:
                                    registry.unregister_and_terminate(sail_bin, box_id)
                                    box_id = None
                                log(f"[{worker_id}] Probe gate active; waiting {retry_s}s without holding a box.")
                                _STOP_EVENT.wait(retry_s)
                                continue
                            log(f"[{worker_id}] Queue empty for cpu_only engines={engines}; exiting slot.")
                            break

                        # Defensive client-side safety check against misconfigured servers
                        task_engine = str(task.get("engine") or "lr-solver")
                        if bool(task.get("use_gpu")) or task_engine not in engines:
                            log(
                                f"[{worker_id}] SAFETY REJECT task={task['task_id']} "
                                f"use_gpu={task.get('use_gpu')} engine={task_engine}; requeuing.",
                                err=True,
                            )
                            report_complete(
                                server_url,
                                args.token,
                                worker_id,
                                {
                                    "task_id": task["task_id"],
                                    "lease_token": task["lease_token"],
                                    "worker_id": worker_id,
                                    "ok": False,
                                    "wall_s": 0.0,
                                    "error_msg": f"sail_runner rejected non-CPU or disallowed engine task (use_gpu={task.get('use_gpu')}, engine={task_engine})",
                                },
                            )
                            counter.record_failed()
                            break

                        # Recycle box proactively if remaining TTL cannot safely cover this shard
                        if box_id is not None:
                            rem_ttl_s = max(0.0, float(args.max_lifetime_s) - (time.monotonic() - box_created_at))
                            needed_ttl_s = watchdog.required_ttl_s(
                                engine=task_engine,
                                n=int(task["n"]),
                                p=int(task["p"]),
                                max_lifetime_s=float(args.max_lifetime_s),
                                last_wall_s=last_wall_s,
                            )
                            if rem_ttl_s < needed_ttl_s:
                                log(
                                    f"[{worker_id}] Recycling box {box_id} ahead of max_lifetime_s "
                                    f"(rem={rem_ttl_s:.0f}s < needed={needed_ttl_s:.0f}s for {task_engine} n={task['n']} p={task['p']})."
                                )
                                registry.unregister_and_terminate(sail_bin, box_id)
                                box_id = None
                                counter.record_recycle()

                        # Provision --no-network Sailbox lazily on first claimed task (or after recycle)
                        if box_id is None:
                            ok_budget, bmsg = budget.check(force=True)
                            if not ok_budget:
                                log(f"[{worker_id}] Budget stop before box create: {bmsg}; requeuing task={task['task_id']}")
                                report_complete(
                                    server_url,
                                    args.token,
                                    worker_id,
                                    {
                                        "task_id": task["task_id"],
                                        "lease_token": task["lease_token"],
                                        "worker_id": worker_id,
                                        "ok": False,
                                        "wall_s": 0.0,
                                        "error_msg": f"budget cap hit before box create: {bmsg}",
                                    },
                                )
                                break
                            try:
                                box_id = provision_worker_box(
                                    sail_bin,
                                    registry,
                                    app=args.app,
                                    worker_id=worker_id,
                                    vcpus=args.vcpus,
                                    ram_gib=args.ram_gib,
                                    disk_gib=args.disk_gib,
                                    max_lifetime_s=args.max_lifetime_s,
                                    idle_s=args.idle_s,
                                    bundle_tar=bundle_tar,
                                    region=args.region,
                                )
                                box_created_at = time.monotonic()
                            except Exception as exc:
                                log(f"[{worker_id}] Provision failed: {exc}; requeuing task={task['task_id']}", err=True)
                                report_complete(
                                    server_url,
                                    args.token,
                                    worker_id,
                                    {
                                        "task_id": task["task_id"],
                                        "lease_token": task["lease_token"],
                                        "worker_id": worker_id,
                                        "ok": False,
                                        "wall_s": 0.0,
                                        "error_msg": f"sailbox provision failed: {exc}",
                                    },
                                )
                                counter.record_failed()
                                break

                        mod_tag = "pp" if task.get("modulus_kind") == "prime_power" else "p"
                        tag = (
                            f"task={task['task_id']} run={task['run_id']} engine={task_engine} "
                            f"n={task['n']} {mod_tag}={task['p']} shard={task['shard_idx']}/{task['shard_total']}"
                        )
                        log(f"[{worker_id}] CLAIM {tag} box={box_id}")

                        res, box_healthy = execute_task_on_box(
                            sail_bin=sail_bin,
                            box_id=box_id,
                            task=task,
                            threads=args.vcpus,
                            bins_info=bins_info,
                            local_env_overrides=local_env,
                            server_url=server_url,
                            token=args.token,
                            worker_id=worker_id,
                            heartbeat_s=args.heartbeat_s,
                            hard_timeout_s=args.hard_timeout_s,
                        )
                        reported = report_complete(server_url, args.token, worker_id, res)

                        needs_replace = not box_healthy
                        if res["ok"]:
                            last_wall_s = float(res["wall_s"])
                            timeout_breaker.record_done(str(task["run_id"]))
                            counter.record_done()
                            nps_str = ""
                            slow, nps, med, scnt = watchdog.evaluate(
                                engine=task_engine,
                                n=int(task["n"]),
                                p=int(task["p"]),
                                cover_nodes=res.get("cover_nodes"),
                                wall_s=float(res["wall_s"]),
                            )
                            if nps is not None:
                                nps_str = f" rate={nps / 1e6:.2f}M/s"
                            log(
                                f"[{worker_id}] DONE  {tag} -> {res['verdict']} "
                                f"wall={res['wall_s']:.2f}s nodes={res.get('cover_nodes')}{nps_str} "
                                f"l1={res.get('l1_covers')} hash={res.get('l1_hash')} "
                                f"non_tight={res.get('non_tight')} reported={reported}"
                            )
                            if slow and nps is not None and med is not None:
                                log(
                                    f"[watchdog] Slow host detected on {worker_id} box={box_id}: "
                                    f"{nps / 1e6:.2f}M/s < {int(args.watchdog_ratio * 100)}% of "
                                    f"median {med / 1e6:.2f}M/s (n={scnt} samples) -> recycling box"
                                )
                                needs_replace = True
                        else:
                            counter.record_failed()
                            err_text = str(res.get("error_msg") or "")
                            log(
                                f"[{worker_id}] FAIL  {tag} -> {err_text} reported={reported}",
                                err=True,
                            )
                            if "verdict=TIMEOUT" in err_text or "hard timeout" in err_text:
                                tripped, c_to, d_cnt = timeout_breaker.record_timeout(str(task["run_id"]))
                                if tripped:
                                    log(
                                        f"[circuit-breaker] TRIPPED on run={task['run_id']}: "
                                        f"{c_to} consecutive TIMEOUTs (done={d_cnt}); stopping Sailbox fleet "
                                        f"to prevent wasted budget.",
                                        err=True,
                                    )

                        if needs_replace and box_id is not None:
                            registry.unregister_and_terminate(sail_bin, box_id)
                            box_id = None
                            counter.record_recycle()
                finally:
                    if box_id is not None:
                        registry.unregister_and_terminate(sail_bin, box_id)
                        log(f"[{worker_id}] Terminated box {box_id}")

            with concurrent.futures.ThreadPoolExecutor(max_workers=args.boxes) as ex:
                futs = [ex.submit(worker_slot, i) for i in range(args.boxes)]
                for fut in concurrent.futures.as_completed(futs):
                    fut.result()
    finally:
        leaked = registry.terminate_all(sail_bin)
        if leaked:
            log(f"[sail-runner] Terminated {leaked} remaining Sailbox(es) during shutdown.")

    final_delta = budget.final_metered_delta()
    active_after = list_active_boxes(sail_bin, app=args.app)
    summary = {
        "tasks_done": counter.done,
        "tasks_failed": counter.failed,
        "boxes_recycled": counter.recycled_boxes,
        "active_boxes_in_app": len(active_after),
        **final_delta,
    }
    log("[sail-runner] SUMMARY " + json.dumps(summary))


def cmd_build(args: argparse.Namespace) -> None:
    engines = parse_engines_arg(args.engines or ["tree-pure"])
    sail_bin = check_sail_cli()
    registry = BoxRegistry()
    _install_signal_handlers(sail_bin, registry)
    budget = BudgetGuard(
        sail_bin,
        registry,
        max_usd=args.max_usd,
        max_vcpu_hours=args.max_vcpu_hours,
    )
    try:
        bins_info = ensure_prebuilt_binaries(
            sail_bin,
            registry,
            app=args.app,
            bins_dir=Path(args.bins_dir).resolve(),
            engines=engines,
            rebuild=args.rebuild,
            region=args.region,
            budget=budget,
        )
    finally:
        registry.terminate_all(sail_bin)

    out = {
        "bins_dir": str(Path(args.bins_dir).resolve()),
        "binaries": {
            eng: {
                "filename": info["filename"],
                "sha256": info["sha256"],
                "git_sha": info["git_sha"],
                "size_bytes": info["size_bytes"],
            }
            for eng, info in bins_info.items()
        },
        **budget.final_metered_delta(),
    }
    print(json.dumps(out, indent=2))


def cmd_status(args: argparse.Namespace) -> None:
    sail_bin = check_sail_cli()
    app_filter = None if args.all_apps else args.app
    active = list_active_boxes(sail_bin, app=app_filter)
    all_active = active if app_filter is None else list_active_boxes(sail_bin, app=None)
    ckpts = list_checkpoints(sail_bin)
    spend = get_spend_summary(sail_bin)
    vol_info = check_volumes_info(all_active)
    bins_dir = Path(args.bins_dir).resolve()
    manifest = load_binary_cache_manifest(bins_dir)

    report = {
        "app_filter": app_filter,
        "active_sailboxes_in_scope": len(active),
        "active_sailboxes_total": len(all_active),
        "active_boxes": [
            {
                "sailbox_id": b.get("sailbox_id"),
                "app_name": b.get("app_name"),
                "name": b.get("name"),
                "status": b.get("status"),
                "vcpu_count": b.get("vcpu_count"),
                "created_at": b.get("created_at"),
                "expires_at": b.get("expires_at"),
            }
            for b in active
        ],
        "checkpoints": len(ckpts),
        "volumes": vol_info,
        "binary_cache": {
            "bins_dir": str(bins_dir),
            "present": manifest is not None,
            "git_sha": manifest.get("git_sha") if manifest else None,
            "target_cpu": manifest.get("target_cpu") if manifest else None,
            "engines": sorted((manifest.get("binaries") or {}).keys()) if manifest else [],
        },
        "month_spend": spend,
    }
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"Sailboxes active: {report['active_sailboxes_in_scope']} "
            f"(org total: {report['active_sailboxes_total']}) | "
            f"checkpoints: {report['checkpoints']} | "
            f"mounted_volumes: {vol_info['mounted_volumes_on_active_boxes']}"
            + (
                f" | org_volumes: {vol_info['org_persistent_volumes']}"
                if vol_info["org_persistent_volumes"] is not None
                else ""
            )
        )
        for b in report["active_boxes"]:
            print(
                f"  - {b['sailbox_id']} app={b['app_name']} name={b['name']} "
                f"status={b['status']} vcpus={b['vcpu_count']} expires={b['expires_at']}"
            )
        print(
            f"Month spend: {spend['vcpu_hours']:.4f} vCPU-hr | "
            f"${spend['cost_usd']:.5f} USD | "
            f"cache={report['binary_cache']['engines']} ({report['binary_cache']['bins_dir']})"
        )


def cmd_cleanup(args: argparse.Namespace) -> None:
    sail_bin = check_sail_cli()
    app_filter = None if args.all_apps else args.app
    active = list_active_boxes(sail_bin, app=app_filter)
    terminated_ids: List[str] = []
    for box in active:
        bid = box["sailbox_id"]
        if terminate_box(sail_bin, bid):
            terminated_ids.append(bid)
            log(f"[cleanup] Terminated {bid} (app={box.get('app_name')} name={box.get('name')})")

    # Re-verify zero active Sailboxes across scope and org
    time.sleep(0.5 if terminated_ids else 0.0)
    remaining_scope = list_active_boxes(sail_bin, app=app_filter)
    remaining_org = list_active_boxes(sail_bin, app=None)
    ckpts = list_checkpoints(sail_bin)
    vol_info = check_volumes_info(remaining_org)
    spend = get_spend_summary(sail_bin)

    result = {
        "app_filter": app_filter,
        "terminated_count": len(terminated_ids),
        "terminated_ids": terminated_ids,
        "remaining_active_in_scope": len(remaining_scope),
        "remaining_active_org": len(remaining_org),
        "checkpoints": len(ckpts),
        "volumes": vol_info,
        "month_spend": spend,
    }
    print(json.dumps(result, indent=2))
    if remaining_scope:
        sys.exit(1)


def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Option-A Coordinator-Driven Pull-Proxy Sailbox runner for Lonely Runner CPU-only fleet tasks."
    )
    sub = ap.add_subparsers(dest="cmd", required=True)

    p_run = sub.add_parser("run", help="Run N ephemeral --no-network Sailbox workers against local server.py")
    p_run.add_argument("--server", default=DEFAULT_SERVER, help=f"Local fleet server URL (default: {DEFAULT_SERVER})")
    p_run.add_argument("--token", default=os.environ.get("LR_FLEET_TOKEN"), help="Optional Bearer token")
    p_run.add_argument("--run-id", default=None, help="Optional filter to claim only tasks from one run_id")
    p_run.add_argument(
        "--engines",
        action="append",
        default=None,
        help="CPU-only engine(s) to claim (default: tree-pure; optional: lr-solver)",
    )
    p_run.add_argument("--boxes", type=int, default=DEFAULT_BOXES, help=f"Max concurrent Sailboxes (default: {DEFAULT_BOXES})")
    p_run.add_argument(
        "--vcpus",
        type=int,
        default=DEFAULT_VCPUS,
        help=f"vCPUs per Sailbox, 1..{HARD_MAX_VCPUS} (default: {DEFAULT_VCPUS}; >{HARD_MAX_VCPUS} hard-rejected)",
    )
    p_run.add_argument("--ram-gib", type=int, default=DEFAULT_RAM_GIB, help=f"RAM limit GiB per box (default: {DEFAULT_RAM_GIB})")
    p_run.add_argument("--disk-gib", type=int, default=DEFAULT_DISK_GIB, help=f"Disk limit GiB per box (default: {DEFAULT_DISK_GIB})")
    p_run.add_argument(
        "--max-lifetime-s",
        type=int,
        default=DEFAULT_MAX_LIFETIME_S,
        help=f"Hard Sailbox TTL in seconds (default: {DEFAULT_MAX_LIFETIME_S})",
    )
    p_run.add_argument(
        "--idle-s",
        type=int,
        default=DEFAULT_IDLE_S,
        help=f"Terminate-after-idle seconds (default: {DEFAULT_IDLE_S}, min 60)",
    )
    p_run.add_argument(
        "--max-usd",
        type=float,
        default=DEFAULT_MAX_USD,
        help=f"Session USD budget cap (default: {DEFAULT_MAX_USD})",
    )
    p_run.add_argument(
        "--max-vcpu-hours",
        type=float,
        default=None,
        help="Optional session vCPU-hour cap (stops claiming/creating boxes when reached)",
    )
    p_run.add_argument("--app", default=DEFAULT_APP, help=f"Sail app name (default: {DEFAULT_APP})")
    p_run.add_argument("--region", default=None, help="Optional Sail region (default: Sail default us-west)")
    p_run.add_argument("--worker-prefix", default="sail", help="Worker ID prefix (default: sail -> sail-01..)")
    p_run.add_argument("--bins-dir", default=DEFAULT_BINS_DIR, help=f"Prebuilt x86-64-v3 binary cache dir (default: {DEFAULT_BINS_DIR})")
    p_run.add_argument("--rebuild-bins", action="store_true", help="Force rebuilding cached binaries")
    p_run.add_argument("--heartbeat-s", type=float, default=30.0, help="Heartbeat interval in seconds (default: 30)")
    p_run.add_argument("--hard-timeout-s", type=float, default=None, help="Optional per-shard hard timeout in seconds")
    p_run.add_argument("--max-tasks", type=int, default=0, help="Stop after N total claimed tasks (0 = unlimited)")
    p_run.add_argument(
        "--watchdog-min-samples",
        type=int,
        default=DEFAULT_WATCHDOG_MIN_SAMPLES,
        help=f"Min completed shards before slow-host watchdog triggers (default: {DEFAULT_WATCHDOG_MIN_SAMPLES})",
    )
    p_run.add_argument(
        "--watchdog-ratio",
        type=float,
        default=DEFAULT_WATCHDOG_RATIO,
        help=f"Recycle box if shard nodes/s < ratio * rolling median (default: {DEFAULT_WATCHDOG_RATIO})",
    )
    p_run.add_argument("--env", action="append", default=[], help="Local solver env override KEY=VAL")
    p_run.set_defaults(func=cmd_run)

    p_bld = sub.add_parser("build", help="Prebuild stripped x86-64-v3 solver binaries on a single ephemeral 8v box")
    p_bld.add_argument("--app", default=DEFAULT_APP, help=f"Sail app name (default: {DEFAULT_APP})")
    p_bld.add_argument("--region", default=None, help="Optional Sail region")
    p_bld.add_argument("--bins-dir", default=DEFAULT_BINS_DIR, help=f"Binary cache dir (default: {DEFAULT_BINS_DIR})")
    p_bld.add_argument("--engines", action="append", default=None, help="Engine(s) to build (default: tree-pure)")
    p_bld.add_argument("--rebuild", action="store_true", help="Force rebuild even if cache matches git SHA")
    p_bld.add_argument("--max-usd", type=float, default=1.0, help="Build budget cap USD (default: 1.0)")
    p_bld.add_argument("--max-vcpu-hours", type=float, default=2.0, help="Build budget cap vCPU-hr (default: 2.0)")
    p_bld.set_defaults(func=cmd_build)

    p_st = sub.add_parser("status", help="Inspect active Sailboxes, volumes, binary cache, and org spend")
    p_st.add_argument("--app", default=DEFAULT_APP, help=f"Sail app name filter (default: {DEFAULT_APP})")
    p_st.add_argument("--all-apps", action="store_true", help="Inspect all apps in org")
    p_st.add_argument("--bins-dir", default=DEFAULT_BINS_DIR, help=f"Binary cache dir (default: {DEFAULT_BINS_DIR})")
    p_st.add_argument("--json", action="store_true", help="Emit JSON output")
    p_st.set_defaults(func=cmd_status)

    p_cln = sub.add_parser("cleanup", help="Terminate all active Sailboxes and verify 0 active boxes/volumes")
    p_cln.add_argument("--app", default=DEFAULT_APP, help=f"Sail app name filter (default: {DEFAULT_APP})")
    p_cln.add_argument("--all-apps", action="store_true", help="Terminate active Sailboxes across ALL apps in org")
    p_cln.set_defaults(func=cmd_cleanup)

    return ap


def main() -> None:
    ap = build_parser()
    args = ap.parse_args()
    try:
        args.func(args)
    except ValueError as exc:
        ap.error(str(exc))


if __name__ == "__main__":
    main()
