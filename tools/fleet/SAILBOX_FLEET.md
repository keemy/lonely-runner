# Sail Research Sailbox Fleet Runbook (Option A: Coordinator-Driven Pull-Proxy)

Operational guide for running CPU-only Lonely Runner fleet shards (`tree-pure` default, optional `lr-solver --no-gpu` overflow) on ephemeral `--no-network` **Sail Research Sailboxes** via [`tools/fleet/sail_runner.py`](sail_runner.py) and [`tools/fleet/server.py`](server.py).

## 1. Architecture Overview (Option A)

```text
coordinator (tools/fleet/server.py on 127.0.0.1:8765 + fleet.db)
        │  localhost HTTP only: /claim (cpu_only=True, engines=[...]), /heartbeat, /complete
        ▼
tools/fleet/sail_runner.py (N concurrent worker slots on coordinator)
        │  outbound HTTPS via `sail` CLI (~/.sail or ~/.sail_env auth ONLY)
        ▼
N × Ephemeral 8-vCPU Sailboxes (--no-network, amd64, x86-64-v3 binary in /opt/lr/)
        │  `sail box exec` streams stdout JSON -> parsed locally -> POST /complete
```

**Why Option A is the default:**
- **Zero open inbound ports**, zero tunnels, zero fleet tokens or SSH keys inside cloud VMs.
- **Every worker Sailbox runs with `--no-network`** (completely isolated; `sail box exec` and `sail box cp` run over Sail's control plane).
- **100% backwards-compatible `server.py`:** `/claim` accepts optional `cpu_only` (`AND use_gpu = 0`) and `engines` (`AND engine IN (...)`); existing Windows GPU workers (`cafe-1`, `cafe-2`, `office-1`) are completely unaffected.
- **Lazy box provisioning:** each slot claims a shard before booting a Sailbox, so empty queues or 1-shard tails never boot idle boxes.

---

## 2. Prerequisites & Auth Hygiene

1. Install the `sail` CLI (`~/.sail/bin/sail` or on `PATH`).
2. Authenticate locally via `sail auth login` (writes `~/.sail/auth.toml`) or place `SAIL_*` exports in `~/.sail_env` (`chmod 600`).
3. **Never** commit, echo, or log API keys, tokens, personal home paths, machine hostnames, or private/Tailscale IPs.
4. Ensure local `tools/fleet/server.py` is running (e.g. `http://127.0.0.1:8765`). `sail_runner.py` hard-rejects non-localhost `--server` URLs.

---

## 3. Common Operations

### 3.1 Prebuild / Refresh Cached `x86-64-v3` Binaries (Optional)
`sail_runner.py run` auto-builds on cache miss, or you can prebuild explicitly into `/tmp/lr_sail_bins/`:

```bash
# Default: lr_tree_pure only (stripped x86-64-v3 release binary)
python3 tools/fleet/sail_runner.py build --engines tree-pure

# Include lr-solver for optional CPU-only overflow
python3 tools/fleet/sail_runner.py build --engines tree-pure,lr-solver
```

- Compiles once on a single ephemeral `8`-vCPU Sailbox (`~1–2 min`, `~$0.004`), strips the binary, pulls it to `/tmp/lr_sail_bins/`, records `sha256` + `git_sha` + source fingerprint in `manifest.json`, and terminates the build box in `try/finally`.
- Subsequent runs hit the local cache and upload via `sail box cp` (`~1.5s`) directly into each `--no-network` worker Sailbox.

### 3.2 Burst `lr_tree_pure` Shards (Recommended Default)

```bash
# Burst 8 x 8-vCPU --no-network Sailboxes on a specific tree-pure run
python3 tools/fleet/sail_runner.py run \
  --server http://127.0.0.1:8765 \
  --run-id <run_id> \
  --engines tree-pure \
  --boxes 8 \
  --vcpus 8 \
  --ram-gib 16 \
  --max-lifetime-s 3600 \
  --idle-s 120 \
  --max-usd 10.0
```

- For heavy multi-GB-RSS `2q` cherries (e.g. `k=19 p=53`, `~6.8 GiB` RSS), `--vcpus 16 --ram-gib 16` can reduce RAM-second cost by ~30%.
- Use `--max-vcpu-hours <H>` in addition to `--max-usd` for strict compute caps.

### 3.3 Optional `lr-solver --no-gpu` Overflow (Credit Burn Only)

`lr-solver --no-gpu` is `3.5x–5.5x` less cost-efficient per node than Spot GPUs, so `sail_runner.py` never claims `lr-solver` tasks unless explicitly requested (and still enforces `cpu_only=True` / `use_gpu=0` and `LR_GPU=0`):

```bash
python3 tools/fleet/sail_runner.py run \
  --server http://127.0.0.1:8765 \
  --run-id <cpu_only_run_id> \
  --engines lr-solver \
  --boxes 8 \
  --vcpus 8 \
  --max-usd 5.0 \
  --env LR_DEFER_UP=1 \
  --env LR_WGAIN_FAST_EXIT=1 \
  --env LR_WGAIN_STEP=7 \
  --env LR_WGAIN_MIN_REM=3
```

### 3.4 Status & Cleanup Verification

```bash
# Check active Sailboxes, checkpoints, volumes, binary cache, and month spend
python3 tools/fleet/sail_runner.py status --all-apps --json

# Terminate any leftover Sailboxes and verify 0 active boxes / 0 volumes
python3 tools/fleet/sail_runner.py cleanup --all-apps
```

---

## 4. Mandatory Safety Checklist & Guardrails

Verify every item before and after any burst run:

- [ ] **Box sizing (`<= 32` vCPUs):** `--vcpus > 32` is hard-rejected to prevent the `64`-vCPU KVM steal trap (`40–53%` steal). Prefer `N × 8` vCPUs (`16 GiB` RAM limit).
- [ ] **Network isolation:** Every worker Sailbox is created with `--no-network`. Only the ephemeral build box uses outbound network (to install Rust/build tools) and terminates immediately after copying out the stripped binary.
- [ ] **Zero persistent volumes:** `sail_runner.py` never creates or mounts persistent Sail Volumes (`0` ongoing storage billing).
- [ ] **Triple teardown protection:**
  1. `SIGINT`/`SIGTERM` + `atexit` + `try/finally` explicitly calls `sail box terminate <id>` on every spawned box.
  2. `--max-lifetime-seconds` (default `3600`) caps total wall-clock box lifetime even if the coordinator sleeps or crashes.
  3. `--terminate-after-idle-seconds` (default `120`, min `60`) kills idle boxes automatically.
- [ ] **Budget stop:** Stops claiming new shards and terminates boxes once `--max-usd` (default `$10.00`) or `--max-vcpu-hours` is reached, or when `/claim` returns `{"task": null}`.
- [ ] **Slow-host watchdog:** Tracks rolling median `nodes/s` per `(engine, n, p)`. Once `>= 3` shards complete, any box dropping `< 60%` of the rolling median is terminated and replaced cleanly after its current shard.
- [ ] **Post-run audit:** Run `python3 tools/fleet/sail_runner.py status --all-apps --json` and confirm `active_sailboxes_total == 0`, `checkpoints == 0`, and `mounted_volumes_on_active_boxes == 0`.
