#!/usr/bin/env python3
"""
Workstream 2b (`fast-lp-dual`): Verification, Math Audit, Parity & Paired Benchmark Suite.

Modes:
  --mode math      : Independently verify every elementary soundness lemma (exact-integer
                     quantization, IEEE-754 f64 safe-rounding margin, exact packing prune S > T_r,
                     exact node filter, exact pairwise overlap compatibility, (LB*-1)-core peeling,
                     and incremental Prim maxST(K) Hunter spanning-tree inequality) across 2,000
                     randomized + adversarial set-cover instances (including true cover witnesses).
  --mode parity    : Verify 100% identical status, l1_covers, and canonical sorted survivor sets
                     on full k=13..14 primes and k=18..21 shards against O4 baseline.
                     Pass --proto to also test LR_DUALINH_IPM / LR_FAST_OVL prototype modes.
  --mode baselines : Reproduce paired 6-heavy-seed wall-clock baselines (O4+DI10, O4+WG4_r8,
                     bare LR_GPU=1, Metal GPU12) on k=20 (p=757, 1031) and k=21 (p=859, 1193).
  --mode paired    : Interleaved paired A/B wall-clock benchmark of fast-lp-dual prototype configs
                     (DI9_IPM, Auto_LP, Auto_CLQ, SIMD_Active) vs O4+DI10, O4+WG4_r8, and Metal GPU12.
"""

import argparse
import itertools
import math
import os
import random
import re
import subprocess
import sys
import tempfile

BIN = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                   "tools", "solver", "target", "release", "lr-solver")

# 6 heavy seeds per prime (depth D=9, nonzero, o3cut=0), ordered by DI10 weight/cost.
HEAVY_SEEDS = {
    (19, 757,  "2,2,5,7"):   [67, 61, 49, 64, 70, 51],
    (19, 1031, "2,2,2,2,2"): [94, 18, 27, 12, 95, 79],
    (20, 859,  "3,7,7"):     [13, 27, 12, 66, 46, 39],
    (20, 1193, "2,2,2,2,2"): [70, 53, 40, 46, 47, 12],
}

QUANT_Q = 1 << 20  # 1,048,576


# ---------------------------------------------------------------------------
# 1. Standalone Elementary Soundness Verifier (--mode math)
# ---------------------------------------------------------------------------

def exact_prim_mst(nodes, W):
    """Exact Prim maximum spanning tree weight on subset `nodes`."""
    q = len(nodes)
    if q <= 1:
        return 0
    in_tree = [False] * q
    best = [0] * q
    in_tree[0] = True
    u0 = nodes[0]
    for i in range(1, q):
        best[i] = W[u0][nodes[i]]
    total = 0
    for _ in range(1, q):
        pick = -1
        bw = -1
        for i in range(1, q):
            if not in_tree[i] and best[i] > bw:
                bw = best[i]
                pick = i
        in_tree[pick] = True
        total += bw
        up = nodes[pick]
        for i in range(1, q):
            if not in_tree[i]:
                w = W[up][nodes[i]]
                if w > best[i]:
                    best[i] = w
    return total


def run_math_audit():
    rng = random.Random(20261208)

    # A. Verify IEEE-754 f64 safe-rounding dual feasibility margin bound:
    #    For any Y_t in [0, 2^20], nu <= 640, M = max_v L_v >= 1:
    #    y_t = float(Y_t) / (float(M) * (1.0 + 1e-12))
    #    sum_{t in A_v} y_t < 1.0 strictly in IEEE-754 f64!
    max_f64_load = 0.0
    for trial in range(1000):
        nu = rng.randint(10, 640)
        Y = [rng.randint(0, QUANT_Q) for _ in range(nu)]
        if sum(Y) == 0:
            Y[0] = 1
        # Worst-case load = sum of ALL Y_t (M = sum(Y))
        M = sum(Y)
        inv_denom = 1.0 / (float(M) * (1.0 + 1e-12))
        s = 0.0
        for yv in Y:
            s += float(yv) * inv_denom
        assert s < 1.0, f"IEEE-754 safe-rounding violated: {s} >= 1.0"
        if s > max_f64_load:
            max_f64_load = s
    # Analytic bound check: (1 + 643 * 2^-53) / (1 + 1e-12) < 1 - 9e-13
    u = 2.0 ** -53
    analytic_ub = (1.0 + 643.0 * u) / (1.0 + 1e-12)
    assert analytic_ub < 1.0 - 9e-13
    print(f"[PASS] Safe-rounding IEEE-754 f64 dual feasibility (1000 trials, nu<=640): "
          f"max_f64_load={max_f64_load:.16f} < 1.0 (analytic UB={analytic_ub:.16f})")

    # B. Verify exact-integer Theorems 1 & 2 on 2,000 random coverable instances:
    #    Every planted cover C of size <= r MUST survive:
    #      1) Exact integer packing bound S <= T_r(V) and LB* <= |C|
    #      2) Exact integer node filter: every u in C satisfies L_u + T_{r-1}(V\{u}) >= S
    #      3) Exact integer pair compatibility: every {u,v} in C satisfies
    #         S + W_{uv} <= L_u + L_v + T_{r-2}(V_0\{u,v})
    #      4) Exact (LB*-1)-core peeling: every u in C stays in the (LB*-1)-core
    #      5) Exact Hunter spanning-tree inequality: S + maxST(C) <= sum_{u in C} L_u,
    #         AND for every proper subset K subset C: S + maxST(K) <= sum_{u in K} L_u + T_{r-|K|}(C\K)
    checked_covers = 0
    checked_subsets = 0
    for trial in range(2000):
        nu = rng.randint(8, 30)
        nv = rng.randint(6, 18)
        r = rng.randint(2, min(6, nv))
        c_size = rng.randint(2, r)
        # Plant a guaranteed cover C of size c_size
        C = sorted(rng.sample(range(nv), c_size))
        sets = [set() for _ in range(nv)]
        for t in range(nu):
            # Assign t to at least 1 member of C, plus random extra coverers
            must = rng.choice(C)
            sets[must].add(t)
            for v in range(nv):
                if rng.random() < 0.28:
                    sets[v].add(t)
        # Arbitrary non-negative "untrusted oracle" float dual -> quantized to exact integer Y
        raw_y = [max(0.0, rng.gauss(0.1, 0.25)) if rng.random() > 0.1 else -1.0 for _ in range(nu)]
        if max(raw_y) <= 0.0:
            raw_y[0] = 1.0
        scale = QUANT_Q / max(raw_y)
        Y = [int(math.floor(max(0.0, y) * scale)) for y in raw_y]
        S = sum(Y)
        if S == 0:
            continue

        L = [sum(Y[t] for t in sets[v]) for v in range(nv)]
        order = sorted(range(nv), key=lambda v: (-L[v], v))
        L_sorted = [L[v] for v in order]

        # 1) Exact packing bound & LB*
        T_r = sum(L_sorted[:r])
        assert S <= T_r, f"Trial {trial}: planted cover violated S <= T_r ({S} > {T_r})"
        pfx = 0
        lb = nv + 1
        for k, lv in enumerate(L_sorted, 1):
            pfx += lv
            if pfx >= S:
                lb = k
                break
        assert lb <= c_size <= r, f"Trial {trial}: LB*={lb} > |C|={c_size}"

        # 2) Node filter
        V0 = []
        for idx, v in enumerate(order):
            others = [L[w] for w in order if w != v]
            tr1 = sum(others[:r - 1])
            if L[v] + tr1 >= S:
                V0.append(v)
        for u in C:
            assert u in V0, f"Trial {trial}: planted cover member {u} eliminated by node filter!"

        # 3) Pair compatibility graph G = (V0, E)
        W = [[0] * nv for _ in range(nv)]
        for i in range(nv):
            for j in range(i + 1, nv):
                w = sum(Y[t] for t in (sets[i] & sets[j]))
                W[i][j] = W[j][i] = w

        adj = {v: set() for v in V0}
        for i in range(len(V0)):
            u = V0[i]
            for j in range(i + 1, len(V0)):
                v = V0[j]
                others = sorted((L[w] for w in V0 if w != u and w != v), reverse=True)
                tr2 = sum(others[:r - 2])
                if S + W[u][v] <= L[u] + L[v] + tr2:
                    adj[u].add(v)
                    adj[v].add(u)
        for u, v in itertools.combinations(C, 2):
            assert v in adj[u], f"Trial {trial}: planted cover pair ({u},{v}) missing from G!"

        # 4) Iterative (LB*-1)-core peeling
        alive = set(V0)
        while True:
            rem_nodes = [v for v in alive if len(adj[v] & alive) < lb - 1]
            if not rem_nodes:
                break
            for v in rem_nodes:
                alive.remove(v)
        for u in C:
            assert u in alive, f"Trial {trial}: planted cover member {u} peeled from (LB*-1)-core!"

        # 5) Full Hunter maxST inequality on C and on all subsets K subset C
        mst_C = exact_prim_mst(C, W)
        sum_LC = sum(L[u] for u in C)
        assert S + mst_C <= sum_LC, f"Trial {trial}: Hunter maxST failed on C: {S}+{mst_C} > {sum_LC}"
        for k in range(2, len(C)):
            for K in itertools.combinations(C, k):
                K_list = list(K)
                mst_K = exact_prim_mst(K_list, W)
                rem_cand = sorted((L[w] for w in alive if w not in K and all(w in adj[u] for u in K)), reverse=True)
                assert S + mst_K <= sum(L[u] for u in K) + sum(rem_cand[:r - k]), \
                    f"Trial {trial}: incremental maxST B&B prune unsound on K={K}!"
                checked_subsets += 1
        checked_covers += 1

    print(f"[PASS] Exact-integer packing, node-filter, pair-compatibility, (LB*-1)-core, "
          f"and incremental Prim maxST soundness verified on {checked_covers} planted covers "
          f"and {checked_subsets} partial cliques (0 violations).")


# ---------------------------------------------------------------------------
# 2. Runner Helper
# ---------------------------------------------------------------------------

def run_solver(args, extra_env, timeout_s=120):
    env = os.environ.copy()
    env.update(extra_env)
    p = subprocess.run([BIN] + args, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout_s)
    if p.returncode != 0:
        raise RuntimeError(f"lr-solver exited {p.returncode}:\n{p.stdout}")
    return p.stdout


def parse_solve_output(out):
    m = re.search(
        r"(EMPTY|SURVIVOR|TIMEOUT)\s+n=(\d+).*?time=([0-9.]+)ms\s+cover_nodes=(\d+).*?l1_covers=(\d+)",
        out,
    )
    if not m:
        raise RuntimeError(f"Could not parse solver output:\n{out}")
    ms = re.search(r"SAMPLE seed=(\d+) weight=([0-9.e+-]+) depth=(\d+) rem=(\d+) o3cut=(\d+)", out)
    gs = re.search(r"GPUSTATS.*nodes=(\d+)", out)
    return {
        "status": m.group(1),
        "ms": float(m.group(3)),
        "nodes": int(m.group(4)),
        "l1_covers": int(m.group(5)),
        "weight": float(ms.group(2)) if ms else 1.0,
        "gpu_nodes": int(gs.group(1)) if gs else 0,
    }


def load_survivors(path):
    if not os.path.exists(path):
        return []
    out = []
    with open(path) as f:
        for line in f:
            toks = line.strip().split()
            if len(toks) >= 4:
                vals = tuple(sorted(int(x) for x in toks[3].split(",")))
                out.append((int(toks[0]), int(toks[1]), int(toks[2]), vals))
    out.sort()
    return out


# ---------------------------------------------------------------------------
# 3. Parity Suite (--mode parity)
# ---------------------------------------------------------------------------

def run_parity(include_proto=False):
    # Full k=13..14 primes (both survivor-producing and empty) + k=18..21 shards.
    full_primes = [
        ("k=13 p=179 (2,2,2)",   12, 179, "2,2,2",   6, 5),
        ("k=13 p=191 (2,2,2)",   12, 191, "2,2,2",   6, 5),
        ("k=13 p=233 (2,2,2)",   12, 233, "2,2,2",   7, 6),
        ("k=13 p=257 (2,2,2)",   12, 257, "2,2,2",   7, 6),
        ("k=14 p=223 (2,2,2,2)", 13, 223, "2,2,2,2", 7, 6),
        ("k=14 p=251 (2,2,2,2)", 13, 251, "2,2,2,2", 7, 6),
    ]
    shards = [
        ("k=18 p=463 s2:8",           17, 463,  "2,2,2,2",   "2", "SAMPLE:2:8",   8, 7),
        ("k=18 p=463 s8:8",           17, 463,  "2,2,2,2",   "2", "SAMPLE:8:8",   8, 7),
        ("k=19 p=547 s2:8",           18, 547,  "2,2,2,2",   "2", "SAMPLE:2:8",   9, 8),
        ("k=19 p=547 s5:8",           18, 547,  "2,2,2,2",   "2", "SAMPLE:5:8",   9, 8),
        ("k=20 p=757 s67:9",          19, 757,  "2,2,5,7",   "2", "SAMPLE:67:9",  9, 8),
        ("k=20 p=1031 s94:9",         19, 1031, "2,2,2,2,2", "2", "SAMPLE:94:9",  9, 8),
        ("k=21 p=859 s13:9",          20, 859,  "3,7,7",     "2", "SAMPLE:13:9", 10, 9),
        ("k=21 p=1193 s53:9",         20, 1193, "2,2,2,2,2", "2", "SAMPLE:53:9", 10, 9),
    ]

    print("=== PARITY SUITE: Full k=13..14 Primes ===")
    with tempfile.TemporaryDirectory() as td:
        for label, n, p, steps, di_r, fovl_r in full_primes:
            cfgs = [
                ("O4_base", {"LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1"}),
                ("O4+DI",   {"LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1", "LR_DUALINH": str(di_r)}),
            ]
            if include_proto:
                cfgs += [
                    ("IPM_clq", {
                        "LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1",
                        "LR_DUALINH": str(di_r), "LR_DUALINH_IPM": "1",
                        "LR_FAST_OVL": "1", "LR_FAST_OVL_REM": str(fovl_r),
                        "LR_FAST_OVL_MAXST": "0", "LR_FAST_OVL_BUDGET": "400",
                    }),
                    ("IPM_mst", {
                        "LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1",
                        "LR_DUALINH": str(di_r), "LR_DUALINH_IPM": "2",
                        "LR_FAST_OVL": "1", "LR_FAST_OVL_REM": str(fovl_r),
                        "LR_FAST_OVL_MAXST": "1", "LR_FAST_OVL_BUDGET": "300",
                    }),
                    ("SIMD_clq", {
                        "LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1",
                        "LR_DUALINH": str(di_r),
                        "LR_FAST_OVL": "2", "LR_FAST_OVL_REM": str(fovl_r),
                        "LR_FAST_OVL_MAXST": "0", "LR_FAST_OVL_BUDGET": "400",
                    }),
                ]
            ref = None
            ref_surv = None
            parts = []
            for cname, env in cfgs:
                sf = os.path.join(td, f"{n}_{p}_{cname}.surv")
                e = dict(env)
                e["LR_DUMP_SURV"] = sf
                out = run_solver(["solve", str(n), str(p), steps, "--threads", "4",
                                  "--max-survivors", "1000000", "--timeout-ms", "60000"], e)
                r = parse_solve_output(out)
                surv = load_survivors(sf)
                if ref is None:
                    ref = r
                    ref_surv = surv
                else:
                    assert r["status"] == ref["status"], f"{label} {cname}: status {r['status']} != {ref['status']}"
                    assert r["l1_covers"] == ref["l1_covers"], f"{label} {cname}: l1 {r['l1_covers']} != {ref['l1_covers']}"
                    assert surv == ref_surv, f"{label} {cname}: survivor mismatch ({len(surv)} vs {len(ref_surv)})"
                parts.append(f"{cname}={r['status']}(l1={r['l1_covers']},surv={len(surv)},{r['ms']:.0f}ms)")
            print(f"  [PASS] {label:22s}: " + " | ".join(parts))

        print("\n=== PARITY SUITE: k=18..21 Shards & Heavy Subtrees ===")
        for label, n, p, steps, sd, sh, di_r, fovl_r in shards:
            base_env = {"LR_ORDERLY": "4", "LR_ORDERLY_LEAF": "1", "LR_WSHIFT": "1", "LR_SPLIT_DEPTH": sd}
            if sh.startswith("SAMPLE:"):
                base_env["LR_SAMPLE"] = sh.split("SAMPLE:", 1)[1]
            else:
                base_env["LR_SHARD"] = sh
            cfgs = [
                ("O4+DI10",   {**base_env, "LR_DUALINH": "10"}),
                ("O4+WG4_r8", {**base_env, "LR_WGAIN": "4", "LR_WGAIN_ROUNDS": "8"}),
            ]
            if include_proto:
                cfgs += [
                    ("Auto_LP", {
                        **base_env, "LR_DUALINH": str(di_r), "LR_DUALINH_IPM": "1",
                        "LR_FAST_OVL": "3", "LR_FAST_OVL_REM": str(fovl_r),
                        "LR_FAST_OVL_MIN_GAP_M": "450" if n == 20 else "700",
                        "LR_FAST_OVL_GAP_E4": "600",
                    }),
                    ("IPM_CLQ", {
                        **base_env, "LR_DUALINH": str(di_r), "LR_DUALINH_IPM": "1",
                        "LR_FAST_OVL": "1", "LR_FAST_OVL_REM": str(fovl_r),
                        "LR_FAST_OVL_MIN_GAP_M": "450" if n == 20 else "700",
                        "LR_FAST_OVL_GAP_E4": "300", "LR_FAST_OVL_CLQ_SLACK_M": "250",
                        "LR_FAST_OVL_BUDGET": "300",
                    }),
                ]
            ref = None
            ref_surv = None
            parts = []
            for cname, env in cfgs:
                sf = os.path.join(td, f"sh_{n}_{p}_{cname}.surv")
                e = dict(env)
                e["LR_DUMP_SURV"] = sf
                out = run_solver(["solve", str(n), str(p), steps, "--threads", "1",
                                  "--max-survivors", "1000000", "--timeout-ms", "60000"], e)
                r = parse_solve_output(out)
                assert r["status"] != "TIMEOUT" and r["ms"] < 55000.0, f"{label} {cname}: timed out ({r['ms']}ms)"
                surv = load_survivors(sf)
                if ref is None:
                    ref = r
                    ref_surv = surv
                else:
                    assert r["status"] == ref["status"], f"{label} {cname}: status mismatch"
                    assert r["l1_covers"] == ref["l1_covers"], f"{label} {cname}: l1 mismatch"
                    assert surv == ref_surv, f"{label} {cname}: surv mismatch"
                parts.append(f"{cname}={r['status']}(l1={r['l1_covers']},n={r['nodes']},{r['ms']:.0f}ms)")
            print(f"  [PASS] {label:25s}: " + " | ".join(parts))


# ---------------------------------------------------------------------------
# 4. Interleaved Paired Wall-Clock Benchmarks (--mode baselines / --mode paired)
# ---------------------------------------------------------------------------

def run_paired_bench(include_proto=False, include_gpu=False):
    for (n, p, steps), seeds in HEAVY_SEEDS.items():
        di_auto = n - 10  # 9 for k=20, 10 for k=21
        fovl_rem = n - 11  # 8 for k=20, 9 for k=21
        gthr = 700 if n == 19 else 450

        cfgs = [
            ("O4+DI10",    {"LR_DUALINH": "10"}),
            ("O4+WG4_r8",  {"LR_WGAIN": "4", "LR_WGAIN_ROUNDS": "8"}),
        ]
        if include_gpu:
            cfgs += [
                ("GPU1_def",   {"LR_GPU": "1"}),
                ("GPU12_wg4",  {"LR_GPU": "1", "LR_WGAIN": "4", "LR_WGAIN_ROUNDS": "9", "LR_GPU_REM": "12"}),
            ]
        if include_proto:
            cfgs += [
                ("DI9_IPM",    {"LR_DUALINH": "9", "LR_DUALINH_IPM": "1", "LR_FAST_OVL_GAP_E4": "600"}),
                ("Auto_LP",    {"LR_DUALINH": str(di_auto), "LR_DUALINH_IPM": "1",
                                "LR_FAST_OVL": "3", "LR_FAST_OVL_REM": str(fovl_rem),
                                "LR_FAST_OVL_MIN_GAP_M": str(gthr), "LR_FAST_OVL_GAP_E4": "600"}),
                ("Auto_CLQ",   {"LR_DUALINH": str(di_auto), "LR_DUALINH_IPM": "1",
                                "LR_FAST_OVL": "1", "LR_FAST_OVL_REM": str(fovl_rem),
                                "LR_FAST_OVL_MIN_GAP_M": str(gthr), "LR_FAST_OVL_GAP_E4": "300",
                                "LR_FAST_OVL_CLQ_SLACK_M": "180", "LR_FAST_OVL_BUDGET": "150"}),
            ]

        totals = {name: {"ms": 0.0, "w_ms": 0.0, "nodes": 0} for name, _ in cfgs}
        print(f"\n=== PAIRED BENCH: k={n+1} (n={n}) p={p} steps={steps} seeds={seeds} ===")
        for sd in seeds:
            row_parts = []
            for name, extra in cfgs:
                env = {
                    "LR_SPLIT_DEPTH": "2",
                    "LR_SAMPLE": f"{sd}:9",
                    "LR_ORDERLY": "4",
                    "LR_ORDERLY_LEAF": "1",
                    "LR_WSHIFT": "1",
                }
                env.update(extra)
                out = run_solver(["solve", str(n), str(p), steps, "--threads", "1",
                                  "--max-survivors", "1000000000", "--timeout-ms", "60000"], env)
                r = parse_solve_output(out)
                assert r["status"] == "EMPTY", f"Unexpected status {r['status']} on {n} {p} s={sd} {name}"
                totals[name]["ms"] += r["ms"]
                totals[name]["w_ms"] += r["weight"] * r["ms"]
                totals[name]["nodes"] += r["nodes"]
                row_parts.append(f"{name}={r['ms']:.1f}ms({r['nodes']}n)")
            print(f"  s={sd:2d}: " + " | ".join(row_parts))

        di_ms = totals["O4+DI10"]["ms"]
        di_wms = totals["O4+DI10"]["w_ms"]
        wg_ms = totals["O4+WG4_r8"]["ms"]
        gpu12_ms = totals["GPU12_wg4"]["ms"] if include_gpu else None
        print(f"  --- SUMMARY k={n+1} p={p} (6 heavy seeds sum) ---")
        for name, _ in cfgs:
            t = totals[name]
            vs_di = di_ms / t["ms"]
            vs_di_w = di_wms / t["w_ms"]
            vs_wg = wg_ms / t["ms"]
            extra_s = f" | vs_GPU12={gpu12_ms / t['ms']:5.2f}x" if gpu12_ms else ""
            print(f"    {name:10s}: {t['ms']:8.1f} ms | nodes={t['nodes']:7d} | "
                  f"vs_DI10={vs_di:5.2f}x (wt={vs_di_w:5.2f}x) | vs_WG4={vs_wg:5.2f}x{extra_s}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["math", "parity", "baselines", "paired"], required=True)
    ap.add_argument("--proto", action="store_true", help="Include prototype LR_FAST_OVL/LR_DUALINH_IPM configs")
    ap.add_argument("--gpu", action="store_true", help="Include Metal GPU baselines (requires Metal access)")
    args = ap.parse_args()

    if args.mode == "math":
        run_math_audit()
    elif args.mode == "parity":
        run_parity(include_proto=args.proto)
    elif args.mode == "baselines":
        run_paired_bench(include_proto=False, include_gpu=args.gpu)
    elif args.mode == "paired":
        run_paired_bench(include_proto=True, include_gpu=args.gpu)


if __name__ == "__main__":
    main()
