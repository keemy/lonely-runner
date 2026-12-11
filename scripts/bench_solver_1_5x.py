#!/usr/bin/env python3
"""Reproducible Track G (nw12-nw16, k=18..21) benchmark and bit-exact parity harness.

Supports:
  --mode local     macOS M5 Max Metal (default --threads 6)
  --mode cafe-1    RTX 5060 Ti sm_120 over SSH (default --threads 19)
  --mode office-1  RTX 3070 Ti sm_86 over SSH (default --threads 19)
  --bin <path>     override solver binary path on target host
  --baseline <f>   compare wall-clock time against baseline JSON, 'builtin'
                   (Phase-1 rem=8), 'steady' (c8cc88d LR_GPU_REM=9 adaptive),
                   or 's6' (4095d41 S6-Algo-Core + SASS-Turbo anchor)
  --out <f>        write benchmark results JSON
  --parity         verify 100% bit-exact l1_hash / l1_covers / verdict vs --ref-cpu
                   on k=12..15 full primes and k=18..21 shards
  --env K=V        override/add solver environment variable (repeatable)
  --debug-gpu      enable LR_GPU_DEBUG=1 and record GPU kernel ms / batch stats

Python 3.9+ stdlib only (no third-party dependencies).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import platform
import re
import subprocess
import sys
import time
from typing import Any, Dict, List, Optional, Tuple


# Production Wave 6+ LogCDFS solver defaults (matching tools/fleet/BENCHMARK.md & w11 cluster runs).
PROD_SOLVER_ENV: Dict[str, str] = {
    "LR_ORDERLY": "4",
    "LR_ORDERLY_LEAF": "1",
    "LR_WSHIFT": "1",
    "LR_BRANCH": "4",
    "LR_WGAIN": "4",
    "LR_WGAIN_ROUNDS": "9",
    "LR_WGAIN_MIN_REM": "2",
    "LR_WGAIN_PATTAB": "2",
    "LR_WGAIN_STEP": "1",
    "LR_HW": "0",
    "LR_CPU_STEAL": "1",
    "LR_GPU_CPU_STEAL": "1",
    "LR_DOM_LIFT": "1",
    "LR_DOM3": "1",
    "LR_GPU": "1",
    "LR_GPU_LOGC": "1",
    "LR_GPU_FLAGS": "1735124037",
    "LR_GPU_BATCH": "65536",
    "LR_GPU_STEPS": "1024",
    "LR_GPU_DBUF_PACE": "1",
    "LR_SHARD_INFO": "1",
}

# Minimal scalar CPU reference env (matches tools/fleet/audit.py --ref-cpu).
REF_CPU_ENV: Dict[str, str] = {
    "LR_ORDERLY": "4",
    "LR_ORDERLY_LEAF": "1",
    "LR_WSHIFT": "1",
    "LR_GPU": "0",
    "LR_WGAIN": "0",
    "LR_HW": "0",
    "LR_CLIQUE": "0",
    "LR_BRANCH": "0",
    "LR_DUALINH": "0",
    "LR_IRRED": "0",
    "LR_NOGOOD": "0",
    "LR_DOM3": "0",
    "LR_SAT_JOINT": "0",
}

# Fixed Track G Production Benchmark Suite (nw12-nw16, skip nw20).
# Every slice is deterministic, exhaustive (EMPTY/SURVIVOR, never TIMEOUT),
# and sized so the full 8-prime suite runs in ~60-120s per machine while keeping
# each prime in steady-state GPU execution.
BENCH_SUITE: List[Dict[str, Any]] = [
    {
        "id": "k18_p647",
        "k": 18,
        "n": 17,
        "p": 647,
        "nw": 12,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "17/16384"},
        "max_survivors": 1000,
    },
    {
        "id": "k18_p701",
        "k": 18,
        "n": 17,
        "p": 701,
        "nw": 12,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "17/65536"},
        "max_survivors": 1000,
    },
    {
        "id": "k19_p683",
        "k": 19,
        "n": 18,
        "p": 683,
        "nw": 12,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "101/560818"},
        "max_survivors": 1000,
    },
    {
        "id": "k19_p701",
        "k": 19,
        "n": 18,
        "p": 701,
        "nw": 12,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "4", "LR_SHARD": "101/597275"},
        "max_survivors": 1000,
    },
    {
        "id": "k20_p797",
        "k": 20,
        "n": 19,
        "p": 797,
        "nw": 14,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "18:6"},
        "max_survivors": 1000,
    },
    {
        "id": "k20_p859",
        "k": 20,
        "n": 19,
        "p": 859,
        "nw": 14,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "10:6"},
        "max_survivors": 1000,
    },
    {
        "id": "k21_p881",
        "k": 21,
        "n": 20,
        "p": 881,
        "nw": 14,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "33:7"},
        "max_survivors": 1000,
    },
    {
        "id": "k21_p941",
        "k": 21,
        "n": 20,
        "p": 941,
        "nw": 16,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "2:7"},
        "max_survivors": 1000,
    },
]

# Parity suite: k=12..15 full primes + k=18..21 shards (all exhaustive on --ref-cpu).
PARITY_SUITE: List[Dict[str, Any]] = [
    {
        "id": "par_k12_p67",
        "k": 12,
        "n": 11,
        "p": 67,
        "nw": 4,
        "steps": "2,2,3",
        "env": {},
        "max_survivors": 1000,
    },
    {
        "id": "par_k13_p179",
        "k": 13,
        "n": 12,
        "p": 179,
        "nw": 4,
        "steps": "2,2,2,2",
        "env": {},
        "max_survivors": 100000,
    },
    {
        "id": "par_k14_p167",
        "k": 14,
        "n": 13,
        "p": 167,
        "nw": 4,
        "steps": "2,2,2,2,7",
        "env": {},
        "max_survivors": 1000,
    },
    {
        "id": "par_k15_p59",
        "k": 15,
        "n": 14,
        "p": 59,
        "nw": 4,
        "steps": "2,2,2,2",
        "env": {},
        "max_survivors": 10000,
    },
    {
        "id": "par_k18_p647",
        "k": 18,
        "n": 17,
        "p": 647,
        "nw": 12,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "10:7"},
        "max_survivors": 1000,
    },
    {
        "id": "par_k19_p683",
        "k": 19,
        "n": 18,
        "p": 683,
        "nw": 12,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "7:8"},
        "max_survivors": 1000,
    },
    {
        "id": "par_k20_p797",
        "k": 20,
        "n": 19,
        "p": 797,
        "nw": 14,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "18:9"},
        "max_survivors": 1000,
    },
    {
        "id": "par_k21_p941",
        "k": 21,
        "n": 20,
        "p": 941,
        "nw": 16,
        "steps": "2,2",
        "env": {"LR_SPLIT_DEPTH": "2", "LR_SAMPLE": "2:10"},
        "max_survivors": 1000,
    },
]

# Captured Phase-1 live baselines (2026-12-11, production Wave 6+ LogCDFS defaults).
# Pass `--baseline builtin` to compare any candidate against the captured baseline for `--mode`,
# or `--export-baseline <path>` to write the builtin baseline JSON to disk.
BUILTIN_BASELINES: Dict[str, List[Dict[str, Any]]] = {
    "local": [
        {"id": "k18_p647", "bench_time_s": 9.3927, "total_nodes": 88194534, "gpu_batches": 30, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 6.2952, "total_nodes": 62585139, "gpu_batches": 24, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 11.1309, "total_nodes": 107881861, "gpu_batches": 70, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 14.9668, "total_nodes": 151703316, "gpu_batches": 58, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 10.7653, "total_nodes": 45509545, "gpu_batches": 5930, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 10.2700, "total_nodes": 35063272, "gpu_batches": 6937, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 11.0231, "total_nodes": 34183633, "gpu_batches": 8520, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 10.2274, "total_nodes": 16273204, "gpu_batches": 15654, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
    "cafe-1": [
        {"id": "k18_p647", "bench_time_s": 5.3053, "total_nodes": 88786135, "gpu_batches": 23, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 3.7555, "total_nodes": 62593657, "gpu_batches": 16, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 10.5498, "total_nodes": 107836710, "gpu_batches": 1241, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 9.2818, "total_nodes": 151333846, "gpu_batches": 49, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 11.9738, "total_nodes": 48430566, "gpu_batches": 6575, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 16.4172, "total_nodes": 38620764, "gpu_batches": 14002, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 16.7297, "total_nodes": 37697551, "gpu_batches": 15262, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 14.5431, "total_nodes": 16510331, "gpu_batches": 21045, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
    "office-1": [
        {"id": "k18_p647", "bench_time_s": 7.2571, "total_nodes": 88916992, "gpu_batches": 23, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 4.4539, "total_nodes": 62468577, "gpu_batches": 15, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 21.4990, "total_nodes": 107928507, "gpu_batches": 1620, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 15.5880, "total_nodes": 151707180, "gpu_batches": 453, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 49.8756, "total_nodes": 49675342, "gpu_batches": 11673, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 40.0542, "total_nodes": 38044524, "gpu_batches": 11070, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 40.5241, "total_nodes": 36984729, "gpu_batches": 12601, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 36.4350, "total_nodes": 16778954, "gpu_batches": 13495, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
}

# Captured Wave S1 steady-state baselines (commit c8cc88d, adaptive auto_gpu_rem=9:
# k=18:8 / k>=19:9 on CUDA, k<=19:8 / k>=20:9 on Metal; per-prime values from
# ideas/RESULTS_solver_speedup_1_5x.md §2: cafe-1 32.22s, office-1 40.14s, local 50.09s).
# Pass `--baseline steady` to measure TRUE pure steady-state speedup over c8cc88d.
STEADY_BASELINES: Dict[str, List[Dict[str, Any]]] = {
    "local": [
        {"id": "k18_p647", "bench_time_s": 8.49, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 5.29, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 10.86, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 14.76, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 3.80, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 2.93, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 2.64, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 1.31, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
    "cafe-1": [
        {"id": "k18_p647", "bench_time_s": 5.31, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 3.76, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 6.67, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 8.97, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 2.66, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 1.97, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 1.90, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 0.98, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
    "office-1": [
        {"id": "k18_p647", "bench_time_s": 7.26, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 4.45, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 8.28, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 11.43, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 3.08, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 2.37, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 2.17, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 1.10, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
}

# Captured Wave S6 steady-state baselines (commit 4095d41, S6-Algo-Core + SASS-Turbo:
# cafe-1 sm_120: 21.48s, office-1 sm_86: 28.92s from ideas/RESULTS_s6_cuda_algo_sass.md §4;
# local M5 Max Metal 6T: 35.93s from ideas/RESULTS_s6_metal_cpu_algo.md §4.1).
# Pass `--baseline s6` to measure Campaign C speedup strictly over deployed 4095d41.
S6_BASELINES: Dict[str, List[Dict[str, Any]]] = {
    "local": [
        {"id": "k18_p647", "bench_time_s": 6.32, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 4.16, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 7.55, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 10.38, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 2.57, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 2.10, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 1.87, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 0.98, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
    "cafe-1": [
        {"id": "k18_p647", "bench_time_s": 3.62, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 2.47, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 4.70, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 6.14, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 1.47, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 1.20, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 1.09, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 0.78, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
    "office-1": [
        {"id": "k18_p647", "bench_time_s": 4.73, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k18_p701", "bench_time_s": 2.80, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p683", "bench_time_s": 7.07, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k19_p701", "bench_time_s": 9.23, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p797", "bench_time_s": 1.69, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k20_p859", "bench_time_s": 1.35, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p881", "bench_time_s": 1.30, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
        {"id": "k21_p941", "bench_time_s": 0.75, "l1_covers": 0, "l1_hash": "00000000000000000000000000000000", "verdict": "EMPTY"},
    ],
}

RE_SOLVE = re.compile(
    r"^(EMPTY|SURVIVOR|TIMEOUT)\s+n=(\d+)\s+\(k=(\d+)\)\s+p=(\d+)\s+steps=\[([^\]]*)\].*?"
    r"time=([0-9.]+)ms\s+cover_nodes=(\d+)\s+cap_prunes=(\d+)\s+lift_prunes=(\d+)\s+"
    r"l1_covers=(\d+)\s+l1_hash=([0-9a-fA-F]+)\s+lifts=(\d+)"
)
RE_GPUSTATS = re.compile(
    r'^GPUSTATS\s+dev="([^"]*)"\s+items=(\d+)\s+batches=(\d+)\s+nodes=(\d+)\s+'
    r"prunes=(\d+)\s+steal_items=(\d+)\s+steal_cnt=(\d+)\s+gpu_util=(\d+)"
)
RE_WGAINSTATS = re.compile(r"^WGAINSTATS\s+prunes=(\d+)\s+dels=(\d+)")
RE_GPUTOTAL = re.compile(r"^GPUTOTAL\s+gpu_ms=([0-9.]+)")
RE_GPUBATCH = re.compile(
    r"^GPUBATCH\s+slot=(\d+)\s+items=(\d+)\s+sgs=(\d+)\s+nodes=(\d+)\s+"
    r"prunes=(\d+)\s+leaves=(\d+)\s+ov=(\d+)\s+gpu_ms=([0-9.]+)"
)
RE_SHARD = re.compile(r"^SHARD\s+(\S+):\s+(\d+)\s+of\s+(\d+)\s+work items")


def default_local_binary() -> str:
    here = os.path.dirname(os.path.abspath(__file__))
    repo_root = os.path.dirname(here)
    candidates = [
        os.path.join(repo_root, "tools", "solver", "target", "release", "lr-solver"),
        os.path.expanduser("~/workspace/lonely-runner/tools/solver/target/release/lr-solver"),
    ]
    for path in candidates:
        if os.path.isfile(path) and os.access(path, os.X_OK):
            return path
    return candidates[0]


def default_binary_for_mode(mode: str) -> str:
    if mode == "local":
        return default_local_binary()
    if mode == "cafe-1":
        return r"C:\Users\user\lr-fleet\lr-solver-fast.exe"
    if mode == "office-1":
        return r"%USERPROFILE%\lr-fleet\lr-solver-fast.exe"
    raise ValueError("unsupported mode: " + mode)


def default_threads_for_mode(mode: str) -> int:
    if mode == "local":
        return 6
    return 19


def parse_solver_output(stdout: str, stderr: str, wall_s: float) -> Dict[str, Any]:
    res: Dict[str, Any] = {
        "verdict": "ERROR",
        "solver_time_s": wall_s,
        "wall_s": wall_s,
        "cpu_nodes": 0,
        "cap_prunes": 0,
        "lift_prunes": 0,
        "l1_covers": 0,
        "l1_hash": "",
        "lifts": 0,
        "gpu_device": "",
        "gpu_items": 0,
        "gpu_batches": 0,
        "gpu_nodes": 0,
        "gpu_prunes": 0,
        "gpu_steal_items": 0,
        "gpu_steal_nodes": 0,
        "gpu_util": 0,
        "wgain_prunes": 0,
        "wgain_dels": 0,
        "gpu_total_ms": None,
        "gpu_batch_count_dbg": 0,
        "gpu_ov_total": 0,
        "shard_items": None,
        "shard_total_items": None,
    }
    for line in stdout.splitlines():
        s = line.strip()
        m = RE_SOLVE.match(s)
        if m:
            res["verdict"] = m.group(1)
            res["solver_time_s"] = float(m.group(6)) / 1000.0
            res["cpu_nodes"] = int(m.group(7))
            res["cap_prunes"] = int(m.group(8))
            res["lift_prunes"] = int(m.group(9))
            res["l1_covers"] = int(m.group(10))
            res["l1_hash"] = m.group(11).lower()
            res["lifts"] = int(m.group(12))
            continue
        m = RE_GPUSTATS.match(s)
        if m:
            res["gpu_device"] = m.group(1)
            res["gpu_items"] = int(m.group(2))
            res["gpu_batches"] = int(m.group(3))
            res["gpu_nodes"] = int(m.group(4))
            res["gpu_prunes"] = int(m.group(5))
            res["gpu_steal_items"] = int(m.group(6))
            res["gpu_steal_nodes"] = int(m.group(7))
            res["gpu_util"] = int(m.group(8))
            continue
        m = RE_WGAINSTATS.match(s)
        if m:
            res["wgain_prunes"] = int(m.group(1))
            res["wgain_dels"] = int(m.group(2))
            continue

    gpu_ms_sum = 0.0
    gpu_ov_sum = 0
    gpu_batch_dbg = 0
    for line in stderr.splitlines():
        s = line.strip()
        m = RE_GPUTOTAL.match(s)
        if m:
            res["gpu_total_ms"] = float(m.group(1))
            continue
        m = RE_GPUBATCH.match(s)
        if m:
            gpu_batch_dbg += 1
            gpu_ov_sum += int(m.group(7))
            gpu_ms_sum += float(m.group(8))
            continue
        m = RE_SHARD.match(s)
        if m:
            res["shard_items"] = int(m.group(2))
            res["shard_total_items"] = int(m.group(3))
            continue
    if res["gpu_total_ms"] is None and gpu_batch_dbg > 0:
        res["gpu_total_ms"] = gpu_ms_sum
    res["gpu_batch_count_dbg"] = gpu_batch_dbg
    res["gpu_ov_total"] = gpu_ov_sum

    total_nodes = int(res["cpu_nodes"]) + int(res["gpu_nodes"])
    res["total_nodes"] = total_nodes
    eff_s = res["solver_time_s"] if res["solver_time_s"] > 0.0 else wall_s
    res["effective_nodes_per_sec"] = (float(total_nodes) / eff_s) if eff_s > 0.0 else 0.0
    return res


def run_solver_local(
    bin_path: str,
    n: int,
    p: int,
    steps: str,
    threads: int,
    gpu_pct: Optional[int],
    max_survivors: int,
    env_vars: Dict[str, str],
    timeout_s: int,
) -> Tuple[int, str, str, float]:
    env = os.environ.copy()
    for k in list(env.keys()):
        if k.startswith("LR_"):
            del env[k]
    env.update(env_vars)
    cmd = [
        bin_path,
        "solve",
        str(n),
        str(p),
        steps,
        "--threads",
        str(threads),
        "--max-survivors",
        str(max_survivors),
    ]
    if gpu_pct is not None:
        cmd.extend(["--gpu-pct", str(gpu_pct)])
    t0 = time.monotonic()
    proc = subprocess.run(
        cmd,
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    wall_s = time.monotonic() - t0
    return proc.returncode, proc.stdout, proc.stderr, wall_s


def build_win_cmd(
    bin_path: str,
    n: int,
    p: int,
    steps: str,
    threads: int,
    gpu_pct: Optional[int],
    max_survivors: int,
    env_vars: Dict[str, str],
) -> str:
    # Build a clean cmd.exe one-liner that sets env vars and executes bin_path.
    # Note: Windows `set K=V &&` includes trailing whitespace in V, so join with
    # `&&` with NO spaces around `&&`! Preserves %USERPROFILE% expansion cleanly.
    parts: List[str] = []
    for k in sorted(env_vars.keys()):
        v = str(env_vars[k])
        if any(ch in v for ch in ('"', "&", "|", "<", ">", "^", "\n", "\r")):
            raise ValueError("unsafe characters in env value for " + k)
        parts.append("set " + k + "=" + v)
    args = [
        bin_path,
        "solve",
        str(n),
        str(p),
        steps,
        "--threads",
        str(threads),
        "--max-survivors",
        str(max_survivors),
    ]
    if gpu_pct is not None:
        args.extend(["--gpu-pct", str(gpu_pct)])
    parts.append(" ".join(args))
    return "&&".join(parts)


def run_solver_ssh(
    host: str,
    bin_path: str,
    n: int,
    p: int,
    steps: str,
    threads: int,
    gpu_pct: Optional[int],
    max_survivors: int,
    env_vars: Dict[str, str],
    timeout_s: int,
) -> Tuple[int, str, str, float]:
    win_cmd = build_win_cmd(
        bin_path=bin_path,
        n=n,
        p=p,
        steps=steps,
        threads=threads,
        gpu_pct=gpu_pct,
        max_survivors=max_survivors,
        env_vars=env_vars,
    )
    ssh_cmd = [
        "ssh",
        "-o",
        "BatchMode=yes",
        "-o",
        "ConnectTimeout=10",
        host,
        'cmd /c "' + win_cmd + '"',
    ]
    t0 = time.monotonic()
    proc = subprocess.run(
        ssh_cmd,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    wall_s = time.monotonic() - t0
    return proc.returncode, proc.stdout, proc.stderr, wall_s


def run_case(
    mode: str,
    bin_path: str,
    case: Dict[str, Any],
    threads: int,
    gpu_pct: Optional[int],
    base_env: Dict[str, str],
    timeout_s: int,
) -> Dict[str, Any]:
    env_vars = dict(base_env)
    env_vars.update(case.get("env", {}))
    if mode == "local":
        rc, out, err, wall_s = run_solver_local(
            bin_path=bin_path,
            n=int(case["n"]),
            p=int(case["p"]),
            steps=str(case["steps"]),
            threads=threads,
            gpu_pct=gpu_pct,
            max_survivors=int(case.get("max_survivors", 1000)),
            env_vars=env_vars,
            timeout_s=timeout_s,
        )
    else:
        rc, out, err, wall_s = run_solver_ssh(
            host=mode,
            bin_path=bin_path,
            n=int(case["n"]),
            p=int(case["p"]),
            steps=str(case["steps"]),
            threads=threads,
            gpu_pct=gpu_pct,
            max_survivors=int(case.get("max_survivors", 1000)),
            env_vars=env_vars,
            timeout_s=timeout_s,
        )
    parsed = parse_solver_output(out, err, wall_s)
    parsed["id"] = case["id"]
    parsed["k"] = int(case["k"])
    parsed["n"] = int(case["n"])
    parsed["p"] = int(case["p"])
    parsed["nw"] = int(case["nw"])
    parsed["steps"] = str(case["steps"])
    parsed["slice_env"] = dict(case.get("env", {}))
    parsed["rc"] = rc
    if rc != 0 or parsed["verdict"] == "ERROR":
        parsed["stderr_tail"] = "\n".join(err.splitlines()[-10:])
        parsed["stdout_tail"] = "\n".join(out.splitlines()[-10:])
    return parsed


def geometric_mean(vals: List[float]) -> float:
    pos = [v for v in vals if v > 0.0]
    if not pos:
        return 0.0
    return math.exp(sum(math.log(v) for v in pos) / float(len(pos)))


def load_baseline(path: str, mode: str) -> Dict[str, Dict[str, Any]]:
    if path == "builtin":
        rows = BUILTIN_BASELINES.get(mode, [])
        return {str(r["id"]): dict(r) for r in rows}
    if path == "steady":
        rows = STEADY_BASELINES.get(mode, [])
        return {str(r["id"]): dict(r) for r in rows}
    if path == "s6":
        rows = S6_BASELINES.get(mode, [])
        return {str(r["id"]): dict(r) for r in rows}
    with open(path, "r", encoding="utf-8") as f:
        data = json.load(f)
    by_id: Dict[str, Dict[str, Any]] = {}
    for row in data.get("results", []):
        if "id" in row:
            by_id[str(row["id"])] = row
    return by_id


def parse_env_overrides(items: Optional[List[str]]) -> Dict[str, str]:
    out: Dict[str, str] = {}
    if not items:
        return out
    for item in items:
        if "=" not in item:
            raise ValueError("--env must be KEY=VALUE (got: " + item + ")")
        k, v = item.split("=", 1)
        out[k.strip()] = v.strip()
    return out


def run_parity_suite(
    mode: str,
    bin_path: str,
    ref_bin_path: str,
    threads: int,
    gpu_pct: int,
    env_overrides: Dict[str, str],
    timeout_s: int,
) -> int:
    cand_env = dict(PROD_SOLVER_ENV)
    cand_env.update(env_overrides)
    print(
        "=== Parity Check vs --ref-cpu ("
        + mode
        + ", candidate="
        + bin_path
        + ", ref_cpu_local="
        + ref_bin_path
        + ") ==="
    )
    header = "{:<14s} {:>3s} {:>4s} {:>4s} {:>7s} {:>7s} {:>10s} {:>10s} {:>34s} {:>8s}".format(
        "case", "k", "p", "nw", "ref_s", "cand_s", "ref_l1", "cand_l1", "l1_hash", "status"
    )
    print(header)
    print("-" * len(header))
    failures = 0
    for case in PARITY_SUITE:
        # Always run --ref-cpu locally with minimal scalar flags (--threads 1) so
        # cross-host CUDA/Metal parity is checked against an independent scalar CPU oracle.
        ref_res = run_case(
            mode="local",
            bin_path=ref_bin_path,
            case=case,
            threads=1,
            gpu_pct=None,
            base_env=REF_CPU_ENV,
            timeout_s=timeout_s,
        )
        cand_res = run_case(
            mode=mode,
            bin_path=bin_path,
            case=case,
            threads=threads,
            gpu_pct=gpu_pct,
            base_env=cand_env,
            timeout_s=timeout_s,
        )
        ok = (
            ref_res["rc"] == 0
            and cand_res["rc"] == 0
            and ref_res["verdict"] in ("EMPTY", "SURVIVOR")
            and ref_res["verdict"] == cand_res["verdict"]
            and ref_res["l1_covers"] == cand_res["l1_covers"]
            and ref_res["l1_hash"] == cand_res["l1_hash"]
            and len(ref_res["l1_hash"]) == 32
        )
        status = "PASS" if ok else "FAIL"
        if not ok:
            failures += 1
        print(
            "{:<14s} {:>3d} {:>4d} {:>4d} {:>7.2f} {:>7.2f} {:>10d} {:>10d} {:>34s} {:>8s}".format(
                case["id"],
                int(case["k"]),
                int(case["p"]),
                int(case["nw"]),
                float(ref_res["solver_time_s"]),
                float(cand_res["solver_time_s"]),
                int(ref_res["l1_covers"]),
                int(cand_res["l1_covers"]),
                str(cand_res["l1_hash"])[:34],
                status,
            )
        )
        if not ok:
            print(
                "  MISMATCH detail: ref=(rc={} verdict={} l1={} hash={}) cand=(rc={} verdict={} l1={} hash={})".format(
                    ref_res["rc"],
                    ref_res["verdict"],
                    ref_res["l1_covers"],
                    ref_res["l1_hash"],
                    cand_res["rc"],
                    cand_res["verdict"],
                    cand_res["l1_covers"],
                    cand_res["l1_hash"],
                )
            )
    passed = len(PARITY_SUITE) - failures
    print("Parity summary: {}/{} PASS".format(passed, len(PARITY_SUITE)))
    return 0 if failures == 0 else 1


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Track G (nw12-nw16, k=18..21) solver benchmark and bit-exact parity harness."
    )
    ap.add_argument(
        "--mode",
        choices=("local", "cafe-1", "office-1"),
        default="local",
        help="Execution target (default: local macOS M5 Max Metal).",
    )
    ap.add_argument(
        "--bin",
        dest="bin_path",
        default=None,
        help="Override solver binary path on the target host.",
    )
    ap.add_argument(
        "--ref-bin",
        dest="ref_bin_path",
        default=None,
        help="Local solver binary used as --ref-cpu oracle during --parity.",
    )
    ap.add_argument(
        "--threads",
        type=int,
        default=None,
        help="Solver CPU threads (default: 6 on local, 19 on cafe-1/office-1).",
    )
    ap.add_argument(
        "--gpu-pct",
        type=int,
        default=95,
        help="GPU utilization percent passed as --gpu-pct (default: 95).",
    )
    ap.add_argument(
        "--env",
        action="append",
        default=[],
        help="Override/add solver env var KEY=VAL (repeatable).",
    )
    ap.add_argument(
        "--baseline",
        default=None,
        help="Baseline JSON path, 'builtin' (Phase-1 rem=8), 'steady' (c8cc88d LR_GPU_REM=9 adaptive), or 's6' (4095d41 S6-Algo-Core) for speedup comparison.",
    )
    ap.add_argument(
        "--export-baseline",
        default=None,
        help="Write the builtin Phase-1 baseline JSON for --mode to this path and exit.",
    )
    ap.add_argument(
        "--out",
        default=None,
        help="Write structured benchmark JSON report to this path.",
    )
    ap.add_argument(
        "--primes",
        default=None,
        help="Optional comma-separated subset of case IDs (e.g. k18_p647,k21_p941).",
    )
    ap.add_argument(
        "--debug-gpu",
        action="store_true",
        help="Enable LR_GPU_DEBUG=1 to collect GPU kernel ms and overflow counts.",
    )
    ap.add_argument(
        "--parity",
        action="store_true",
        help="Run bit-exact l1_hash/l1_covers/verdict parity check vs --ref-cpu.",
    )
    ap.add_argument(
        "--timeout-s",
        type=int,
        default=300,
        help="Per-case subprocess timeout in seconds (default: 300).",
    )
    args = ap.parse_args()

    bin_path = args.bin_path or default_binary_for_mode(args.mode)
    ref_bin_path = args.ref_bin_path or default_local_binary()
    threads = args.threads if args.threads is not None else default_threads_for_mode(args.mode)
    env_overrides = parse_env_overrides(args.env)

    if args.export_baseline:
        rows = BUILTIN_BASELINES.get(args.mode, [])
        out_dir = os.path.dirname(os.path.abspath(args.export_baseline))
        if out_dir and not os.path.isdir(out_dir):
            os.makedirs(out_dir, exist_ok=True)
        payload_b = {
            "schema": "lr-bench-solver-1.5x-v1",
            "mode": args.mode,
            "builtin": True,
            "results": rows,
        }
        with open(args.export_baseline, "w", encoding="utf-8") as f:
            json.dump(payload_b, f, indent=2)
            f.write("\n")
        print("Exported builtin baseline for", args.mode, "to", args.export_baseline)
        return 0

    if args.parity:
        return run_parity_suite(
            mode=args.mode,
            bin_path=bin_path,
            ref_bin_path=ref_bin_path,
            threads=threads,
            gpu_pct=args.gpu_pct,
            env_overrides=env_overrides,
            timeout_s=args.timeout_s,
        )

    base_env = dict(PROD_SOLVER_ENV)
    if args.debug_gpu:
        base_env["LR_GPU_DEBUG"] = "1"
    base_env.update(env_overrides)

    suite = list(BENCH_SUITE)
    if args.primes:
        wanted = set(x.strip() for x in args.primes.split(",") if x.strip())
        suite = [c for c in suite if c["id"] in wanted]
        if not suite:
            print("ERROR: no matching benchmark cases for --primes " + args.primes, file=sys.stderr)
            return 2

    baseline_map: Dict[str, Dict[str, Any]] = {}
    if args.baseline:
        baseline_map = load_baseline(args.baseline, args.mode)

    print(
        "=== Track G Production Benchmark Suite (mode={} bin={} threads={} gpu_pct={}) ===".format(
            args.mode, bin_path, threads, args.gpu_pct
        )
    )
    if env_overrides:
        print("Env overrides:", json.dumps(env_overrides, sort_keys=True))

    header = "{:<10s} {:>3s} {:>4s} {:>4s} {:>7s} {:>11s} {:>8s} {:>7s} {:>7s} {:>8s} {:>8s} {:>12s}".format(
        "case", "k", "p", "nw", "wall_s", "nodes", "M_n/s", "batches", "l1_cov", "verdict", "speedup", "l1_hash[:12]"
    )
    print(header)
    print("-" * len(header))

    results: List[Dict[str, Any]] = []
    wall_list: List[float] = []
    rate_list: List[float] = []
    speedup_list: List[float] = []
    any_error = False

    for case in suite:
        res = run_case(
            mode=args.mode,
            bin_path=bin_path,
            case=case,
            threads=threads,
            gpu_pct=args.gpu_pct,
            base_env=base_env,
            timeout_s=args.timeout_s,
        )
        # Use solver_time_s (excludes SSH RTT) when available and > 0; keep wall_s too.
        t_meas = float(res["solver_time_s"]) if float(res["solver_time_s"]) > 0.0 else float(res["wall_s"])
        res["bench_time_s"] = t_meas

        sp_str = "-"
        if case["id"] in baseline_map:
            b_row = baseline_map[case["id"]]
            b_t = float(b_row.get("bench_time_s", b_row.get("solver_time_s", b_row.get("wall_s", 0.0))))
            if b_t > 0.0 and t_meas > 0.0:
                sp = b_t / t_meas
                res["speedup_vs_baseline"] = sp
                speedup_list.append(sp)
                sp_str = "{:.3f}x".format(sp)
            # Flag any parity mismatch against baseline!
            if b_row.get("l1_hash") and res["l1_hash"] and b_row["l1_hash"] != res["l1_hash"]:
                res["parity_mismatch"] = True
                any_error = True
            if b_row.get("l1_covers") is not None and int(b_row["l1_covers"]) != int(res["l1_covers"]):
                res["parity_mismatch"] = True
                any_error = True
            if b_row.get("verdict") and res["verdict"] != b_row["verdict"]:
                res["parity_mismatch"] = True
                any_error = True

        if res["rc"] != 0 or res["verdict"] not in ("EMPTY", "SURVIVOR"):
            any_error = True
        else:
            wall_list.append(t_meas)
            if res["effective_nodes_per_sec"] > 0.0:
                rate_list.append(float(res["effective_nodes_per_sec"]))

        results.append(res)
        print(
            "{:<10s} {:>3d} {:>4d} {:>4d} {:>7.2f} {:>11d} {:>8.2f} {:>7d} {:>7d} {:>8s} {:>8s} {:>12s}".format(
                res["id"],
                res["k"],
                res["p"],
                res["nw"],
                t_meas,
                int(res["total_nodes"]),
                float(res["effective_nodes_per_sec"]) / 1e6,
                int(res["gpu_batches"]),
                int(res["l1_covers"]),
                str(res["verdict"]),
                sp_str,
                str(res["l1_hash"])[:12],
            ),
            flush=True,
        )

    geomean_wall_s = geometric_mean(wall_list)
    sum_wall_s = sum(wall_list)
    geomean_rate_ms = geometric_mean(rate_list) / 1e6 if rate_list else 0.0
    geomean_speedup = geometric_mean(speedup_list) if speedup_list else None

    print("-" * len(header))
    summary_line = "SUMMARY: sum_wall={:.2f}s geomean_wall={:.3f}s geomean_rate={:.2f}M/s".format(
        sum_wall_s, geomean_wall_s, geomean_rate_ms
    )
    if geomean_speedup is not None:
        summary_line += " geomean_speedup={:.3f}x".format(geomean_speedup)
    print(summary_line)

    payload: Dict[str, Any] = {
        "schema": "lr-bench-solver-1.5x-v1",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "mode": args.mode,
        "bin_path": bin_path,
        "host_os": platform.platform() if args.mode == "local" else args.mode,
        "threads": threads,
        "gpu_pct": args.gpu_pct,
        "base_env": base_env,
        "env_overrides": env_overrides,
        "baseline_path": args.baseline,
        "summary": {
            "cases_run": len(results),
            "cases_ok": len(wall_list),
            "sum_wall_s": sum_wall_s,
            "geomean_wall_s": geomean_wall_s,
            "geomean_effective_nodes_per_sec": geomean_rate_ms * 1e6,
            "geomean_speedup_vs_baseline": geomean_speedup,
        },
        "results": results,
    }
    if args.out:
        out_dir = os.path.dirname(os.path.abspath(args.out))
        if out_dir and not os.path.isdir(out_dir):
            os.makedirs(out_dir, exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as f:
            json.dump(payload, f, indent=2)
            f.write("\n")
        print("Saved JSON:", args.out)

    return 1 if any_error else 0


if __name__ == "__main__":
    sys.exit(main())
