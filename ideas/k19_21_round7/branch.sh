#!/bin/sh
set -eu
d=$1
n=$2
p=$3
id=$4
export LIMIT=$5 ARM=$6 ORDER=$7
export LR_GPU=0 LR_CPU_UTIL=100 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_WGAIN=4 LR_WGAIN_WARM=1 LR_BRANCH=4 LR_WGAIN_ROUNDS=16 LR_WGAIN_PATTAB=2 LR_SPLIT_DEPTH=3 LR_SHARD="$id/1000000" LR_WGAIN_STEP=1
"$d/branch" solve "$n" "$p" 2,2 --threads 1 --timeout-ms 12000 --max-survivors 100000
