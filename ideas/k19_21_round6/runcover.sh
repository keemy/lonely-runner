#!/bin/sh
set -eu
d=$1
n=$2
p=$3
i=$4
export LR_GPU=0 LR_CPU_UTIL=100 LR_ORDERLY=4 LR_WGAIN=4 LR_WGAIN_ROUNDS=16 LR_BRANCH=4 LR_SHARD="$i/1000000" LR_SPLIT_DEPTH=3 LR_WGAIN_WARM=1
export R6_LIMIT=$5 R6_WIDTH=$6 R6_IT=$7
"$d/probe" solve "$n" "$p" 2,2 --threads 1 --timeout-ms "${8:-5000}"
