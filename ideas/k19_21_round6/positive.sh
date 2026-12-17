#!/bin/sh
set -eu
d=$1
export LR_GPU=0 LR_CPU_UTIL=100 LR_ORDERLY=4 LR_WGAIN=4 LR_WGAIN_ROUNDS=16 LR_BRANCH=4 LR_SHARD=0/1000000 LR_SPLIT_DEPTH=3 LR_WGAIN_WARM=1 R6_LIMIT=24 R6_WIDTH=0
for x in 0 64; do
  echo "iterations $x"
  R6_IT=$x "$d/probe" solve 11 151 2,2 --threads 1 --timeout-ms 3000 --max-survivors 100000
done
