#!/bin/bash
# usage: shard.sh n p chain N "idx list" timeout_s par tag ; each shard 1 thread; out: sh_tag.raw lines:
# idx status time_ms l1 lifts collected non_tight
B=/workspace/lr-ideas/work/r17/solver/target/release/lr-solver
unset LR_WSHIFT LR_SKIP_TIGHT LR_ORDERLY LR_ORDERLY_LEAF LR_SPLIT_DEPTH LR_SHARD
export LR_WSHIFT=1 LR_SKIP_TIGHT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_SPLIT_DEPTH=${SPLIT:-3}
n=$1;p=$2;st=$3;N=$4;IDX="$5";T=$6;P=$7;tag=$8
run(){ i=$1; o=$(LR_SHARD=$i/$N timeout $((T+30)) $B solve $n $p $st --threads 1 --max-survivors 1000 --timeout-ms ${T}000 2>&1)
 h=$(echo "$o"|grep -E "^(EMPTY|SURVIVOR|TIMEOUT)"|head -1); s=$(echo "$h"|grep -oE "^[A-Z]+")
 tm=$(echo "$h"|grep -oE "time=[0-9.]+"|cut -d= -f2); l1=$(echo "$h"|grep -oE "l1_covers=[0-9]+"|cut -d= -f2); lf=$(echo "$h"|grep -oE " lifts=[0-9]+"|cut -d= -f2)
 c=$(echo "$o"|grep -oE "total survivors collected: [0-9]+"|grep -oE "[0-9]+$"); nt=$(echo "$o"|grep -oE "non_tight=[0-9]+"|cut -d= -f2)
 [ "$s" = SURVIVOR ] && [ -z "$c" ] && c=1 && nt=1   # single survivor: with SKIP_TIGHT any survivor is non-tight
 ex=$(echo "$o"|grep -oE "example survivor[^]]*]"|head -1)
 echo "$i ${s:-CRASH} ${tm:-0} ${l1:-0} ${lf:-0} ${c:-0} ${nt:-0} $ex"; }
export -f run; export B n p st N T
echo $IDX | tr ' ' '\n' | xargs -P $P -I{} bash -c 'run {}' >> sh_$tag.raw
echo "### done $(date +%T)" >> sh_$tag.raw
