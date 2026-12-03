#!/bin/bash
# Per-work-item adaptive lift chain (emulation of a per-cover ×2/×3 choice; screening only).
# usage: SPLIT=4 adaptive.sh n p N "items" T_s  ; tries chains in order, moving to the next chain only for items that SURVIVE.
# Default ladder: 2^6 -> 2^5*3 -> 2^6*3 -> 2^6*3^2. Items that TIMEOUT stay TIMEOUT (inconclusive), not escalated.
n=$1;p=$2;N=$3;IDX="$4";T=$5
LADDER=${LADDER:-"2,2,2,2,2,2 2,2,2,2,2,3 2,2,2,2,2,2,3 2,2,2,2,2,2,3,3"}
todo="$IDX"
for ch in $LADDER; do
  [ -z "$todo" ] && break
  tag=ad_${n}_${p}_$(echo $ch|tr , x); ./R20_shard.sh $n $p $ch $N "$todo" $T ${PAR:-1} $tag
  todo=$(awk '$2=="SURVIVOR"{printf "%s ",$1}' sh_$tag.raw)
  echo "chain $ch: survivors-> next: [$todo]" >> ad_${n}_${p}.log
done
