#!/bin/sh
set -eu
r=ideas/k19_21_round6
d=$1
echo 'p,item,variant,roots,us,hash,total,verdict'
for p in 239 229 233; do
  for t in single all; do
    "$d/$t" "$p" 2 16 "$r/inputs/c-$p-0" "$r/inputs/c-$p-37" "$r/inputs/c-$p-87" | awk -v v="$t" -F, 'BEGIN{OFS=","}{print $1,$2,v,$4,$6,$7,$8,$9}'
  done
done
