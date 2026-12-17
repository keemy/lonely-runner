#!/bin/sh
set -eu
d=$1
out=$2
mkdir -p "$out"
for p in 229 239 191 233 251 293; do
  for i in 0 37 87; do
    awk -F, '{if(NF==16)n++; if(NF==17)m++; if(NR<=512 || (NF==16 && n<=2) || (NF==17 && m<=300))print}' "$d/c-$p-$i" > "$out/c-$p-$i"
  done
done
