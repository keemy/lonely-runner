#!/bin/sh
set -eu
d=$1
python3 ideas/k19_21_round5/hybrid.py "$d"
for t in stock hash both; do
  rustc -C panic=abort --edition=2024 -O -Awarnings "$d/prefix_$t.rs" -o "$d/prefix_$t"
done
echo n,p,kind,microseconds,nodes,hash,census,tree
for np in 18,139 18,229 18,233 19,173 19,241 20,167 20,241 18,307 19,311 20,317; do
  for t in stock hash both both hash stock; do
    out=$("$d/prefix_$t" "${np%,*}" "${np#*,}" --threads 1 --no-gpu --timeout-ms 5000 --shard 0/100000 2>/dev/null)
    case "$out" in
      '{'*) echo "no 100k prefix for $np" >&2; break ;;
      *) echo "$np,$t,$out";;
    esac
  done
done
