#!/bin/sh
set -eu
r=ideas/k19_21_round6
d=$1
echo 'n,p,task,rem,it,frontiers,status,nodes,time_ms'
for np in 19-701 20-823; do
  n=${np%-*}
  p=${np#*-}
  rem=9
  if test "$n" = 20; then rem=10; fi
  for i in 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 38 39 40; do
    for t in 0 24 64; do
        sh "$r/runcover.sh" "$d" "$n" "$p" "$i" "$rem" 1 "$t" 10000 > "$d/out" 2>"$d/nf$t"
        if test "$t" != 0; then cmp "$d/nf0" "$d/nf$t"; fi
        echo "$n,$p,$i,$rem,$t,$(wc -l < "$d/nf$t" | tr -d ' '),$(awk 'NR==1{gsub("cover_nodes=","",$10);gsub("time=|ms","",$9);print $1 "," $10 "," $9}' "$d/out")"
    done
  done
done
