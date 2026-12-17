#!/bin/sh
set -eu
d=$1
for np in 18,139,144 18,229,602 18,233,740 19,173,204 19,241,687 20,167,155 20,241,435 18,307,1428 19,311,1377 20,317,1196; do
  n=${np%%,*}; p=${np#*,}; p=${p%,*}; total=${np##*,}
  for pc in 52 56 60 63 48 57 51 47; do
    si=$((total*pc/100))
    for t in stock both; do
        res=$("$d/$t" "$n" "$p" --threads 1 --no-gpu --timeout-ms 1150 --shard "$si/$total" 2>/dev/null)
        echo "$n $p $si/$total $t $res"
    done
  done
done
