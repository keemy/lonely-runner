#!/bin/sh
set -eu
d=$1
for spec in 239-286 239-352 229-341 233-385; do
  for t in stock port; do
    result=$("$d/$t" 18 "${spec%-*}" --threads 4 --shard "${spec#*-}/100000" --timeout-ms 30000 --no-gpu 2>/dev/null)
    echo "$spec $t $result"
  done
done
