#!/bin/sh
set -eu
r=ideas/k19_21_round6
d=$1
sh "$r/build.sh" "$d" live col one two
sh "$r/build.sh" "$d" stock live
for pi in 239-275 239-286 239-297 239-308 239-330 239-352 229-341 229-363 233-374 233-385 233-407 233-484; do
    for kind in stock live live stock; do
        x=$("$d/$kind" 18 "${pi%-*}" --threads 1 --shard "${pi#*-}/100000" --timeout-ms 20000 --no-gpu 2>/dev/null)
        echo "$pi $kind $x"
    done
done
