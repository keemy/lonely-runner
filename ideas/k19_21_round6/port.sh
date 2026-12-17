#!/bin/sh
set -eu
r=ideas/k19_21_round6
d=$1
sh "$r/build.sh" "$d" port live col one two
rustc --edition=2024 -Awarnings -O --test "$d/port.rs" -o "$d/tests-port"
"$d/tests-port" --test-threads=1
for pi in 239-286 239-352 229-341 233-385; do
    "$d/port" 18 "${pi%-*}" --threads 1 --shard "${pi#*-}/100000" --timeout-ms 20000 --no-gpu
done
