#!/bin/sh
set -eu
r=ideas/k19_21_round7
d=$1
shift
for opt in live "$@"; do
  sh "$r/hbuild.sh" "$d" "cli$opt" $(echo "$opt"|tr '-' ' ')
done
for pi in 239-275 239-286 239-297 239-308 239-330 239-352 229-341 229-363 233-374 233-385 233-407 233-484 239-363 229-319 233-418; do
    for opt in live "$@" $(printf '%s\n' "$@"|tail -r) live; do
        x=$("$d/cli$opt" 18 "${pi%-*}" --threads 1 --shard "${pi#*-}/100000" --timeout-ms 20000 --no-gpu 2>"$d/$pi.err")
        echo "$pi $opt $x"
    done
done
