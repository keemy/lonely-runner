#!/bin/sh
set -eu
d=$1
mkdir -p "$d"
shift
for job in "$@"; do
   n=${job%%-*};a=${job%-*};a=${a#*-};cutoff=${job##*-}
   tools/genum/target/release/lr-genum cell --n "$n" --r 6 --a "$a" --gmin "$cutoff" --threads 2 --thmk --json-out "$d/r6-$job.json"
done
