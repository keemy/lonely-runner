#!/bin/sh
set -eu
d=$1
shift
mkdir -p "$d"
for spec in "$@"; do
   n=${spec%-*}
   a=${spec#*-}
   tools/genum/target/release/lr-genum cell --n "$n" --r 5 --a "$a" --gmin "${GMIN:-330}" --threads 3 --thmk --json-out "$d/g$spec.json"
done
