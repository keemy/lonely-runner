#!/bin/sh
set -eu
r=ideas/k19_21_round7
d=$1
shift
mkdir -p "$d"
sh "$r/prefix.sh" "$d" "$@" > "$d/margins.csv"
python3 "$r/replay.py" "$d" "$d/margins.csv" "$@"
/usr/bin/time -p lake env lean "$d/Cores.lean"
