#!/bin/sh
set -eu
r=ideas/k19_21_round7
d="$1/overflow"
mkdir -p "$d"
python3 "$r/prefix.py" "$d" "$r/orbits/g18-18.json"
python3 "$r/overflow.py" "$d"
rustc --edition=2024 -C overflow-checks=on -O -Awarnings "$d/prefix.rs" -o "$d/prefix"
(cd "$d" && ./prefix >/dev/null)
