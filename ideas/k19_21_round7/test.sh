#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round7
shift
python3 "$r/hybrid.py" "$d" test pair "$@"
cat "$r/pair_test.inc" >> "$d/test.rs"
rustc --edition=2024 -Awarnings -O --test "$d/test.rs" -o "$d/test"
"$d/test" --test-threads=1 --nocapture
