#!/bin/sh
set -eu
r=ideas/k19_21_round7
d=$1
python3 "$r/hybrid.py" "$d" combined pair tail static
sed -n '/^fn cover_uncov_times(/,/^}$/p' tools/solver/src/bin/lr_hybrid.rs |sed 's/cover_uncov_times/stock_times/g' >> "$d/combined.rs"
sed 's/cover_uncov_times/stock_times/g' "$r/pair_test.inc" >> "$d/combined.rs"
cat "$r/guard.inc" >> "$d/combined.rs"
rustc --edition=2024 -Awarnings -O --test "$d/combined.rs" -o "$d/combined"
"$d/combined" --test-threads=1 --nocapture
