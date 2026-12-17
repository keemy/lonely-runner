#!/bin/sh
set -eu
r=ideas/k19_21_round5
dir=$1
mkdir -p "$dir"
cp tools/solver/src/bitset.rs tools/solver/src/math.rs "$r/root.rs" "$dir/"
sed '/^\/\/\/ Knuth importance-sampled lift-cost/,$d' tools/solver/src/knuth.rs > "$dir/knuth.rs"
rustc --edition=2024 -O "$dir/root.rs" -o "$dir/root"
