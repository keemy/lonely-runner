#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round5
sed '/^fn main() {/,$d' "$d/stock.rs" > "$d/census.rs"
cat "$r/census.inc" >> "$d/census.rs"
rustc --edition=2024 -O -Awarnings "$d/census.rs" -o "$d/census"
"$d/census"
