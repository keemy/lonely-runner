#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round7
mkdir -p "$d/diagnose"
cp -R tools/n2synth/src "$d/diagnose/"
sed -i '' 's/|sm, dc, max_rds| solve_cell_boost(\(.*\)),/|sm, dc, max_rds| {let c=solve_cell_boost(\1); if c.is_none(){eprintln!("actual r={r} a={} d={dc} max_rds={max_rds}",n-sm);} c},/' "$d/diagnose/src/solver.rs"
grep -q 'actual r=' "$d/diagnose/src/solver.rs"
rustc --edition=2024 -Awarnings -O -C panic=abort "$d/diagnose/src/main.rs" -o "$d/dbg"
BIN="$d/dbg" sh "$r/switch.sh" "$d/diag" 20_775:745:1:0:0:10 19_655:618:1:0:0:10 20_775:745:1:0:0:11 19_655:618:1:0:0:11
for v in "$d/diag/"*.log;do basename "$v";grep '^actual' "$v"|sort|uniq -c;done
