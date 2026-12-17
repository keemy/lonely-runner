#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round6
mkdir -p "$d/plain"
python3 "$r/cover.py" "$d/plain"
sed 's/velocity\[i\]\*3\/4+delta\*16/delta*16/' "$d/plain/solver/solver.rs" > "$d/plain/test"
grep -Fq 'velocity[i]=delta*16' "$d/plain/test"
mv "$d/plain/test" "$d/plain/solver/solver.rs"
rustc --edition=2024 -Awarnings -O -C panic=abort "$d/plain/solver/main.rs" -o "$d/plain/probe"
sh "$r/nodes.sh" "$d/plain"
