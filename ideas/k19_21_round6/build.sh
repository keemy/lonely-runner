#!/bin/sh
set -eu
r=ideas/k19_21_round6
d=$1
t=$2
python3 "$r/make.py" "$@"
rustc --edition=2024 -Awarnings -O -C panic=abort "$d/$t.rs" -o "$d/$t"
