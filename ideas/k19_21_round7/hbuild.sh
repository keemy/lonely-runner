#!/bin/sh
set -eu
d=$1
name=$2
python3 ideas/k19_21_round7/hybrid.py "$@"
rustc --edition=2024 -C panic=abort -O -Awarnings "$d/$name.rs" -o "$d/$name"
