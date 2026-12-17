#!/bin/sh
set -eu
d=$1
python3 ideas/k19_21_round6/cover.py "$d"
rustc --edition=2024 -Awarnings -O -C panic=abort "$d/solver/main.rs" -o "$d/probe"
