#!/bin/sh
set -eu
d=$1
python3 ideas/k19_21_round7/cover.py "$d"
rustc --edition=2024 -C panic=abort -O -Awarnings "$d/cover/main.rs" -o "$d/branch"
