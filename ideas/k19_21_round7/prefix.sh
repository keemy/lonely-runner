#!/bin/sh
set -eu
d=$1
python3 ideas/k19_21_round7/prefix.py "$@"
rustc --edition=2024 -C overflow-checks=on -O -Awarnings "$d/prefix.rs" -o "$d/prefix"
(cd "$d" && ./prefix)
