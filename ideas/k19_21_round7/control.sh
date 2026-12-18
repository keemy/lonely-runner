#!/bin/sh
set -eu
d=$1
for a in 0 16 34 37 39; do
 echo "$a"
 sh ideas/k19_21_round7/branch.sh "$d" 11 151 0 24 "$a" 0 2>/dev/null
done
