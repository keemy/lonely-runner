#!/bin/sh
set -eu
r=ideas/k19_21_round7
d=$1
modes="0-0"
for v in 104 108 112 120 124 132 21 22 23 24 25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 0;do modes="$modes $v-0";done
for np in 19-701 20-823; do
    sh "$r/sweep.sh" "$d" "$np" 10 '2 3 5 7 17 21' "$modes" > "$d/hold-$np.csv"
done
