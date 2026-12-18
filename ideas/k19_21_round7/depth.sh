#!/bin/sh
set -eu
r=ideas/k19_21_round7
d=$1
for np in 19-701 20-823; do
 sh "$r/sweep.sh" "$d" "$np" 11 '8 9 10 11 12 13 14 15' '0-0 16-0 34-0 37-0 39-0 0-0' > "$d/depth-$np.csv"
done
