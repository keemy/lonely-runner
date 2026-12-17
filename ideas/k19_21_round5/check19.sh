#!/bin/sh
set -eu
r=ideas/k19_21_round5
dir=$1
# Bind the successful single-region witness to the same tightened table used in synthesis.
sed -n '/^import /p' "$dir/TestRegion.lean" > "$dir/Reduced.lean"
sed '/^import /d' "$r/Cap.lean" >> "$dir/Reduced.lean"
sed -e '/^import /d' -e 's/GenumCapsN2_K19_R5.genumCaps18_n2_r5/LonelyRunner.RoundFive.table19/g' "$dir/TestRegion.lean" >> "$dir/Reduced.lean"
grep -q 'capFromList LonelyRunner.RoundFive.table19' "$dir/Reduced.lean"
/usr/bin/time -p lake env lean "$dir/Reduced.lean"
