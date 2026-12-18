#!/bin/sh
set -eu
r=ideas/k19_21_round7
for dir in "$@"; do
  sed -n '/^import /p' "$dir/TestRegion.lean" > "$dir/Reduced.lean"
  cat "$r/${TABLE:-Wall}.lean" >> "$dir/Reduced.lean"
  sed -e '/^import /d' -e 's/GenumCapsN2_K19_R5_729.genumCaps18_n2_r5_729/LonelyRunner.RoundSeven.t19/g' "$dir/TestRegion.lean" >> "$dir/Reduced.lean"
  grep -q 'capFromList LonelyRunner.RoundSeven.t19' "$dir/Reduced.lean"
  /usr/bin/time -p lake env lean "$dir/Reduced.lean"
done
