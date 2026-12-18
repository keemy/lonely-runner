#!/bin/sh
set -eu
r=ideas/k19_21_round7
for dir in "$@"; do
  sed -n '/^import /p' "$dir/TestRegion.lean" > "$dir/Reduced.lean"
  cat "$r/Caps.lean" >> "$dir/Reduced.lean"
  sed -e '/^import /d' -e 's/GenumCapsN2_K21_R5.genumCaps20_n2_r5/LonelyRunner.RoundSeven.t21/g' -e 's/GenumCapsN2_K20_R5_589.genumCaps19_n2_r5_589/LonelyRunner.RoundSeven.t20/g' "$dir/TestRegion.lean" >> "$dir/Reduced.lean"
  grep -q 'capFromList LonelyRunner.RoundSeven.t2' "$dir/Reduced.lean"
  /usr/bin/time -p lake env lean "$dir/Reduced.lean"
done
