#!/bin/sh
set -eu
d=$1
mkdir -p "$d"
r=ideas/k19_21_round7
shift
for spec in "$@"; do
 k=${spec%%_*}
 br=${spec#*_}
 caps=
 case "$k" in
  19) target=${T19:-529.45} ;;
  20) target=${T20:-614.95}; for i in $(seq 9 19);do caps="${caps}${caps:+;}5,$i=329";done ;;
 esac
 if sh "$r/region.sh" "$d/$spec" "$k" "$target" "$br" --cap-override "$caps" --steps "${STEPS:-10}" --sig "${SIG:-4}" > "$d/$spec.log" 2>&1; then
    echo "PASS $spec"
 else
    echo "FAIL $spec"
 fi
 tail -2 "$d/$spec.log" | sed 's/ lean=.*//'
done
