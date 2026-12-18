#!/bin/sh
set -eu
d=$1
mkdir -p "$d"
shift
r=ideas/k19_21_round7
for spec in "$@"; do
 k=${spec%%_*}
 br=${spec#*_}
 target=$(echo "$br"|cut -d: -f2)
 case "$k" in
  20) first=9;last=19 ;;
  21) first=10;last=20 ;;
 esac
 caps=
 a=$first
 while test "$a" -le "$last"; do
    caps="${caps}${caps:+;}5,$a=329"
    a=$((a+1))
 done
 if sh "$r/region.sh" "$d/$spec" "$k" "$target" "$br" --cap-override "$caps" --ge 3:1/1000,3:1/200,4:1/100 --steps "${STEPS:-10}" --sig "${SIG:-4}" > "$d/$spec.log" 2>&1; then
    echo "PASS $spec"
 else
    echo "FAIL $spec"
 fi
 tail -2 "$d/$spec.log" | sed 's/ lean=.*//'
done
