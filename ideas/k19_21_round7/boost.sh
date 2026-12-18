#!/bin/sh
set -eu
d=$1
mkdir -p "$d"
shift
r=ideas/k19_21_round7
for spec in "$@"; do
 k=${spec%%_*}
 br=${spec#*_}
 case "$k" in
  20) target=614.95; first=${LO:-9};last=19 ;;
  21) target=708.88; first=10;last=20 ;;
 esac
 for t in old cap; do
    caps=
    a=$first
    while test "$t" = cap && test "$a" -le "$last"; do
        caps="${caps}${caps:+;}5,$a=329"
        a=$((a+1))
    done
    tag="$spec-$t"
    if sh "$r/region.sh" "$d/$tag" "$k" "$target" "$br" --cap-override "$caps" > "$d/$tag.log" 2>&1; then
       echo "PASS $tag"
    else
       echo "FAIL $tag"
    fi
    tail -2 "$d/$tag.log" | sed 's/ lean=.*//'
 done
done
