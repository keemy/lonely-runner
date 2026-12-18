#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round7
shift
mkdir -p "$d"
for goal in "$@"; do
 for cap in stock 699;do
  for i in 10 11;do
    tag=$goal-$cap-$i
    x=
    if test "$cap" = 699;then x='5,17=699;5,18=699';fi
    if sh "$r/region.sh" "$d/$tag" 19 "$goal" "655:618:1:0:0:$i" --cap-override "$x" > "$d/$tag.log" 2>&1;then
       echo "PASS $tag"
    else
       echo "FAIL $tag"
    fi
    tail -1 "$d/$tag.log"|sed 's/ lean=.*//'
  done
 done
done
