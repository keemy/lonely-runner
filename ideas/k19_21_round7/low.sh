#!/bin/sh
set -eu
d=$1;r=ideas/k19_21_round7
mkdir -p "$d"
for cap in 549 368 349;do
  caps="5,8=349;5,9=368"
  for i in $(seq 10 18);do caps="$caps;5,$i=$cap";done
  for i in 10 11;do
    tag=$cap-$i
    if sh "$r/region.sh" "$d/$tag" 19 529.45 "655:618:1:0:0:$i" --cap-override "$caps" > "$d/$tag.log" 2>&1;then
       echo "PASS $tag"
    else
       echo "FAIL $tag"
    fi
    grep '^actual' "$d/$tag.log" |sort|uniq -c
    tail -1 "$d/$tag.log"|sed 's/ lean=.*//'
  done
done
