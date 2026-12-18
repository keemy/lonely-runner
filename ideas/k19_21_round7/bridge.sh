#!/bin/sh
set -eu
d=$1;r=ideas/k19_21_round7
mkdir -p "$d"
for first in 312 199;do
 caps="5,8=$first;5,9=312"
 for i in $(seq 10 19);do caps="$caps;5,$i=199";done
 for i in 10 11;do
  tag=$first-$i
  if sh "$r/region.sh" "$d/$tag" 20 614.95 "775:745:1:0:0:$i" --cap-override "$caps" > "$d/$tag.log" 2>&1;then
    echo "PASS $tag"
  else
    echo "FAIL $tag"
  fi
  grep '^actual' "$d/$tag.log"|sort|uniq -c
  tail -1 "$d/$tag.log"|sed 's/ lean=.*//'
 done
done
