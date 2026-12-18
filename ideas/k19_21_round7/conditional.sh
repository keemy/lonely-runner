#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round7
shift
for arg in "$@"; do
 k=${arg%%-*}
 c=${arg#*-}
 mkdir -p "$d/$arg"
 case "$k" in
   20) goal=614.95;first=8;step=775:745 ;;
   19) goal=${T19:-529.45};first=9;step=655:618 ;;
 esac
 caps=
 for i in $(seq "$first" "$((k-1))");do caps="${caps}${caps:+;}5,$i=$c";done
 for i in 10 11;do
  z=$d/$arg/$i
  if sh "$r/region.sh" "$z" "$k" "$goal" "$step:1:0:0:$i" --cap-override "$caps" > "$z.log" 2>&1; then
    echo "PASS $arg $i"
  else
    echo "FAIL $arg $i"
  fi
  tail -2 "$z.log" | sed 's/ lean=.*//'
 done
done
