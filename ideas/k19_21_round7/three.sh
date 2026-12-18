#!/bin/sh
set -eu
r=ideas/k19_21_round7
d=$1
sh "$r/hbuild.sh" "$d" raw3 three
sh "$r/hbuild.sh" "$d" recur3 three pair tail
for i in "$r"/inputs/f3-*; do
   spec=${i##*/f3-}
   np=${spec%-*}
   x=$(tr -d ' []' < "$i")
   for v in recur3 raw3 raw3 recur3;do
      row=$("$d/$v" "${np%-*}" "${np#*-}" "$x")
      echo "$v,$row"
   done
done
