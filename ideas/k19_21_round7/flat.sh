#!/bin/sh
set -eu
set -o pipefail
r=ideas/k19_21_round7
d=$1
for opt in pair flat;do
 extra=
 if test "$opt" = flat;then extra=static;fi
 sh "$r/hbuild.sh" "$d" "$opt" pair bench $extra
done
for p in 239 229 233;do
 for opt in pair flat flat pair; do
   "$d/$opt" "$p" 2 16 ideas/k19_21_round6/inputs/c-"$p"-*|sed "s/^/$opt,/"
 done
done
