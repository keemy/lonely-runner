#!/bin/sh
set -eu
set -o pipefail
r=ideas/k19_21_round7
d=$1
for n in 19 20; do
 for v in ref pair; do
    sh "$r/hbuild.sh" "$d" "$v$n" bench "$v" "n$n"
 done
 for path in "$r"/inputs/f2-"$n"-*;do
    p=$(echo "$path"|cut -d- -f3)
    for v in pair ref ref pair;do
       "$d/$v$n" "$p" 1 "$((n-2))" "$path" |sed "s/^/$v,/"
    done
 done
done
