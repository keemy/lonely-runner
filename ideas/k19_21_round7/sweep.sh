#!/bin/sh
set -eu
d=$1
np=$2
rem=$3
ids=$4
modes=$5
r=ideas/k19_21_round7
mkdir -p "$d/$np-$rem"
echo 'n,p,task,rem,step,order,nodes,ns'
for i in $ids; do
    n=${np%-*}
    p=${np#*-}
    o="$d/$np-$rem/$i"
    first=1
    for v in $modes; do
        sh "$r/branch.sh" "$d" "$n" "$p" "$i" "$rem" "${v%-*}" "${v#*-}" > "$o.log" 2>"$o.err"
        grep -q '^EMPTY .*l1_covers=0 ' "$o.log" || { cat "$o.log" >&2;exit 1; }
        grep '^frontier ' "$o.err" > "$o.fr"
        if test $first = 1; then cp "$o.fr" "$o.ref"; first=0; else cmp "$o.fr" "$o.ref"; fi
        test "$(grep -c '^sample ' "$o.err")" = 1
        echo "$n,$p,$i,$rem,${v%-*},${v#*-},$(awk '/^sample /{print $2 "," $3}' "$o.err")"
    done
done
