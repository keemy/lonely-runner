#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round6
for spec in 1-655-618 1-655-654.75 1-654-653 0-654-653 1-644-618 1-655-618-high 1-654-653-high; do
    mode=${spec%%-*}
    rest=${spec#*-}
    bp=${rest%%-*}
    br=${rest#*-}
    br=${br%-high}
    set --
    case "$spec" in *-high) set -- --steps 18 --sig 8;; esac
    for i in 10 11; do
        echo "$spec $i"
        if sh "$r/wall.sh" "$d/$spec" "$mode" "$bp" "$br" "$i" "$@" > "$d/check.log" 2>&1; then
          tail -2 "$d/check.log" | sed 's/ lean=.*//'
        else
          grep 'ERROR: Failed to close region' "$d/check.log"
        fi
    done
done
