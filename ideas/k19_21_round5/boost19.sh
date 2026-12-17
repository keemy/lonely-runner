#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round5
for spec in 655:618:1:0:0:7; do
  for t in old cap; do
    case $t in
      old) set -- ;;
      cap) set -- --cap-override 5,10=729 ;;
    esac
    tag=$(echo "$spec"|tr : -)
    N2_DEBUG=1 BIN="$d/wmerge" sh "$r/probe.sh" "$d/b_${t}_$tag" 19 535 "$spec" --caps-mod GenumCapsN2_K19_R5 --caps-ident genumCaps18_n2_r5 "$@" >"$d/log_${t}_$tag" 2>&1
    tail -1 "$d/log_${t}_$tag"
  done
done
