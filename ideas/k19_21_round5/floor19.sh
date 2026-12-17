#!/bin/sh
set -eu
d=$1
which_case=$2
r=ideas/k19_21_round5
case "$which_case" in
  old) set -- ;;
  cap) set -- --cap-override 5,10=729 ;;
  cut) set -- --cap-override 5,10=729 --ge 3:1/200,4:1/100,5:1/50 ;;
  split) set -- --cap-override 5,10=729 --region-split 535:11:0.975,0.9875,1 ;;
esac
N2_DEBUG=1 BIN="$d/wmerge" sh "$r/probe.sh" "$d/try_$which_case" 19 535 535.9:535:0:1:1:11 --caps-mod GenumCapsN2_K19_R5 --caps-ident genumCaps18_n2_r5 "$@"
