#!/bin/sh
set -eu
out=$1
k=$2
bound=$3
spec=$4
shift 4
case "$k" in
  19) mod=GenumCapsN2_K19_R5_729; name=genumCaps18_n2_r5_729; ge=3:1/1000,3:1/200,4:1/100; set -- --cap-override 5,10=729 "$@" ;;
  20) mod=GenumCapsN2_K20_R5_589; name=genumCaps19_n2_r5_589; ge=3:1/1000,3:1/200,4:1/100 ;;
  21) mod=GenumCapsN2_K21_R5; name=genumCaps20_n2_r5; ge= ;;
esac
N2_DEBUG=1 sh ideas/k19_21_round5/probe.sh "$out" "$k" "$bound" "$spec" --caps-mod "$mod" --caps-ident "$name" --ge "$ge" "$@"
