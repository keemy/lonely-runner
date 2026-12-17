#!/bin/sh
set -eu
d=$1
mode=$2
bp=$3
br=$4
idx=$5
shift 5
o="$d/r_${mode}_${bp}_${br}_$idx"
mkdir -p "$o"
N2_DEBUG=1 sh ideas/k19_21_round5/probe.sh "$o" 19 535 "$bp:$br:$mode:0:0:$idx" --caps-mod GenumCapsN2_K19_R5_729 --caps-ident genumCaps18_n2_r5_729 --cap-override 5,10=729 --ge 3:1/1000,3:1/200,4:1/100 "$@"
