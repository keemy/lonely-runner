#!/bin/sh
set -eu
d=$1
id=$2
ge=$3
name=$4
shift 4
sh ideas/k19_21_round5/probe.sh "$d/$name$id" 20 621.5 "623:621.5:0:1:1:$id" --caps-mod GenumCapsN2_K20_R5_589 --caps-ident genumCaps19_n2_r5_589 --ge "$ge" "$@"
