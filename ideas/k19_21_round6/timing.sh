#!/bin/sh
set -eu
d=$1
r=ideas/k19_21_round6
sh "$r/build.sh" "$d" ref
sh "$r/build.sh" "$d" col
sh "$r/build.sh" "$d" single col one
sh "$r/build.sh" "$d" all col one two
echo 'variant,p,item,len,roots,multi,us,hash,total,verdict,example'
for k in 239 229 191 233 251 293; do
  for t in ref col single single col ref; do
    "$d/$t" "$k" 300 17 "$r/inputs/c-$k-0" "$r/inputs/c-$k-37" "$r/inputs/c-$k-87" | sed "s/^/$t,/"
  done
done
for k in 239 229 233; do
  for t in ref all all ref; do
    "$d/$t" "$k" 2 16 "$r/inputs/c-$k-0" "$r/inputs/c-$k-37" "$r/inputs/c-$k-87" | sed "s/^/$t,/"
  done
done
for k in 239 229; do
  for t in ref all all ref; do
    "$d/$t" "$k" 512 0 "$r/inputs/c-$k-37" "$r/inputs/c-$k-87" | sed "s/^/$t,/"
  done
done
