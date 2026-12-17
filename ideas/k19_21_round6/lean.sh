#!/bin/sh
set -eu
d=$1
shift
for i in "$@"; do
  for t in default split split default; do
    o="$d/$t$i"
    echo "$t $i $(wc -c < "$o/test_region.cert")"
    /usr/bin/time -p lake env lean "$o/TestRegion.lean"
  done
done
