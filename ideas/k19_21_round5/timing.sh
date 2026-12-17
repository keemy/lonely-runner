#!/bin/sh
set -eu
d=$1
shift
for tag in "$@"; do
  for t in orig wide wide orig; do
    file="$d/${t}_$tag/TestRegion.lean"
    echo "$t $tag $(wc -c <"$(dirname "$file")/test_region.cert" | tr -d ' ')"
    /usr/bin/time -p lake env lean "$file"
  done
done
