#!/bin/sh
# Independent production single-region request, using the Round 4 caps unless overridden.
set -eu
out=$1 k=$2 floor=$3 region=$4
shift 4
case "$k" in
 19) caps="649 649 649 699 699 699 752 792"; ge=3:1/200,4:1/100; first=11 ;;
 20) caps="589 589 589 589 589 589 589 589 589"; ge=3:1/200; first=11 ;;
 21) caps="494 539 539 539 539 539 539 539 539 539 539"; ge=3:1/200; first=10 ;;
esac
spec=
for c in $caps; do
  spec="${spec}${spec:+;}5,$first=$c"
  first=$(( first+1 ))
done
mkdir -p "$out"
"${BIN:-tools/n2synth/target/release/lr-n2-synth}" --k "$k" --b-target "$floor" --ge "$ge" --threads 1 --cap-override "$spec" --single-region "$region" --out-dir "$out" "$@"
