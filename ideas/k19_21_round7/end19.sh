#!/bin/sh
set -eu
r=ideas/k19_21_round7
d=$1
shift
mkdir -p "$d"
caps="5,8=${A8:-349}"
caps="$caps;5,9=${A9:-${CUT:-368}}"
for i in $(seq 10 18); do caps="$caps;5,$i=${CUT:-368}";done
for spec in "$@";do
 if sh "$r/region.sh" "$d/$spec" 19 "${GOAL:-529.45}" "$spec" --cap-override "$caps" --sig "${SIG:-4}" --steps "${STEPS:-10}" >"$d/$spec.log" 2>&1; then
   echo "PASS $spec"
 else
   echo "FAIL $spec"
 fi
 tail -2 "$d/$spec.log" | sed 's/ lean=.*//'
done
