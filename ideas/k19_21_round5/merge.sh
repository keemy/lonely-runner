#!/bin/sh
set -eu
r=ideas/k19_21_round5
d=$1
mkdir -p "$d/wide"
cp tools/n2synth/src/*.rs "$d/wide/"
sed -e 's/1.35 \* (new_min_dc/10000.0 * (new_min_dc/g' -e 's/(m_sm - new_min_sm) <= 2/(m_sm - new_min_sm) <= 20/g' "$d/wide/solver.rs" >"$d/changed"
mv "$d/changed" "$d/wide/solver.rs"
rustc --edition=2024 -Awarnings -C panic=abort -O "$d/wide/main.rs" -o "$d/wmerge"
if test "${2:-}" = build-only; then exit 0; fi
for spec in 623:621.5:0:1:1:22 623:621.5:0:1:1:11 775:745:1:0:0:8 623:621.5:0:1:1:5; do
  for kind in orig wide; do
    if test "$kind" = orig; then BIN=; else BIN="$d/wmerge"; fi
    out="$d/${kind}_$(echo "$spec"|tr : -)"
    BIN=$BIN sh "$r/probe.sh" "$out" 20 621.5 "$spec" --caps-mod GenumCapsN2_K20_R5_589 --caps-ident genumCaps19_n2_r5_589
  done
done
