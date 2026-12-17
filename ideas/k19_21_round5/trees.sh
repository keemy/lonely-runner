#!/bin/sh
# Regenerate parity-tree witnesses and check each tree term used by the Lean file.
set -eu
d=$1
r=ideas/k19_21_round5
mkdir -p "$d/lifts" "$d/ranges"
sed '/^fn main()/,$d' "$r/lifts.rs" > "$d/scan.inc"
cp "$r/uniform.rs" "$d/uniform.rs"
rustc --edition=2024 -O "$r/lifts.rs" -o "$d/lifts-bin"
"$d/lifts-bin" "$d/lifts" > "$d/lifts.csv"
cmp "$r/lifts.csv" "$d/lifts.csv"
for runner in deep except; do
  cat "$d/scan.inc" "$r/$runner.inc" > "$d/$runner.rs"
  rustc --edition=2024 -O "$d/$runner.rs" -o "$d/$runner"
  "$d/$runner" "$d/lifts" > "$d/$runner.txt"
done
cmp "$r/deep.txt" "$d/deep.txt"
rustc --edition=2024 -O -Awarnings "$d/uniform.rs" -o "$d/u"
"$d/u" "$d/ranges" > "$d/uniform.csv"
cmp "$r/uniform.csv" "$d/uniform.csv"
python3 - "$d" "$r" <<'PY'
import sys,re
from pathlib import Path
d,r=map(Path,sys.argv[1:])
src=(r/'TwoSteps.lean').read_text()
terms=re.findall(r'^private def (tr(?:ee)?)([USR]\d+(?:_\d+)?) : Tree \d+ := (.*)$',src,re.M)
assert len(terms)==35,len(terms)
for kind,tag,term in terms:
    folder='ranges' if kind=='tree' else 'lifts'
    expected=(d/folder/(tag+'.txt')).read_text().splitlines()[-1]
    assert term==expected,tag
print(f'All {len(terms)} tree terms match.')
PY
