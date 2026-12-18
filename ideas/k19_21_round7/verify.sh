#!/bin/sh
set -eu
r=ideas/k19_21_round7
export PYTHONDONTWRITEBYTECODE=1
python3 "$r/audit.py"
python3 "$r/summary.py" "$r/held.log"
python3 "$r/summary.py" "$r/static.log"
python3 "$r/compare.py" "$r/transfer.csv"
python3 "$r/compare.py" "$r/flat.csv"
python3 "$r/score.py" "$r"/depth-*.csv
for a in Lists Caps Wall Wide Low Charge;do lake env lean "$r/$a.lean";done
