#!/bin/bash
# Floor census batch runner. Usage: ideas/floor/run_batch.sh "n p chain tag" ...
# Screening runs only (W + O4 + LEAF), not certificates. Dumps survivors to ideas/floor/<tag>.txt
cd "$(dirname "$0")/../../tools/solver/target/release" || exit 1
D="$(cd ../../../../ideas/floor && pwd)"
TO=${TIMEOUT_MS:-120000}
for cfg in "$@"; do
  set -- $cfg
  LR_WSHIFT=1 LR_ORDERLY=4 LR_ORDERLY_LEAF=1 LR_DUMP_SURV="$D/$4.txt" \
    ./lr-solver solve "$1" "$2" "$3" --threads 14 --max-survivors 2000 --timeout-ms "$TO" \
    | grep -v "^  lp\|^LP" | cut -c1-300 | tee -a "$D/batch.log"
done
