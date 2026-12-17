#!/bin/sh
set -eu
d=$1
for job in '18 229 288/602' '19 241 350/687' '19 241 384/687' '20 241 204/435'; do
  set -- $job
  for t in stock hash hash stock; do
    res=$("$d/$t" "$1" "$2" --threads 1 --no-gpu --timeout-ms 9000 --shard "$3" 2>/dev/null)
    echo "$job $t $res"
    case $res in
      *TIMEOUT*) break;;
    esac
  done
done
