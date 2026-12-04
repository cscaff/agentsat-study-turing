#!/bin/bash
# Run experiments sequentially: each line of $1 is "description|cdcl options".
# Extra run.py args via $RUNARGS (e.g. RUNARGS="--cand --seeds 1,2,3,4").
D=$(cd "$(dirname "$0")" && pwd)
while IFS='|' read -r desc opts; do
  [[ -z $desc || $desc == \#* ]] && continue
  python3 "$D/run.py" $RUNARGS --record "$desc" -- $opts
done < "$1"
