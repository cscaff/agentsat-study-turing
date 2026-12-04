#!/bin/bash
# Run a list of experiments sequentially: each line of $1 is "description|cdcl options".
D=$(cd "$(dirname "$0")" && pwd)
while IFS='|' read -r desc opts; do
  [[ -z $desc || $desc == \#* ]] && continue
  python3 "$D/run.py" --record "$desc" -- $opts
done < "$1"
