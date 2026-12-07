#!/bin/bash
# Board sweep: tools/sweep.sh OUTFILE "chunk1 names" "chunk2 names" ...  (BOARD_SOLVER etc. pass through)
# Appends result lines to OUTFILE; each board UNSAT is cross-checked with pysat in the background.
cd "$(dirname "$0")/.." || exit 1
OUT=$1; shift
for chunk in "$@"; do
  log=$(mktemp /tmp/sweep.XXXX.log)
  BOARD_INSTANCES="$chunk" timeout 7200 mrg run tools/board_run.py > "$log" 2>&1
  echo "# chunk exit $? : $chunk" >> "$OUT"
  grep -E "^MRB|result=ERROR" "$log" >> "$OUT"
  grep -q "board: released" "$log" || { echo "# WARNING: no release seen, running mrg reset" >> "$OUT"; mrg reset >> "$OUT" 2>&1; }
  for n in $(grep -E "result=UNSAT" "$log" | cut -d' ' -f1); do
    (~/venv/bin/python tools/check_unsat.py "$n" 1800 >> "$OUT" 2>&1 &)
  done
done
echo "# SWEEP DONE" >> "$OUT"
