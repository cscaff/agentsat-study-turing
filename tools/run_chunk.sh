#!/bin/bash
# tools/run_chunk.sh OUTFILE QUEUEFILE [N]: one board chunk that stays under the 2 h command limit.
# Takes up to N (default 6) instances from QUEUEFILE (space/newline separated), runs them
# (BOARD_SOLVER etc. pass through), appends results to OUTFILE, puts instances without a result
# back at the front of the queue, appends board UNSATs to QUEUEFILE.checks, then commits and pushes.
# Clock/solver: BOARD_MHZ=78 BOARD_SOLVER=solver19a tools/run_chunk.sh ... (passed to board_run.py).
# A transient failure (502/connection) is retried within this command only if time allows.
cd "$(dirname "$0")/.." || exit 1
OUT=$1; Q=$2; N=${3:-6}
DEADLINE=$(( $(date +%s) + 6900 ))
all=($(cat "$Q")); todo="${all[*]:0:N}"; rest="${all[*]:N}"
release() {
  for i in 1 2 3 4 5; do
    mrg status 2>&1 | grep -q "don't hold a board" && return 0
    for id in $(mrg status 2>&1 | grep -oE '^ +[0-9a-f]{8} ' | tr -d ' '); do mrg reset "$id" >/dev/null 2>&1; done
    sleep 30
  done
  echo "# WARNING: board still held after 5 reset attempts" >> "$OUT"
}
release  # a late board assignment from an earlier failed run may still be held
attempt=0
while [ -n "$todo" ]; do
  left_s=$(( DEADLINE - $(date +%s) - 300 ))
  need=$(( $(echo $todo | wc -w) * 1010 + 300 ))
  [ $left_s -lt 600 ] && break
  log=$(mktemp /tmp/sweep.XXXX.log)
  BOARD_INSTANCES="$todo" timeout $left_s mrg run tools/board_run.py > "$log" 2>&1
  rc=$?
  echo "# chunk exit $rc attempt $attempt : $todo" >> "$OUT"
  grep -E "^MRB" "$log" | grep -v "result=ERROR" >> "$OUT"
  grep -E "result=UNSAT" "$log" | cut -d' ' -f1 >> "$Q.checks"
  grep -q "board: released" "$log" || release
  left=""
  for n in $todo; do grep -qE "^$n(\.cnf\.xz)? result=(SAT|UNSAT|TIMEOUT|UNKNOWN|REJECTED|BAD)" "$log" || left="$left $n"; done
  todo=${left# }
  [ -z "$todo" ] && break
  attempt=$((attempt + 1))
  if ! grep -qE "ConnectionError|502|Bad Gateway|HTTPError|WebSocket" "$log" || [ $attempt -gt 6 ]; then
    echo "# failure (not retried): $todo: $(grep -iE 'error' "$log" | tail -1 | cut -c1-150)" >> "$OUT"; break
  fi
  # retry here only if the wait plus the remaining runs fit in this command
  if [ $(( DEADLINE - $(date +%s) - 300 )) -gt $(( 600 + $(echo $todo | wc -w) * 1010 + 300 )) ]; then
    echo "# transient failure, retry in 10 min: $todo" >> "$OUT"; sleep 600
  else
    echo "# transient failure, deferred to next command: $todo" >> "$OUT"; break
  fi
done
sleep 60; release  # catch a board assigned late after a failed request
echo $todo $rest > "$Q"
git add "$OUT" tools/run_chunk.sh tools/board_run.py tools/check_unsat.py
git commit -q -m "board sweep v18: chunk results

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>" -- "$OUT" tools/run_chunk.sh tools/board_run.py tools/check_unsat.py
git push -q origin main 2>/dev/null || { git pull -q --rebase --autostash origin main && git push -q origin main; }
echo "queue left: $(wc -w < "$Q")"; [ -s "$Q.checks" ] && echo "checks pending: $(cat "$Q.checks")"; true
