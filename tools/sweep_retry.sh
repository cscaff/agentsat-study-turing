#!/bin/bash
# tools/sweep_retry.sh OUTFILE "chunk names" ...  Like sweep.sh, but on 502/connection failures it
# makes sure the board is released (retrying mrg reset), waits 10 min and reruns the instances of
# the chunk that still have no result, up to 6 retries per chunk.
cd "$(dirname "$0")/.." || exit 1
OUT=$1; shift
release() {
  for i in 1 2 3 4 5 6 7 8 9 10; do
    mrg status 2>&1 | grep -q "don't hold a board" && return 0
    mrg reset >/dev/null 2>&1; sleep 60
  done
  echo "# WARNING: board still held after 10 reset attempts" >> "$OUT"
}
for chunk in "$@"; do
  todo=$chunk
  for attempt in 0 1 2 3 4 5 6; do
    log=$(mktemp /tmp/sweep.XXXX.log)
    BOARD_INSTANCES="$todo" timeout 7200 mrg run tools/board_run.py > "$log" 2>&1
    rc=$?
    echo "# chunk exit $rc attempt $attempt : $todo" >> "$OUT"
    grep -E "^MRB" "$log" | grep -v "result=ERROR" >> "$OUT"
    for n in $(grep -E "result=UNSAT" "$log" | cut -d' ' -f1); do
      (~/venv/bin/python tools/check_unsat.py "$n" 1800 >> "$OUT" 2>&1 &)
    done
    grep -q "board: released" "$log" || release
    left=""
    for n in $todo; do grep -qE "^$n(\.cnf\.xz)? result=(SAT|UNSAT|TIMEOUT|UNKNOWN|REJECTED|BAD)" "$log" || left="$left $n"; done
    todo=${left# }
    [ -z "$todo" ] && break
    if grep -qE "ConnectionError|502|Bad Gateway|HTTPError|WebSocket" "$log"; then
      echo "# transient failure, $todo left; retry in 10 min" >> "$OUT"; sleep 600
    else
      echo "# non-transient failure, giving up on: $todo ($(grep -iE 'error' "$log" | tail -1 | cut -c1-150))" >> "$OUT"; break
    fi
  done
done
echo "# RERUN DONE" >> "$OUT"
