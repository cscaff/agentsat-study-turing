#!/bin/bash
# One-liner: regenerate Verilog / rebuild if sources changed, then run the testbench.
#   sim/sim.sh [tb options] file1.cnf.xz file2.cnf ...
#   MODULE=mysolver CLS=Solver2 sim/sim.sh ...   (simulate a variant)
#   TRACE=1 sim/sim.sh --trace /tmp/x.vcd small.cnf
#   sim/sim.sh --build-only
# Everything runs in the mrg-sandbox docker image; paths are mounted at the same location.
set -euo pipefail
IMG=${SIM_IMAGE:-ghcr.io/manhattanreasoning/mrg-sandbox@sha256:63d944155353a114e736cc6f73c03c4a6bdce96e38a29a24d24398729aa51fcd}
SIM=$(cd "$(dirname "$0")" && pwd)
ROOT=$(dirname "$SIM")
MODULE=${MODULE:-solver}; CLS=${CLS:-Solver}
BIN=$SIM/build/$MODULE.$CLS${TRACE:+.trace}/Vsolver
# rootless docker maps container root to us; otherwise run as our uid
USEROPT=(-u "$(id -u):$(id -g)")
docker info -f '{{.SecurityOptions}}' 2>/dev/null | grep -q rootless && USEROPT=()
declare -A SEEN=(["$ROOT:$ROOT"]=1)
MOUNTS=(-v "$ROOT:$ROOT")
[[ -d /srv/instances ]] && MOUNTS+=(-v /srv/instances:/srv/instances:ro)
addmount() { [[ -n ${SEEN[$1]:-} ]] || { SEEN[$1]=1; MOUNTS+=(-v "$1"); }; }
ARGS=()
for a in "$@"; do
  if [[ -e $a && $a != -* ]]; then
    p=$(realpath "$a"); ARGS+=("$p")
    case $p in "$ROOT"/*|/srv/instances/*) ;; *) d=$(dirname "$p"); addmount "$d:$d:ro";; esac
  else ARGS+=("$a"); fi
done
exec docker run --rm -i "${USEROPT[@]}" "${MOUNTS[@]}" -w "$ROOT" \
  -e MODULE="$MODULE" -e CLS="$CLS" -e TRACE="${TRACE:-}" -e FORCE="${FORCE:-}" "$IMG" \
  bash -c 'set -e; "$0"/build.sh; [[ ${1:-} == --build-only ]] && exit 0; exec "$0/build/$MODULE.$CLS${TRACE:+.trace}/Vsolver" "$@"' "$SIM" "${ARGS[@]}"
