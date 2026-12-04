#!/bin/bash
# Build the Verilator simulator. Runs INSIDE the mrg-sandbox container (sim.sh calls it).
# Env: MODULE (default solver), CLS (default Solver), TRACE=1 for VCD support, FORCE=1 to rebuild.
# Output: sim/build/<MODULE>.<CLS>[.trace]/Vsolver
set -euo pipefail
export PATH=/opt/oss-cad-suite/bin:$PATH
SIM=$(cd "$(dirname "$0")" && pwd)
ROOT=$(dirname "$SIM")
MODULE=${MODULE:-solver}; CLS=${CLS:-Solver}
TAG=$MODULE.$CLS${TRACE:+.trace}
B=$SIM/build/$TAG
mkdir -p "$B"
# Rebuild when any repo-root .py, sim/*.py/cpp/sh, or the settings change.
STAMP=$( (echo "$TAG"; cat "$ROOT"/*.py "$SIM"/tb.cpp "$SIM"/gen_verilog.py "$SIM"/build.sh) | sha1sum | cut -c1-40)
if [[ -z "${FORCE:-}" && -x $B/Vsolver && -f $B/stamp && $(cat "$B/stamp") == "$STAMP" ]]; then
  exit 0
fi
rm -f "$B/stamp"
echo "build: $TAG (generating verilog)" >&2
python3 "$SIM/gen_verilog.py" -o "$B/solver.v" --module "$MODULE" --cls "$CLS"
TFLAGS=()
[[ -n "${TRACE:-}" ]] && TFLAGS=(--trace)
grep -q "output.*dbg_st" "$B/solver.v" && TFLAGS+=(-CFLAGS -DPROF)
echo "build: verilating" >&2
verilator --cc --exe --build -j "$(nproc)" -O3 --x-assign fast --x-initial fast --noassert \
  -Wno-fatal -Wno-lint -Wno-style -Wno-UNOPTFLAT "${TFLAGS[@]}" \
  --top-module solver_top --prefix Vsolver -Mdir "$B/obj_dir" -o "$B/Vsolver" \
  -CFLAGS "-O2 -march=x86-64-v2" -LDFLAGS "-static-libstdc++ -static-libgcc" \
  "$SIM/tb.cpp" "$B/solver.v" > "$B/build.log" 2>&1 || { tail -30 "$B/build.log" >&2; exit 1; }
echo "$STAMP" > "$B/stamp"
echo "build: done $B/Vsolver" >&2
