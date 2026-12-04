#!/bin/bash
# Build the model with g++ inside the mrg-sandbox image (no compiler on the host);
# the static binary runs directly on the host.  Output: ${OUT:-/tmp/model/cdcl}
set -euo pipefail
IMG=${SIM_IMAGE:-ghcr.io/manhattanreasoning/mrg-sandbox@sha256:63d944155353a114e736cc6f73c03c4a6bdce96e38a29a24d24398729aa51fcd}
D=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-/tmp/model/cdcl}
mkdir -p "$(dirname "$OUT")"
USEROPT=(-u "$(id -u):$(id -g)")
docker info -f '{{.SecurityOptions}}' 2>/dev/null | grep -q rootless && USEROPT=()
docker run --rm "${USEROPT[@]}" -v "$D:$D:ro" -v "$(dirname "$OUT"):/out" "$IMG" \
  g++ -O2 -march=x86-64-v2 -static -Wall -o "/out/$(basename "$OUT")" "$D/cdcl.cpp"
