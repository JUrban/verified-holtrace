#!/bin/bash
# Benchmark the complete first segment and its closure under all exported names.
set -euo pipefail
cd "$(dirname "$0")/.."
export CPU=${CPU:-18}
src=build/flt/run/seg.0001.50
dst=build/first-pruned.50
tools=build/holtrace-20261122
grep -q '^SEG 1 .* imports=0 ' build/flt/run/seg.manifest
taskset -c "$CPU" "$tools/holtrace-prune" <"$src" >"$dst"
taskset -c "$CPU" "$tools/holtrace-prune" <"$dst" | cmp - "$dst"
python3 benchmark/run.py "$tools/holtrace-verify" "$src" "$dst" >build/segment.json
