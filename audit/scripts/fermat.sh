#!/bin/bash
# Run upstream's segmented trace, C check, independent kernel replay and link check.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
export HOLTRACE_TARBALL="$base/holtrace-20261122.tar.gz"
work="${1:-flt}"
mkdir -p "$work"
work=$(realpath "$work")
cd Fermat
driver=holtrace/run_holtrace.sh
if [[ $(ocamlc -version) == 4.14.* ]]; then
    # The cut tracer needs reset and set in addition to the upstream
    # pre-5.2 compatibility module. Extend only the tracing copy.
    sed -e 's/5\.\[2-9\]\*/4.14.*|5.[2-9]*/' \
        -e '/^  run_installer "\$HTC"/i\  sed -i "/^end;;/i\\  let reset = clear\\n  let set a i x = if i < 0 || i >= a.len then invalid_arg \\"Dynarray.set\\" else Array.set a.arr i x" "$HTC/dynarray.ml"' \
        "$driver" > "$work/driver.sh"
    driver="$work/driver.sh"
fi
# Limit every process separately, including the two memory-intensive sessions.
ulimit -v 29360128
exec bash "$driver" "$base/hol-light" "$work"
