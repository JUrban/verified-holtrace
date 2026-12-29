#!/bin/bash
# Keep the instrumented copy separate from the HOL Light proof builds.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
if ! test -f replay-hol/INSTALLED-HOLTrace; then
    mkdir -p replay-hol
    git -C hol-light archive HEAD | tar xf - -C replay-hol
    (cd holtrace-20261122 && python3 install-worker install "$base/replay-hol")
    make -C replay-hol
fi
test -x replay-hol/ocaml-hol
cmp holtrace-20261122/holtrace_restore.ml replay-hol/holtrace_restore.ml
if ! cmp -s holtrace-20261122/holtrace_save.ml replay-hol/holtrace_save.ml; then
    cat holtrace-20261122/{dynarray,holtrace_save}.ml | cmp - replay-hol/holtrace_save.ml
fi
