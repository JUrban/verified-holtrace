#!/bin/bash
# Export the request with a fresh HOL Light and the stock HOLTrace tools.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
work=$(mktemp -d "$base/request-flt.XXXXXXXX")
echo "HOL Light export logs in $work"
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
mkdir "$work/hol"
git -C hol-light archive 18bf208633d206f69a63d7691630ed5ade0626fb | tar xf - -C "$work/hol"
(cd holtrace-20261122 && python3 install-worker install+hashtt "$work/hol")
make -C "$work/hol" >"$work/make.log" 2>&1
cd "$work"
env PATH="$work/hol:$PATH" EDITOR=env LINE_EDITOR=env \
    "$base/holtrace-20261122/holtrace-save" >save.log 2>&1 <"$base/../tests/fermat-request.ml"
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' save.log; then
    exit 1
fi
test "$(tail -1 holtrace-*.50)" = '/!REQUEST_FLT'
"$base/holtrace-20261122/holtrace-prune" REQUEST_FLT <holtrace-*.50 >goals.50
mv goals.50 "$base/fermat-goals.50"
cd "$base"
sha256sum fermat-goals.50
