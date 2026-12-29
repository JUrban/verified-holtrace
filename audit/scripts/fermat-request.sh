#!/bin/bash
# Export the requests with a fresh HOL Light and the stock HOLTrace tools.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
sources=("$base/../tests/fermat-request.ml")
names=(REQUEST_FLT)
out=fermat-goals.50
if [[ $# == 1 && $1 == --with-arithmetic ]]; then
    sources=("$base/../tests/arithmetic-requests.ml" "${sources[@]}")
    names+=(REQUEST_EXP_ADD REQUEST_MULT_ASSOC REQUEST_DISTRIB REQUEST_LE_ANTISYM
            REQUEST_LE_REFL REQUEST_ADD_ASSOC REQUEST_ADD_SYM)
    out=fermat-arithmetic.50
elif [[ $# == 1 && $1 == --keep-claims ]]; then
    out=fermat-goals-kept.50
elif (( $# )); then
    echo "usage: $0 [--with-arithmetic|--keep-claims]" >&2
    exit 1
fi
work=$(mktemp -d "$base/request-flt.XXXXXXXX")
echo "HOL Light export logs in $work"
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
mkdir "$work/hol"
git -C hol-light archive 18bf208633d206f69a63d7691630ed5ade0626fb | tar xf - -C "$work/hol"
(cd holtrace-20261122 && python3 install-worker install+hashtt "$work/hol")
make -C "$work/hol" >"$work/make.log" 2>&1
cd "$work"
cat "${sources[@]}" >requests.ml
env PATH="$work/hol:$PATH" EDITOR=env LINE_EDITOR=env \
    "$base/holtrace-20261122/holtrace-save" >save.log 2>&1 <requests.ml
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' save.log; then
    exit 1
fi
test "$(tail -1 holtrace-*.50)" = '/!REQUEST_FLT'
if [[ $out == fermat-goals-kept.50 ]]; then
    (cd "$base/.." && python3 scripts/task-prune.py "$work"/holtrace-*.50 REQUEST_FLT -o "$work/goals.50")
else
    "$base/holtrace-20261122/holtrace-prune" "${names[@]}" <holtrace-*.50 >goals.50
fi
mv goals.50 "$base/$out"
cd "$base"
sha256sum "$out"
