#!/bin/bash
# Export the requests with a fresh HOL Light and the stock HOLTrace tools.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
source="$base/../tests/real-requests.ml"
names=(REQUEST_REAL_ADD_SYM REQUEST_REAL_ADD_LID REQUEST_REAL_MUL_SYM REQUEST_REAL_ABS_POS)
out=real-requests.50
work=$(mktemp -d "$base/request-real.XXXXXXXX")
echo "HOL Light export logs in $work"
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
mkdir "$work/hol"
# Match the library definitions in Bernstein's hol_lib.50. Leave the HOL
# Light checkout used for the machine proof untouched.
cache="$base/goals-hol-3.1"
pin=37af947830f04a0dbd68b141b8148b63ae7c313c
if [[ $# == 1 && $1 == --current ]]; then
    # The revision used in the checker proof has different binders.
    cache="$base/hol-light"
    pin=18bf208633d206f69a63d7691630ed5ade0626fb
    out=real-current.50
elif [[ $# != 0 ]]; then
    echo "usage: scripts/real-requests.sh [--current]" >&2
    exit 1
fi
if [[ ! -d $cache/.git ]]; then git init -q "$cache"; fi
if ! git -C "$cache" cat-file -e "$pin^{commit}" 2>/dev/null; then
    git -C "$cache" fetch --depth=1 https://github.com/jrh13/hol-light.git "$pin"
fi
git -C "$cache" archive "$pin" | tar xf - -C "$work/hol"
(cd holtrace-20261122 && python3 install-worker install+hashtt "$work/hol")
make -C "$work/hol" >"$work/make.log" 2>&1
cd "$work"
cp "$source" requests.ml
env PATH="$work/hol:$PATH" EDITOR=env LINE_EDITOR=env \
    "$base/holtrace-20261122/holtrace-save" >save.log 2>&1 <requests.ml
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' save.log; then
    exit 1
fi
test "$(grep -ac '^/!REQUEST_REAL_' holtrace-*.50)" = 4
"$base/holtrace-20261122/holtrace-prune" "${names[@]}" <holtrace-*.50 >goals.50
test "$(grep -ac '^X' goals.50)" = 7  # three standard axioms and four requests
mv goals.50 "$base/$out"
cd "$base"
sha256sum "$out"
