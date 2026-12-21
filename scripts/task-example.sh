#!/bin/bash
# Export a small theorem with the standard HOLTrace tools after make setup.
# Keep the instrumented prover separate from the machine proof builds.
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
out=$base/task-example
mkdir -p "$out"
work=$(mktemp -d "$out/run.XXXXXXXX")
echo "HOL Light build and session logs in $work"
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
mkdir "$work/hol"
git -C hol-light archive 18bf208633d206f69a63d7691630ed5ade0626fb | tar xf - -C "$work/hol"
(cd holtrace-20261122 && python3 install-worker install+hashtt "$work/hol")
make -C "$work/hol" >"$work/make.log" 2>&1
export PATH="$work/hol:$PATH"
cd "$work"
env EDITOR=env LINE_EDITOR=env "$base/holtrace-20261122/holtrace-save" >save.log 2>&1 <<'ML'
let TASK_ADD_ZERO = prove
 (`!task_n:num. task_n + 0 = task_n`, REWRITE_TAC[ADD_CLAUSES]);;
holtrace_nameonethm ("TASK_ADD_ZERO",TASK_ADD_ZERO);;
holtrace_stop();;
ML
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' save.log; then
    exit 1
fi
mv holtrace-*.50 raw.50
# The final label must point to the newest theorem, even before pruning.
test "$(tail -1 raw.50)" = '/!TASK_ADD_ZERO'
"$base/holtrace-20261122/holtrace-prune" TASK_ADD_ZERO <raw.50 >pruned.50
cd "$base/.."
python3 scripts/task-prune.py "$work/raw.50" TASK_ADD_ZERO -o "$work/retained.50"
mv "$work"/{raw,pruned,retained}.50 "$out/"
cd "$out"
sha256sum raw.50 pruned.50 retained.50
