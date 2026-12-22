#!/bin/bash
# Export a small theorem with the standard HOLTrace tools after make setup.
# Keep the instrumented prover separate from the machine proof builds.
set -euo pipefail
case "$*" in ""|--goals|--multi) ;; *) echo "usage: $0 [--goals|--multi]" >&2; exit 2 ;; esac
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
if [[ ${1:-} == --multi ]]; then
    export_coin() (
        kind=$1
        mkdir "$work/$kind"
        cd "$work/$kind"
        env EDITOR=env LINE_EDITOR=env "$base/holtrace-20261122/holtrace-save" \
            >save.log 2>&1 <"$base/../tests/coin-$kind.ml"
        if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' save.log; then
            exit 1
        fi
        test "$(grep -ac '^/.*COIN_' holtrace-*.50)" = 2
        mv holtrace-*.50 "$work/coin-$kind.50"
    )
    export_coin proof &
    proof_pid=$!
    export_coin goals &
    goals_pid=$!
    status=0
    wait "$proof_pid" || status=1
    wait "$goals_pid" || status=1
    if ((status)); then exit 1; fi
    mv "$work"/coin-{proof,goals}.50 "$out/"
    cd "$out"
    sha256sum coin-{proof,goals}.50
    exit 0
fi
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
if [[ $# == 1 ]]; then
    # A separate, fresh HOL Light session requests the theorem as an X
    # record. No CHEAT_TAC result is available to the proof exporter.
    mkdir "$work/request"
    (
        cd "$work/request"
        env EDITOR=env LINE_EDITOR=env "$base/holtrace-20261122/holtrace-save" \
            >save.log 2>&1 <"$base/../tests/goals.ml"
        if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' save.log; then
            exit 1
        fi
        test "$(tail -1 holtrace-*.50)" = '/!REQUEST'
        mv holtrace-*.50 "$out/goals.50"
    )
    (cd "$out" && sha256sum goals.50)
fi
cd "$out"
sha256sum raw.50 pruned.50 retained.50
