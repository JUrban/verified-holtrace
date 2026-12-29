#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
base=$PWD/build
dir=$(mktemp -d "$base/cosim-XXXXXXXX")
echo "$dir"
cp -R "$base/s2n-bignum/." "$dir"
case "$*" in
    "") table=tests/forms.md ;;
    --sheet) table= ;;
    --mask) table=tests/forms-mask.md ;;
    --near) table=tests/forms-near.md ;;
    --fused) table=tests/forms-fused.md ;;
    --checker) table=tests/forms-checker.md ;;
    --quartet) table=tests/forms-quartet.md ;;
    --marker) table=tests/forms-marker.md ;;
    --refs) table=tests/forms-refs.md ;;
    --late) table=tests/forms-late.md ;;
    --frame) table=tests/forms-frame.md ;;
    *) exit 2 ;;
esac
if [[ $* == --sheet ]]; then
    python3 tests/sheet-probe.py "$dir/x86/x86-insns.ml"
    cp tests/cosim-sheet.ml "$dir/check.ml"
else
    python3 tests/forms.py "$@" "$dir/x86/x86-insns.ml" > "$dir/forms.md"
    cmp "$dir/forms.md" "$table"
    cp tests/cosim.ml "$dir/check.ml"
fi
cd "$dir"
# Keep the upstream interpreter, state comparison, and native executor.
# Stop before its open-ended random campaign and supply only our cases.
sed '/^let run_random_simulation() =/,$d' x86/proofs/simulator.ml > simulator.ml
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith" LINE_EDITOR=env
unset S2N_BIGNUM_X86_64_EXECUTOR COSIM_RUN COSIM_RUN_ARGS COSIM_X86_STATE
printf '#load "unix.cma";;\nloadt "simulator.ml";;\nloadt "check.ml";;\n' | "$base/hol-light/hol.sh" > run.log 2>&1
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' run.log ||
   ! grep -aEx 'FORMS_CHECKED [1-9][0-9]*' run.log; then
    tail -25 run.log
    exit 1
fi
grep -a '^PASS ' run.log | cut -d' ' -f2 | sort | uniq -c
# Extract the actual decoded sequences, including multiline results.
awk '/^PASS / {show=1} show {print} /\]$/ {show=0}' run.log | sed -E 's/[[:space:]]+$//' > decoded.txt
