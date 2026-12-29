#!/bin/bash
# Produce one standalone proof with ATG's untrusted plain-kernel tracer.
# Save both the expensive load and the input to holtrace-prune.
set -euo pipefail
cd "$(dirname "$0")/.."
b=$PWD/build
tools=$b/holtrace-20261122
case "$*" in
    Beal|Beal-cuts) dir=Beal; file=check_fermat; target=BEAL_FERMAT_DIRECT ;;
    ABC) dir=ABC; file=check; target=ABC_ABC ;;
    RH) dir=RH; file=check; target=RH_MAIN_RIEMANN_HYPOTHESIS ;;
    H10) dir=H10; file=check_undecidability; target=H10Q_NOT_DELTA1 ;;
    *) echo "usage: $0 Beal|Beal-cuts|ABC|RH|H10" >&2; exit 2 ;;
esac
test -x "$tools/holtrace-prune" && test -d "$b/local/zarith" || {
    echo 'Run make setup first.' >&2
    exit 2
}
make build/join-fermat
work=$(mktemp -d "$b/atg-$1.XXXXXXXX")
echo "Work directory $work"
cd "$work"
checkout() {
    git init -q "$1"
    git -C "$1" fetch -q --depth=1 "https://github.com/$2.git" "$3"
    git -C "$1" checkout --detach -q FETCH_HEAD
    test "$(git -C "$1" rev-parse HEAD)" = "$3"
}
checkout ATG hol-light-family/ATG 2d23aa93afd961ca44e1eeb23c82df4419a9e749
checkout hol jrh13/hol-light c5a0d88b2d138039a37a7656c879bacaaab98c5c
cp -R "$tools" tracer
python3 -I ATG/holtrace/plain_tracer.py ATG/holtrace/holtrace_save_cut.ml tracer/holtrace_save.ml
# Extend the pre-5.2 Dynarray shim for the cut tracer, including uncut mode.
sed -i '/^end;;/i\  let reset = clear\n  let set a i x = if i < 0 || i >= a.len then invalid_arg "Dynarray.set" else Array.set a.arr i x' tracer/dynarray.ml
export HOLLIGHT_DIR=$work/hol HOLLIGHT_DEBUG_INFO=0 HOLTRACE_SAVE=$work/full.50
export OCAMLPATH=$b/local CAML_LD_LIBRARY_PATH=$b/local/zarith
unset HOLLIGHT_USE_MODULE HOLTRACE_CUT_MB HOLTRACE_CUT_HARD_MB HOLTRACE_CUT_COMPACT
(cd tracer && python3 install-worker install "$HOLLIGHT_DIR")
if [[ $1 != Beal ]]; then
    cp ATG/holtrace/holtrace_loader.ml hol/
    sed -i '/^loads "holtrace_save.ml";;/a loads "holtrace_loader.ml";;' hol/hol_lib.ml
    grep -qx 'loads "holtrace_loader.ml";;' hol/hol_lib.ml
    export HOLTRACE_SAVE=$work/seg HOLTRACE_CUT_MB=50 HOLTRACE_CUT_HARD_MB=150
fi
make -C hol >make.log 2>&1 || { tail -12 make.log; exit 1; }
cat >trace.ml <<DRIVER
#use "hol.ml";;
loadt "$dir/$file.ml";;
#use "$work/label.ml";;
DRIVER
# The OCaml -init file itself is parsed before the HOL Light syntax
# extension is loaded. Read uppercase theorem identifiers only afterwards.
cat >label.ml <<DRIVER
holtrace_nameonethm("$target",$target);;
holtrace_stop();;
print_endline "ATG_TRACE_DONE";;
DRIVER
ulimit -s 262144
(cd ATG && /usr/bin/time -v "$HOLLIGHT_DIR/ocaml-hol" -init "$work/trace.ml" -I "$HOLLIGHT_DIR" </dev/null) >run.log 2>&1
grep -aE 'ATG_TRACE_DONE|hypotheses of the theorem|axioms of the session|Elapsed' run.log
grep -aq 'ATG_TRACE_DONE' run.log
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)|@@HOLTRACE-FATAL|^@@FE .*ok=false' run.log; then
    exit 1
fi
if [[ $1 != Beal ]]; then
    "$b/join-fermat" --target "$target" seg.*.50 >full.50 2>join.log
    tail -1 join.log
fi
grep -a "^/.*$target\$" full.50 | tail -1
"$tools/holtrace-prune" "$target" <full.50 >pruned.50
"$tools/holtrace-verify" <pruned.50
sha256sum pruned.50
echo "Standalone file $work/pruned.50"
