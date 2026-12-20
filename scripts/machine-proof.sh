#!/bin/bash
# Two independent fresh processes for HT_START_TASK_MACHINE. The declaration
# recorder never opens a proof file. Both use the combined image specialization.
set -euo pipefail
cd "$(dirname "$0")/.."
base=$PWD/build
dir=$base/self
mkdir -p "$dir"
mode=$1
case "$mode" in
    signature) product=$dir/machine.raw ;;
    trace) product=$dir/machine.50 ;;
    *) exit 2 ;;
esac
if [[ -e "$product" || -e "$product.tmp" ]]; then
    echo "Output already exists. Use a fresh checkout for a new $mode run." >&2
    exit 1
fi
test "$(git -C build/hol-light rev-parse HEAD)" = 18bf208633d206f69a63d7691630ed5ade0626fb
test "$(git -C build/s2n-bignum rev-parse HEAD)" = 662afc22c16f59e8c75d58b126958dc07be496a3
git -C build/hol-light diff --exit-code HEAD
git -C build/s2n-bignum diff --exit-code HEAD
python3 scripts/wide.py --checker --prepare >"$dir/$mode.make" 2>&1
tree=$(sed -n '1s/^Wide build //p' "$dir/$mode.make")
test -d "$tree/build/s2n-bignum"
echo "Proof tree $tree"
out=$tree/build
echo "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f *$out/verified-holtrace.image" | sha256sum -c -
cmp "$out/typed-start.image" "$out/verified-holtrace.image"
for model in modelset semantics; do
    sed -e 's/\belement\b/ht_model_element/g' -e 's/\bch\b/ht_model_ch/g' \
        "$out/hol-light/Model/$model.ml" >"$out/$model.ml"
done
(cd "$out/s2n-bignum" && python3 ../../scripts/export-modules.py --typed)
export OCAMLPATH="$base/local" CAML_LD_LIBRARY_PATH="$base/local/zarith"
export HOLLIGHT_DIR=$tree/hol HOLLIGHT_USE_MODULE=0
unset HOLTRACE_SAVE
if [ "$mode" = signature ]; then
    cp -R --reflink=auto "$(realpath "$base/hol-light")" "$HOLLIGHT_DIR"
    cp scripts/machine-record.ml "$HOLLIGHT_DIR/"
    sed -i '/^loads "nets.ml";;/i loads "machine-record.ml";;' "$HOLLIGHT_DIR/hol_lib.ml"
    export HT_SIGNATURE=$product.tmp
    action='ht_write_declarations (Sys.getenv "HT_SIGNATURE") HT_START_TASK_MACHINE'
else
    scripts/prepare-replay.sh
    scripts/machine-index.sh "$base/replay-hol" "$HOLLIGHT_DIR"
    export CAML_LD_LIBRARY_PATH="$HOLLIGHT_DIR:$CAML_LD_LIBRARY_PATH"
    export HOLTRACE_SAVE=$product.tmp
    action='holtrace_nameonethm ("HT_START_TASK_MACHINE",HT_START_TASK_MACHINE); holtrace_stop()'
fi
cmp "$base/hol-light/fusion.ml" "$HOLLIGHT_DIR/fusion.ml"
# Keep the entire generic proof verbatim. Omit the later specialized
# corollaries so the last claim is the generic call. Retain the byte audit.
sed -n '1,/^let HT_START_MACHINE =/{ /^let HT_START_MACHINE =/!p; }
        /^let ht_check_start () =/,/same "\.\.\/typed.bin"; close_in ic;;/p' \
    "$tree/proof/startup_machine.ml" >"$tree/proof/self_entry.ml"
grep -q 'let HT_START_TASK_MACHINE =' "$tree/proof/self_entry.ml"
grep -q 'close_in ic;;' "$tree/proof/self_entry.ml"
cd "$out/s2n-bignum"
ulimit -s 262144
log=$dir/$mode.log
/usr/bin/time -v -o "$dir/$mode.time" "$HOLLIGHT_DIR/ocaml-hol" \
    -init "$HOLLIGHT_DIR/hol.ml" -I "$HOLLIGHT_DIR" >"$log" 2>&1 <<ML
loadt "../../scripts/time-needs.ml";;
loadt "../../proof/self_entry.ml";;
let () =
  if hyp HT_START_TASK_MACHINE <> [] || frees(concl HT_START_TASK_MACHINE) <> []
  then failwith "open result";
  $action;
  ht_check_start (); check_axioms ();
  print_endline "MACHINE_CHECKED";;
ML
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$log" ||
   ! grep -axE '(# *)?MACHINE_CHECKED' "$log"; then
    tail -40 "$log"
    exit 1
fi
mv "$product.tmp" "$product"
sha256sum "$product"
cat "$dir/$mode.time"
