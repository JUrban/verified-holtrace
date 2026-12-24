#!/bin/bash
# Proof-producing reference checker for small traces. The paths never
# enter OCaml source. Accept only after HOL checks both closed theorems.
set -euo pipefail
expect=
if [[ ${1:-} == --expect ]]; then
    [[ ${2:-} =~ ^(0|[1-9][0-9]*)$ ]] || { echo "expected a request count" >&2; exit 2; }
    expect=$2
    shift 2
fi
if [[ ${1:-} == -- ]]; then shift; fi
if (( $# < 2 )); then
    echo "usage: $0 [--expect N] goals.50 proof.50 [proof2.50 ...]" >&2
    exit 2
fi
root=$(cd "$(dirname "$0")/.." && pwd)
base=$root/build
work=$(mktemp -d "$base/requests.XXXXXXXX")
echo "HOL Light log in $work/log" >&2
for path in "$@"; do
    [[ -f $path && -r $path ]] || { echo "cannot read $path" >&2; exit 111; }
    realpath -z -- "$path"
done >"$work/paths"
cd "$base"
export HT_REQUEST_PATHS="$work/paths" OCAMLPATH="$base/local"
export CAML_LD_LIBRARY_PATH="$base/local/zarith" LINE_EDITOR=env
"$base/hol-light/hol.sh" >"$work/log" 2>&1 <<'HOL'
loadt "../proof/request_compute.ml";;
let ht_run_inputs () =
  let paths = String.split_on_char '\000' (ht_fixture (Sys.getenv "HT_REQUEST_PATHS")) in
  let files = map ht_fixture (butlast paths) in
  let th = ht_request_run (hd files) (tl files) in
  let result = rand(concl th) in
  let closed t = hyp t = [] && frees(concl t) = [] in
  if not (closed th) then failwith "open evaluation";
  if result = `NONE:num option` then (check_axioms(); print_endline "REQUESTS_REJECTED")
  else
    let sound = ht_request_prove th in
    if not (closed sound) then failwith "open soundness theorem";
    check_axioms();
    print_thm th; print_newline(); print_thm sound; print_newline();
    print_endline ("REQUESTS_PROVED "^string_of_num(dest_numeral(rand result)));;
ht_run_inputs();;
HOL
if grep -aE '(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)' "$work/log" >&2; then
    exit 111
fi
if grep -aqEx '(# *)?REQUESTS_REJECTED' "$work/log"; then
    echo "rejected" >&2
    exit 100
fi
count=$(sed -nE 's/^(# *)?REQUESTS_PROVED ([0-9]+)$/\2/p' "$work/log")
[[ $count =~ ^[0-9]+$ ]] || { echo "no closed HOL Light result" >&2; exit 111; }
if [[ -n $expect && $count != "$expect" ]]; then
    echo "expected $expect requests, proved $count" >&2
    exit 2
fi
echo "proved $count requests in HOL Light"
