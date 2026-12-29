#!/bin/bash
# Compare the two streaming engines on the same standalone HOLTrace file.
# Only the Fermat case has an independent statement here.
set -euo pipefail
if [[ $# != 2 || ! -f $2 ]]; then
    echo "usage: $0 Beal|Beal-cuts|ABC|RH|H10 proof.50" >&2
    exit 2
fi
proof=$(realpath -- "$2")
cd "$(dirname "$0")/.."
empty=$(mktemp)
trap 'rm -f "$empty"' EXIT
case $1 in
    Beal|Beal-cuts) spec=tests/fermat-goals.50; count=1 ;;
    ABC|RH|H10) printf 'HOLTrace 1\n' >"$empty"; spec=$empty; count=0 ;;
    *) echo "unknown experiment" >&2; exit 2 ;;
esac
export LC_ALL=C
sha256sum "$proof" "$spec"
tail -1 "$proof" | cut -c1-120
build/holtrace-20261122/holtrace-verify <"$proof"
for exe in build/diagnose-goals-small build/holtrace-goals-large; do
    echo "$exe --stream --expect $count"
    status=0
    /usr/bin/time -f 'seconds=%e peak_kib=%M' "$exe" --stream --expect "$count" "$spec" "$proof" || status=$?
    echo "exit $status"
    if [[ $status != 0 && ($exe != build/diagnose-goals-small || $status != 100) ]]; then
        exit "$status"
    fi
done
