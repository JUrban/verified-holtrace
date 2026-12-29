#!/bin/bash
# Prepare and measure a single native proof. All three tools here are unverified.
set -euo pipefail
cd "$(dirname "$0")/.."
export CPU=${CPU:-18}
tools=build/holtrace-20261122
full=build/joined.50
small=build/fermat-pruned.50
ulimit -v 46137344
ulimit -s 262144
tmp=$(mktemp build/single.XXXXXXXX)
trap 'rm -f "$tmp"' EXIT
case "$1" in
    join)
        segments=(build/flt/run/seg.*.50)
        grep -q ' last$' build/flt/run/seg.manifest
        test "${#segments[@]}" = "$(wc -l <build/flt/run/seg.manifest)"
        taskset -c "$CPU" build/join-fermat "${segments[@]}" >"$tmp"
        mv "$tmp" "$full"
        sha256sum "$full"
        ;;
    prune)
        taskset -c "$CPU" "$tools/holtrace-prune" FERMAT_LAST_THEOREM <"$full" >"$tmp"
        test "$(tail -1 "$tmp")" = '/!FERMAT_LAST_THEOREM'
        test "$(LC_ALL=C grep -c '^X' "$tmp")" = 3
        mv "$tmp" "$small"
        sha256sum "$small"
        ;;
    verify-pruned)
        python3 benchmark/run.py "$tools/holtrace-verify" "$small" >"$tmp"
        mv "$tmp" build/single-pruned.json
        ;;
    verify-full)
        python3 benchmark/run.py "$tools/holtrace-verify" "$full" >"$tmp"
        mv "$tmp" build/single-full.json
        ;;
    verify)
        python3 benchmark/run.py "$tools/holtrace-verify" "$small" "$full" >"$tmp"
        mv "$tmp" build/single-c.json
        ;;
    *) echo 'expected join, prune, verify-pruned, verify-full or verify' >&2; exit 2 ;;
esac
