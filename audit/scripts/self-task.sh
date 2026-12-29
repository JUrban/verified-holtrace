#!/bin/bash
# Install the pinned task without overwriting an independent regeneration.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-release}" in
    release) data=benchmark/self; dir=build/self ;;
    deep) data=benchmark/self/deep; dir=build/self-deep ;;
    *) exit 2 ;;
esac
(cd "$data" && sha256sum --strict -c task.sha256)
mkdir -p "$dir"
tmp=$(mktemp -d "$dir/.task-XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
zstd -dc "$data/machine.task.zst" >"$tmp/machine.task"
expected=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["task_sha256"])' "$data/machine.json")
echo "$expected  $tmp/machine.task" | sha256sum -c -
cp "$data"/machine.{json,goal} "$tmp/"
for f in machine.task machine.json machine.goal; do
    if [[ -e $dir/$f ]]; then
        cmp "$tmp/$f" "$dir/$f"
    else
        mv "$tmp/$f" "$dir/$f"
    fi
done
