#!/bin/bash
# Install the pinned task without overwriting an independent regeneration.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd benchmark/self && sha256sum --strict -c task.sha256)
mkdir -p build/self
tmp=$(mktemp -d build/self/.task-XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
zstd -dc benchmark/self/machine.task.zst >"$tmp/machine.task"
echo "133573c2fc5ec523938b845be60c7449a54b01251637232232908c3b3ea43146  $tmp/machine.task" | sha256sum -c -
cp benchmark/self/machine.{json,goal} "$tmp/"
for f in machine.task machine.json machine.goal; do
    if [[ -e build/self/$f ]]; then
        cmp "$tmp/$f" "build/self/$f"
    else
        mv "$tmp/$f" "build/self/$f"
    fi
done
