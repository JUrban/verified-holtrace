#!/bin/bash
# Optional benchmark, separate from the HOL Light proof builds.
set -euo pipefail
cd "$(dirname "$0")/.."
pin=1ce3c4022c41517228c66d61cee6a4ee4918d174
compiler=d26f9e97934b50a8eead34c28a94229bc8dcfc7d58129c7abce90087eb180a1b
test "$(uname -m)" = x86_64
mkdir -p build
cd build
if [[ ! -d candle/.git ]]; then
    git init -q candle
    git -C candle remote add origin https://github.com/CakeML/candle.git
    git -C candle fetch --depth=1 origin "$pin"
    git -C candle checkout -q --detach FETCH_HEAD
fi
cd candle
test "$(git rev-parse HEAD)" = "$pin"
git diff --exit-code HEAD
mkdir -p candle/build
tarball=candle/build/cake-x64.tar.gz
if [[ ! -f $tarball ]]; then
    curl -fsSL --retry 3 https://cakeml.org/regression/artefacts/3755/cake-x64.tar.gz -o "$tarball.tmp"
    mv "$tarball.tmp" "$tarball"
fi
echo "$compiler  $tarball" | sha256sum -c -
# Run the pinned build recipe with its download replaced by our checked archive.
recipe=$(mktemp ./candle-build-XXXXXX)
trap 'rm -f "$recipe"' EXIT
sed '/^curl -fOL /d' build-instructions.sh >"$recipe"
bash "$recipe"
sha256sum candle/build/cake
