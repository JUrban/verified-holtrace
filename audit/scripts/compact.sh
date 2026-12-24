#!/bin/bash
# Keep the normal adaptive build and its proof artefacts intact.
# Replay the same machine proofs in an independent build directory.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=$(mktemp -d "$PWD/build/compact-XXXXXXXX")
echo "Compact build $dest"
cp -R Makefile src tests proof scripts benchmark "$dest/"
mkdir "$dest/build"
for name in hol-light holtrace-20261122 local; do
    test -d "build/$name"
    ln -s "$PWD/build/$name" "$dest/build/$name"
done
cp -R --reflink=auto build/s2n-bignum "$dest/build/"
cd "$dest"
python3 scripts/buckets.py 19
make -j2 test audit build/measure
make -j2 prove
CPU=${CPU:-18} python3 benchmark/eight.py >build/eight.json
CPU=${CPU:-18} python3 benchmark/nine.py >build/nine.json
CPU=${CPU:-18} python3 benchmark/nine.py --driver ten >build/ten.json
echo "Results $dest/build/eight.json $dest/build/nine.json $dest/build/ten.json"
