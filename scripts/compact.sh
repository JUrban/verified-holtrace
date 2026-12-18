#!/bin/bash
# Keep the normal 24-bit build and its proof artefacts intact.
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
python3 - <<'PY'
from pathlib import Path
# In the proved variant the full table is still reserved. The machine
# addresses only the first 2^19 buckets. Collisions still compare keys.
for fn, changes in {
    'src/bind.S': [('high 24 bits', 'high 19 bits'), ('shr $40,', 'shr $45,')],
    'proof/bind.ml': [('0xe8;0x28;', '0xe8;0x2d;'), ('7c15) k) 40)', '7c15) k) 45)')],
    'tests/node.c': [('mult*k >> 40', 'mult*k >> 45')],
    'benchmark/intern.c': [('7c15) >> 40', '7c15) >> 45')],
}.items():
    path = Path(fn)
    source = path.read_text()
    for before, after in changes:
        if source.count(before) != 1:
            raise ValueError(f"{path}: missing or ambiguous {before!r}")
        source = source.replace(before, after)
    path.write_text(source)
PY
make -j2 test audit build/measure
make -j2 prove
CPU=${CPU:-18} python3 benchmark/eight.py >build/eight.json
CPU=${CPU:-18} python3 benchmark/nine.py >build/nine.json
CPU=${CPU:-18} python3 benchmark/nine.py --driver ten >build/ten.json
echo "Results $dest/build/eight.json $dest/build/nine.json $dest/build/ten.json"
