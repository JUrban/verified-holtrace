#!/bin/bash
# Time just the declaration loop. Use the same entry registers for both
# revisions. The test substitutes ret for the fall-through to rq_check.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
work=$(mktemp -d build/scan.XXXXXXXX)
trap 'rm -rf "$work"' EXIT
base=138acc6d6ac105af20cdcab8fb96870e7150dd67
git show "$base:src/sheet.S" >"$work/v1.S"
gcc -c "$work/v1.S" -o "$work/v1.o"
objcopy -j .text -O binary "$work/v1.o" "$work/v1.bin"
gcc -c src/sheet.S -o "$work/current.o"
objcopy -j .text -O binary "$work/current.o" "$work/current.bin"
echo "b892d007ad415509d0334089c102f7ef747b7abcf552f3c79bd1c1ad0fcc9085  $work/v1.bin" | sha256sum --check --quiet
gcc -O3 -Wall -Wextra -Werror -DOLD_SCAN="\"$work/v1.bin\"" \
    tests/sheet-scan.c tests/sheet-scan.S -o "$work/scan"
objcopy -j .text -O binary "$work/scan" "$work/text.bin"
python3 - "$work" <<'PY'
import hashlib
from pathlib import Path
import sys
root = Path(sys.argv[1])
code = (root/"text.bin").read_bytes()
for name in ("v1", "current"):
    raw = (root/(name+".bin")).read_bytes()
    assert code.count(raw+b"\xc3") == 1
    print(name, len(raw), hashlib.sha256(raw).hexdigest())
PY
if (( $# == 0 )); then set -- build/fermat-sparse.50; fi
sha256sum "$@"
"$work/scan" "$@"
