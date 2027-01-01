#!/bin/sh
# Pack what is needed to run the check elsewhere, in a directory OUT: mkkit.sh FILE.ls OUT.tar.zst
set -e; F=$(realpath "$1"); O=$(realpath -m "$2"); cd "$(dirname "$0")"; T=$(mktemp -d); N=$(basename "$O" .tar.zst); K=$T/$N; mkdir $K
cp chk.c goal.h kern.h kdefs.h bench.py LICENSE-holtrace-opt kit/run.sh kit/README.md FORMAT.md ../tests/fermat-goals.50 $K; cp "$F" $K/flt.ls; (cd $K; sha256sum flt.ls fermat-goals.50 > SHA256SUMS); chmod +x $K/run.sh
git log -1 --format="sources of commit %h" -- chk.c goal.h kern.h kdefs.h > $K/VERSION
tar -C $T -cf - "$N" | zstd -q -f -12 -T8 -o "$O"; rm -r $T; ls -l "$O"
