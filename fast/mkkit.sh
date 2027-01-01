#!/bin/sh
# Pack what is needed to run the check elsewhere: mkkit.sh FILE.ls OUT.tar.zst
set -e; F=$(realpath "$1"); O=$(realpath -m "$2"); cd "$(dirname "$0")"; T=$(mktemp -d); K=$T/flt-check; mkdir $K
cp chk.c goal.h kern.h kdefs.h bench.py LICENSE-holtrace-opt kit/run.sh kit/README.md ../tests/fermat-goals.50 $K; cp "$F" $K/flt.ls; (cd $K; sha256sum flt.ls fermat-goals.50 > SHA256SUMS); chmod +x $K/run.sh
tar -C $T -cf - flt-check | zstd -q -f -12 -T8 -o "$O"; rm -r $T; ls -l "$O"
