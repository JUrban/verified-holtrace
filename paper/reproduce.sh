#!/usr/bin/env bash
(
set -eu
git clone -q ./verified-holtrace regenerate
cd regenerate
git checkout -q --detach a636f236b123dbb12b2444fcba726f950b029131
make setup
make prove-checker >build/checker.log 2>&1
grep TYPED_CHECKED build/checker.log
cmp build/verified-holtrace.image ../verified-holtrace/build/image
make fermat >build/fermat.log 2>&1
CPU=18 make join-fermat prune-fermat
CPU=17 make challenge-sparse
cmp build/fermat-sparse.50 ../verified-holtrace/build/fermat-sparse.50
CPU=17 make test-checker-entry
CPU=17 make bench-checker-base bench-checker-snapshot bench-checker-sparse
)
