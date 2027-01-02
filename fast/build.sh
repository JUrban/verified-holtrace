#!/bin/sh
# Build the programs of this directory in build/flt2s/bin. Old ones go first, so that none is left if it fails.
cd "$(dirname "$0")" || exit 1; B=../build/flt2s/bin; mkdir -p $B; (cd $B && rm -f chk exp conv hc chkp expp)
W="-Wall -Wno-misleading-indentation -Wno-unused-function -Wno-parentheses -Wno-return-type -Wno-maybe-uninitialized"
gcc -O3 -march=native $W -o $B/chk chk.c & gcc -O2 -g -march=native $W -o $B/exp exp.c & gcc -O2 -g -march=native $W -o $B/conv conv.c & gcc -O3 -march=native $W -o $B/hc hc.c & gcc -O3 -DPATCH -march=native $W -o $B/chkp chk.c & gcc -O2 -DPATCH -march=native $W -o $B/expp exp.c & wait
for x in chk exp conv hc chkp expp; do [ -x $B/$x ] || { echo "error: $x was not built"; exit 1; }; done
