#!/bin/sh
# Build the programs of this directory in build/flt2s/bin
set -e
cd "$(dirname "$0")"; B=../build/flt2s/bin; mkdir -p $B
W="-Wall -Wno-misleading-indentation -Wno-unused-function -Wno-parentheses -Wno-return-type -Wno-maybe-uninitialized"
gcc -O3 -march=native $W -o $B/chk chk.c & gcc -O2 -g -march=native $W -o $B/exp exp.c & gcc -O2 -g -march=native $W -o $B/conv conv.c & gcc -O3 -march=native $W -o $B/hc hc.c & gcc -O3 -DPATCH -march=native $W -o $B/chkp chk.c & gcc -O2 -DPATCH -march=native $W -o $B/expp exp.c & wait
