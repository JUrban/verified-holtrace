#!/bin/bash
# cyc.sh RUNS CHECKER FILE...: alternating runs, user cycles, instructions, branch misses, wall time
n=$1; c=$2; shift 2; for i in $(seq $n); do for f in "$@"; do perf stat -e cycles:u,instructions:u,branch-misses:u taskset -c 40 $c -h -g /project/tests/fermat-goals.50 $f 2>&1 >/dev/null | awk -v f=$f '/cycles:u/{c=$1} /instr/{i=$1} /branch/{b=$1} /rejected/{print} /elapsed/{print f,c,i,b,$1}'; done; done | sort -s -k1,1
