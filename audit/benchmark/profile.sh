#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../build"
base=$PWD
cd holtrace-20261122
# gprof writes gmon.out at exit, so retain the inherited descriptor limit.
sed '/setrlimit(RLIMIT_NOFILE/d' maybesandbox.c > ../profile-sandbox.c
gcc -O3 -fwrapv -Wall -Wextra -g -march=native -mtune=native -pg -no-pie \
    -o ../profile holtrace-verify.c in.c -I. ../profile-sandbox.c
cd "$base"
rm -f gmon.out
taskset -c "${CPU:-18}" ./profile < multi.50
test -s gmon.out
gprof -b -p ./profile gmon.out
