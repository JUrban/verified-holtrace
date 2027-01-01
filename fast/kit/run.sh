#!/bin/sh
# Build the checker, check the proof file's hash, and time the check on one core.
# usage: ./run.sh [CPU [RUNS]]     default: a core with the highest clock, 7 runs
set -e; cd "$(dirname "$0")"
case "$(uname -sm)" in "Linux x86_64"|"Linux aarch64") ;; *) echo "needs Linux on x86-64 or aarch64"; exit 1;; esac
CPU=$1; RUNS=${2:-7}
[ -n "$CPU" ] || CPU=$(for d in /sys/devices/system/cpu/cpu[0-9]*; do echo "$(cat $d/cpufreq/cpuinfo_max_freq 2>/dev/null || echo 0) ${d##*cpu}"; done | sort -k1,1nr -k2,2n | head -1 | cut -d' ' -f2)
${CC:-gcc} -O3 -march=native -w -o chk chk.c
sha256sum -c SHA256SUMS
echo; cat VERSION; lscpu | grep "Model name"; ${CC:-gcc} --version | head -1; echo "Linux $(uname -r), $(free -g | awk '/Mem/{print $2}') GB, core $CPU, governor $(cat /sys/devices/system/cpu/cpu$CPU/cpufreq/scaling_governor 2>/dev/null || echo unknown), huge pages $(cat /sys/kernel/mm/transparent_hugepage/enabled 2>/dev/null)"
echo; cat flt.ls > /dev/null; ./chk -h -g fermat-goals.50 flt.ls
echo; python3 bench.py -n $RUNS -c $CPU "goal, huge pages=./chk -h -g fermat-goals.50 flt.ls" "goal, 4 KB pages=./chk -g fermat-goals.50 flt.ls" "no goal, huge pages=./chk -h flt.ls" | cut -d'|' -f1
