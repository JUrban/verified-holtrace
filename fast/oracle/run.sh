#!/bin/sh
# run.sh [MINUTES=9] [PROCESSES=4] [FIRST SEED=1]
# Builds everything in a temporary directory and runs all tools with the normal window and with one of 64 words.
# Prints what is wrong (nothing is good) and totals. Exit 1 if something is wrong.
M=${1:-9}; P=${2:-4}; S=${3:-1}; H=$(cd "$(dirname "$0")" && pwd); U=$H/..; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T" || exit 2
CC="gcc -O2 -march=native -w"; mkdir n w; set -e
for d in n w; do [ $d = w ] && X=-DKWIN=64u || X=; $CC $X -o $d/chk $U/chk.c; $CC $X -I$U -o $d/step $H/step.c; done
$CC -DKWIN=64u -o n/chk64 $U/chk.c; $CC "-DKWIN=(1u<<30)" -o n/chkall $U/chk.c; python3 $H/fuzzo.py fuzzo.c; $CC -I$U -I$U/model -o n/fuzzo fuzzo.c; $CC -I$U -o n/big $H/big.c; set +e
END=$(($(date +%s)+60*M)); export PYTHONDONTWRITEBYTECODE=1
worker() { # one process: NUMBER
  i=0; [ $1 = 1 ] && { BIN=$T/n python3 $H/window.py quick; BIN=$T/n python3 $H/aline.py; BIN=$T/n python3 $H/live.py 26 | grep -v '^ok'; for b in 0 1 2 3; do echo "big $b: $(n/big $b 2>&1)"; done; }
  while [ $(date +%s) -lt $END ]; do s=$((S+1000*$1+i)); [ $((i%2)) = 0 ] && B=$T/n || B=$T/w; export BIN=$B
    python3 $H/gen.py $s 2500 wild 2>/dev/null | $B/step - $s 0 2>>err$1 | python3 $H/oracle.py -b wild$s
    python3 $H/gen.py $s 120 clean 2>/dev/null | $B/step - $s 15 2>>err$1 | python3 $H/oracle.py -b clean$s
    $B/step $U/prime.ls $s 6 2>>err$1 | python3 $H/oracle.py prime$s
    python3 $U/model/tables.py $s $((1+s%6)) t$1.ls; (n/fuzzo t$1.ls $s 80000 3>&1 1>/dev/null) | python3 $H/oracle.py fuzz$s
    python3 $H/goaldiff.py $s 100; python3 $H/goaldiff.py $s 15 $U/prime.ls; python3 $H/axfix.py $s 100; i=$((i+1)); done; }
for k in $(seq $P); do worker $k > out$k 2>&1 & done; wait
cat out* err* | grep -E "VIOLATION|ACCEPTED|WRONG|Error|Traceback|refused the second" | grep -v "VIOLATION-of-reading 0"
W=$(cat out* err* | grep -v "VIOLATION-of-reading 0" | grep -cE "VIOLATION|ACCEPTED|WRONG|Error|Traceback|refused the second")
grep -hE "^(window|A line|big)" out*; cat out* err* | python3 -c "
import sys,re,collections
c=collections.Counter(); a=0
for l in sys.stdin:
    k=re.match(r'(wild|clean|prime|fuzz)\d+ (files|records) (\d+) violations',l)
    if k: c[k[1]+' '+k[2]]+=int(k[3]); a+=sum(int(n) for n in re.findall(r'\d+: ?(\d+)',l.split('(mutants)')[-1].split('by kind')[-1])) if k[1] in('clean','prime') else 0
    k=re.match(r'files (\d+): refused when loading (\d+), crashed (\d+), VIOLATION-of-reading (\d+), accepted to the end (\d+)',l)
    if k: c['files']+=int(k[1]); c['refused when loading']+=int(k[2]); c['crashed']+=int(k[3]); c['accepted to the end']+=int(k[5])
    if l.startswith(('seed','axioms')):
        for x,y,n in re.findall(r'chk=(\d) spec=(\d).: (\d+)',l): c['goals: kernel %s, separate reading %s'%(x,y)]+=int(n)
        for x,y,n in re.findall(r'\((True|False), (True|False)\): (\d+)',l): c['goals: kernel %d, separate reading %d'%(x=='True',y=='True')]+=int(n)
print('damaged steps accepted:',a)
for k in sorted(c): print('%s: %d'%(k,c[k]))"
echo "$W wrong"; [ "$W" = 0 ]
