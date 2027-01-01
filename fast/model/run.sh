#!/bin/sh
# Random steps against the kernel, each stored theorem evaluated in small finite models.
# run.sh [FIRST SEED=1] [RUNS=12] [STEPS=3000000] [PROCESSES=6]     prints only violations and totals
set -e
cd "$(dirname "$0")"; A=${1:-1}; N=${2:-12}; K=${3:-3000000}; P=${4:-6}; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
gcc -O2 -march=native -w -o $T/fuzz fuzz.c
for i in $(seq $A $((A+N-1))); do python3 tables.py $i $((1+i%6)) $T/$i.ls; echo $i; done |
  xargs -P $P -I{} sh -c "$T/fuzz $T/{}.ls {} $K > $T/{}.txt 2>&1; echo \$? > $T/{}.rc"
grep -h "VIOLATION" $T/*.txt || true
python3 - $T <<'P'
import sys,glob,re
K={0:'comb',1:'abs',2:'const',3:'lemma',4:'lemma, slow',5:'mk_comb',6:'abs rule',7:'trans',8:'deduct',9:'refl',10:'assume',11:'beta',12:'inst_type'}; c={}; rc=[open(f).read().strip() for f in glob.glob(sys.argv[1]+'/*.rc')]
for f in glob.glob(sys.argv[1]+'/*.txt'):
    for k,a,b in re.findall(r'(\d+):(\d+)/(\d+)',open(f).read()): x=c.setdefault(int(k),[0,0]); x[0]+=int(a); x[1]+=int(b)
print('accepted steps:',', '.join('%s %d'%(K[k],c[k][0]) for k in sorted(c) if k in K)); print('%d runs, %d with a violation'%(len(rc),sum(x!='0' for x in rc))); sys.exit(any(x!='0' for x in rc))
P
