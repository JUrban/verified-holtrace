import numpy as np, sys
from collections import Counter
r=np.fromfile(sys.argv[1],dtype=[('tag','u1'),('nh','u1'),('np','u2'),('p','u4'),('q','u4'),('comb','u4'),('hit','u4'),('cre','u4'),('vis','u4'),('aeqv','u4')])
n=len(r); tag=r['tag'];P=r['p'];Q=r['q'];nh=r['nh']
two=np.isin(tag,[ord(c) for c in 'EVPZ']); one=two|np.isin(tag,[ord(c) for c in 'FST'])
uses=np.bincount(np.concatenate([P[one],Q[two]]),minlength=n)
# expression of each maximal tree of single-use steps, leaves '#' for shared theorems
c=Counter(); w=Counter()
lo=int(sys.argv[2]) if len(sys.argv)>2 else 5000000
def expr(i,d=0,top=False):
    if (uses[i]!=1 and not top) or d>6: return '#'
    t=chr(tag[i])
    if t in 'EVPZ': return t+'('+expr(P[i],d+1)+','+expr(Q[i],d+1)+')'
    if t in 'FST': return t+'('+expr(P[i],d+1)+')'
    return t
for i in range(lo,lo+1000000):
    if uses[i]!=1:
        e=expr(i,0,True); c[e]+=1; w[e]+=sum(e.count(x) for x in 'EVPZFSTRBU')
tot=sum(w.values())
for e,k in w.most_common(45): print('%5.2f%% %7d %s'%(100*k/tot,c[e],e[:220]))
