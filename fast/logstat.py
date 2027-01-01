import numpy as np, sys
from collections import Counter
r=np.fromfile(sys.argv[1],dtype=[('tag','u1'),('nh','u1'),('np','u2'),('p','u4'),('q','u4'),('comb','u4'),('hit','u4'),('cre','u4'),('vis','u4'),('aeqv','u4')])
n=len(r); tag=r['tag']
two=np.isin(tag,[ord(c) for c in 'EVPZ']); one=two|np.isin(tag,[ord(c) for c in 'FST'])
uses=np.bincount(np.concatenate([r['p'][one],r['q'][two]]),minlength=n); idx=np.arange(n)
print('uses 0,1,2,3+:',[int((uses==k).sum()) for k in (0,1,2)],int((uses>2).sum()))
for c in 'SPZEVFBRTUXCAD':
    m=tag==ord(c)
    if m.sum(): print(c,int(m.sum()),'comb %.2f hit %.2f cre %.2f vis %.2f aeq %.2f np %.2f nh %.2f uses1 %.2f'%tuple([r[f][m].mean() for f in ('comb','hit','cre','vis','aeqv','np','nh')]+[(uses[m]==1).mean()]))
print('comb',r['comb'].sum(),'hit',r['hit'].sum(),'created',r['cre'].sum(),'visits',r['vis'].sum(),'aeq visits',r['aeqv'].sum())
c=Counter()
for arr,name,sel in((r['p'],'1',one),(r['q'],'2',two)):
    i=np.nonzero(sel)[0]; prod=arr[i]; u=uses[prod]==1
    k=tag[prod].astype(int)*256+tag[i]; v,ct=np.unique(k[u],return_counts=True)
    for a,b in zip(v,ct): c[chr(a//256)+'->'+chr(a%256)+name]+=int(b)
print(c.most_common(36))
for arr,sel in((r['p'],one),(r['q'],two)):
    i=np.nonzero(sel)[0]; d=i-arr[i]; print('dist quantiles 10 25 50 75 90 95 99',np.percentile(d,[10,25,50,75,90,95,99]),'frac<=10 %.3f <=1000 %.3f <=65536 %.3f'%((d<=10).mean(),(d<=1000).mean(),(d<=65536).mean()))
last=np.full(n,-1,dtype=np.int64)
for arr,sel in((r['p'],one),(r['q'],two)):
    i=np.nonzero(sel)[0]; np.maximum.at(last,arr[i],i)
life=(last-idx)[last>=0]; print('lifetime 50 75 90 95 98 99 99.5',np.percentile(life,[50,75,90,95,98,99,99.5]))
ev=(last>=0).astype(np.int64); np.subtract.at(ev,last[last>=0],1); print('max live theorems',np.cumsum(ev).max())
m=tag==ord('S'); print('S pairs histogram',np.bincount(np.minimum(r['np'][m],12)))
v=r['vis'][m]; print('S visits quantiles 10 25 50 75 90 95 99',np.percentile(v,[10,25,50,75,90,95,99]),'share of visits in top 1%%: %.2f'%(np.sort(v)[-len(v)//100:].sum()/v.sum()))
src=r['p'][m]; u,ct=np.unique(src,return_counts=True); o=np.sort(ct)[::-1]; print('distinct S sources',len(u),'top100 share %.2f top1000 %.2f top10000 %.2f'%(o[:100].sum()/m.sum(),o[:1000].sum()/m.sum(),o[:10000].sum()/m.sum()))
