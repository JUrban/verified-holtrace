"""proofs with the logical constants and the axioms, one place changed; goal.h against goaldiff.spec    axfix.py SEED [COUNT]"""
import sys,random,os,tempfile
from goaldiff import *
from attack import Asm,V,B as AB_,NB as NB_
TT=lambda t: AB_ if t==B_ else V(t[1]) if t[0]=='v' and len(t)==2 and isinstance(t[1],str) else (t[0],*map(TT,t[1:]))
T_=c('T',B_); p_,q_,r_=v('p',B_),v('q',B_),v('r',B_); P_=v('P',F(TA,B_)); x_=v('x',TA); fb=v('f',F(B_,B_,B_)); AB=F(TA,B_)
def std():
    al=lambda q,x,b: bind(q,x,b); Q=v('Q',B_)
    D=[('T',teq(lam(p_,p_),lam(p_,p_))),('/\\',lam(p_,lam(q_,teq(lam(fb,ap(fb,p_,q_)),lam(fb,ap(fb,T_,T_)))))),
       ('==>',lam(p_,lam(q_,teq(ap(c('/\\',F(B_,B_,B_)),p_,q_),p_)))),('!',lam(P_,teq(P_,lam(x_,T_)))),
       ('?',lam(P_,al('!',Q,imp(al('!',x_,imp(ap(P_,x_),Q)),Q)))),('F',al('!',p_,p_)),('~',lam(p_,imp(p_,c('F',B_))))]
    return D
def sites(t,pre=()): return [pre]+([] if t[0] in 'vc' else sites(t[1],pre+(1,))+sites(t[2],pre+(2,)))
def put(t,s,f):
    if not s: return f(t)
    l=list(t); l[s[0]]=put(t[s[0]],s[1:],f); return tuple(l)
def ok(t):                                                # well-typed?
    try: can(t); typ(t); return True
    except Exception: return False
def change(R,t):
    for _ in range(50):
        s=R.choice(sites(t)); pool=[v('x',TA),v('y',TB_),v('y',TA),v('x1',TA),v('x2',TA),v('f',F(TA,TB_)),v('f',F(TB_,TA)),T_,c('F',B_),c('?',F(AB,B_)),c('!',F(AB,B_)),c('/\\',F(B_,B_,B_)),c('==>',F(B_,B_,B_)),c('ONE_ONE',F(F(('ind',),('ind',)),B_)),c('ONTO',F(F(('ind',),('ind',)),B_)),v('t',F(TA,TB_)),v('P',AB)]
        def f(n):
            k=R.randrange(4)
            if k==0: return R.choice(pool)
            if n[0] in 'vc' and k==1: return (n[0],n[1]+"'",n[2]) if n[0]=='v' else ('v',n[1],n[2])
            if n[0]=='@' and n[1][0]=='@' and k>1: return ('@',('@',n[1][1],n[2]),n[1][2])
            return n
        u=put(t,s,f)
        if R.random()<.15: u=retype(t,R.choice([{'A':TB_,'B':TA},{'A':TB_},{'B':TA},{'A':B_}]))
        if u!=t and ok(u): return u
    return t
def rty(t,S): return S.get(t[1],t) if t[0]=='v' and len(t)==2 and isinstance(t[1],str) else (t[0],*[rty(x,S) for x in t[1:]])
def retype(t,S): return (t[0],t[1],rty(t[2],S)) if t[0] in 'vc' else (t[0],retype(t[1],S),retype(t[2],S))
def build(defs,ax,goal,R):
    vs={};ts=set();cs=[n for n,_ in defs]
    def w(t):
        ts.add(typ(t))
        if t[0]=='v': vs[t[1],t[2]]=1
        elif t[0]!='c': w(t[1]); w(t[2])
    for t in [d for _,d in defs]+ax+[goal]: w(t)
    s=Asm(vars=[(n,TT(t),R.randrange(64)) for n,t in vs],types=[TT(t) for t in ts],names=[(n,0,0) for n in cs]); memo={}
    def term(t):
        if t not in memo:
            memo[t]=s.v[t[1],TT(t[2])] if t[0]=='v' else s.const(t[1],TT(t[2]),1) if t[0]=='c' else s.comb(term(t[1]),term(t[2]),1) if t[0]=='@' else s.abs(term(t[1]),term(t[2]),TT(typ(t)),1)
        return memo[t]
    for n,d in defs: s.define(n,term(d))
    th=[s.one('AX',term(a),1) for a in ax]; s.end(s.refl(term(goal))); return s.file()
if __name__=='__main__':
    seed=int(sys.argv[1]); N=int(sys.argv[2]) if len(sys.argv)>2 else 150; R=random.Random(seed); tmp=tempfile.mkdtemp(prefix='axfix-')+'/x'; cnt={}; why={}; w=0
    for i in range(N):
        D=std(); ex=extra(); D+=[(n,ex[n]) for n in ('ONE_ONE','ONTO')]; ax=axioms(); k=R.randrange(6); which=''
        if k==0: j=R.randrange(len(D)); D0=list(D); D[j]=(D[j][0],change(R,D[j][1])); which=D[j][0]
        elif k<3: j=R.choice([-1,-2]); D0=list(D); D[j]=(D[j][0],change(R,D[j][1])); which=D[j][0]
        else: D0=D
        if k in(3,4): j=R.randrange(3); ax[j]=change(R,ax[j]); which='ax%d'%j
        open(tmp+'.ls','wb').write(build(D,ax,T_,R)); p=Proof(tmp+'.ls')
        if p.final is None: cnt['unbuilt']=cnt.get('unbuilt',0)+1; continue
        q=Proof.__new__(Proof); q.__dict__=dict(p.__dict__)
        drop=set(R.sample(['ONE_ONE','ONTO','?','F','~','/\\'],R.choice([0,1,2]))) if R.random()<.7 else {'ONE_ONE','ONTO'}
        # the goals file states the unchanged definitions, or those of the proof
        e=Exp(R); src=dict(D0 if R.random()<.6 else D)
        for n,_ in D0:
            if n not in drop or any(('k',n) in consts(src[m],[]) for m in src if m not in drop): m=e.m(teq(('v',n,typ(src[n])),src[n])); e.o.append('C'+e.ref(m,e.nm)+n)
        if R.random()<.3:
            try:
                for a in axioms(): m=e.m(a); e.o.append('X'+e.ref(m,e.nm))
            except Exception: pass
        m=e.m(teq(T_,T_)); e.o.append('X'+e.ref(m,e.nm)); o=e.o
        if R.random()<.2: o=damage(R,o)
        a,ma,rc=chk(tmp+'.ls',o,tmp+'.50'); b,mb=verdict(p,o); cnt[a,b]=cnt.get((a,b),0)+1
        if a and not b: w+=1; print('ACCEPTED, but:',mb,which,'seed',seed,i); open('wax%d_%d.50'%(seed,i),'w').write('\n'.join(o)+'\n')
        if b and not a: why[ma]=why.get(ma,0)+1
    print('axioms seed',seed,cnt,why); [os.remove(tmp+x) for x in ('.ls','.50') if os.path.exists(tmp+x)]; os.rmdir(os.path.dirname(tmp)); sys.exit(w>0)
