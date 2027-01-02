"""reads records of step.c; re-derives every accepted step with structural terms (de Bruijn) and the plain HOL rules.
The substitution dumped by the kernel is only a witness. Shares no code with the kernel."""
import sys,struct,re
sys.setrecursionlimit(1000000)
NB=TB=1<<22; ONE=1<<31; AM=(1<<27)-1
class Bad(Exception): pass
def need(c,*m):
    if not c: raise Bad(*m)
# ---- types: interned tuples ('v',name) or (op,args...)
T=[];Tix={};TV=[];TOP=[]
def ty(t):
    if t in Tix: return Tix[t]
    i=Tix[t]=len(T); T.append(t); TV.append(frozenset([t[1]]) if t[0]=='v' else frozenset().union(*[TV[a] for a in t[1:]])); TOP.append(frozenset() if t[0]=='v' else frozenset([(t[0],len(t)-1)]).union(*[TOP[a] for a in t[1:]])); return i
BOOL=ty(('bool',)); fun=lambda a,b: ty(('fun',a,b))
def tysub(t,S,memo):
    if not (TV[t]&S.keys()): return t
    if t in memo: return memo[t]
    x=T[t]; r=S[x[1]] if x[0]=='v' else ty((x[0],)+tuple(tysub(a,S,memo) for a in x[1:])); memo[t]=r; return r
def tmatch(g,t,S):
    x,y=T[g],T[t]
    if x[0]=='v':
        if x[1] in S: return S[x[1]]==t
        S[x[1]]=t; return True
    return y[0]==x[0] and len(x)==len(y) and all(tmatch(a,b,S) for a,b in zip(x[1:],y[1:]))
# ---- terms: interned; ('v',name,ty) ('c',name,ty) ('@',f,x) ('\\',ty,body) ('b',i,ty)
X=[];Xix={};FV=[];TY=[];VB=[];VBx={}
def mk(t):
    i=Xix.get(t)
    if i is not None: return i
    k=t[0]
    if k=='v': b=VBx.setdefault(t,len(VBx)); fv=1<<b; y=t[2]
    elif k=='c' or k=='b': fv=0; y=t[2]
    elif k=='@':
        fv=FV[t[1]]|FV[t[2]]; f=T[TY[t[1]]]; need(f[0]=='fun' and f[1]==TY[t[2]],'ill-typed application'); y=f[2]
    else: fv=FV[t[2]]; y=fun(t[1],TY[t[2]])
    i=Xix[t]=len(X); X.append(t); FV.append(fv); TY.append(y); return i
def absv(v,b):
    vt=X[v]; m=FV[v]; memo={}
    def go(t,d):
        if not FV[t]&m: return t
        if t==v: return mk(('b',d,vt[2]))
        r=memo.get((t,d))
        if r is None:
            x=X[t]; r=mk(('@',go(x[1],d),go(x[2],d))) if x[0]=='@' else mk(('\\',x[1],go(x[2],d+1))); memo[t,d]=r
        return r
    return mk(('\\',vt[2],go(b,0)))
def sub(t,S,m,memo):
    if not FV[t]&m: return t
    r=memo.get(t)
    if r is None:
        x=X[t]; r=S[t] if x[0]=='v' else mk(('@',sub(x[1],S,m,memo),sub(x[2],S,m,memo))) if x[0]=='@' else mk(('\\',x[1],sub(x[2],S,m,memo))); memo[t]=r
    return r
def tinst(t,S,memo,tm):
    r=memo.get(t)
    if r is None:
        x=X[t]
        if x[0] in 'vcb' : r=mk((x[0],x[1],tysub(x[2],S,tm)))
        elif x[0]=='@': r=mk(('@',tinst(x[1],S,memo,tm),tinst(x[2],S,memo,tm)))
        else: r=mk(('\\',tysub(x[1],S,tm),tinst(x[2],S,memo,tm)))
        memo[t]=r
    return r
def tyvars(t,seen=None):
    seen=set() if seen is None else seen; out=frozenset(); st=[t]
    while st:
        t=st.pop()
        if t in seen: continue
        seen.add(t); x=X[t]
        if x[0] in 'vcb': out|=TV[x[2]]
        elif x[0]=='@': st+=[x[1],x[2]]
        else: out|=TV[x[1]]; st.append(x[2])
    return out
def eq(a,b):
    need(TY[a]==TY[b],'equation between types'); t=TY[a]; return mk(('@',mk(('@',mk(('c','=',fun(t,fun(t,BOOL)))),a)),b))
def dest(t):
    x=X[t]; need(x[0]=='@' and X[x[1]][0]=='@' and X[X[x[1]][1]][:2]==('c','='),'no equation'); return X[x[1]][2],x[2]
def iseq(t):
    try: return dest(t)
    except Bad: return None
# ---- state
RAW={}; PEND=[]
def nh_(x): return RAW[x][0]
def TH_eq(x,z,TH): return RAW[z][1]!=0
def main(f,name=''):
    rd=f.read
    def u(): return struct.unpack('<I',rd(4))[0]
    def us(n): return struct.unpack('<%dI'%n,rd(4*n))
    names=[]; ar=[]
    for i in range(u()):
        l,a,lv=us(3); names.append(rd(l).decode()); ar.append(a)
    need(len(set(names))==len(names),'names twice'); tys=[]
    for i in range(u()):
        op,n=us(2); a=us(n); nm=names[op>>1]
        if op&1: need(n==0); tys.append(ty(('v',nm)))
        else: need(ar[op>>1]==n+1,'arity'); tys.append(ty((nm,)+tuple(tys[x] for x in a)))
    need(len(set(tys))==len(tys),'types twice'); e,s=us(2); A=ty(('v','A'))
    gen={'=':tys[e],'@':tys[s]}; need(tys[e]==fun(A,fun(A,BOOL)) and tys[s]==fun(fun(A,BOOL),A),'type of = or @')
    opsd={('bool',0),('fun',2),('ind',0)}; C={};K={};TH={'ar':[(n,a-1) for n,a in zip(names,ar) if a]};RAW.clear();PEND.clear();tdefs=[];axs=[];defs={}; vars_={}; count={}; wit=0
    V=[0]
    def node(i,a,b,t,bl,C,K):
        k=a>>29; a&=AM; t=tys[t]; PEND.extend([t] if not TOP[t]<=opsd else [])
        if i>=NB and k>=3: need(a>=NB and b>=NB,'persistent node')
        if k==1:
            c=mk(('v',names[a],t)); need(vars_.get(c,i)==i,'variable twice'); vars_[c]=i; need(i>=NB and bin(bl).count('1')==1); bits[c]=bl
        elif k==2:
            need(names[a] in gen,'undefined constant'); need(tmatch(gen[names[a]],t,{}),'constant type'); c=mk(('c',names[a],t))
        elif k==3: c=mk(('@',C[a],C[b]))
        elif k==4: need(K[a]==1,'binder'); c=absv(C[a],C[b])
        else: raise Bad('kind')
        need(TY[c]==t,'type of node'); chkbl(c,bl); return c,k
    bits={}; blm={0:0}; byb={}
    def chkbl(c,bl):
        m=FV[c]; r=blm.get(m)
        if r is None:
            r=0;q=m
            while q: l=q&-q; r|=bits[mk(vb(l))]; q^=l
            blm[m]=r
        need(r&~bl==0,'filter bit missing')
    inv={}
    def vb(l):
        b=l.bit_length()-1
        if b not in inv:
            for k,x in VBx.items(): inv[x]=k
        return inv[b]
    nrec=0
    while True:
        tag=u()
        if tag==0: break
        nrec+=1
        w=us(u()); op=w[0]&31; x=w[0]>>5; M=tag!=ord('S')
        if tag==ord('Q'):  # the harness emptied the persistent area down to given sizes
            for k in [k for k in C if k<NB or k>=w[0]]: del C[k]; del K[k]
            for k in [k for k in TH if k!='ar' and (k<TB or k>=w[1])]: del TH[k]
            for a in range(5): need(u()==0)
            continue
        nn=[]
        for a in (0,1):
            for j in range(u()): i,a_,b_,t_,bl0,bl1=us(6); nn.append((i,a_,b_,t_,bl0|bl1<<32))
        nt=[]
        for a in (0,1):
            for j in range(u()): i,l,r,h,b0,b1,n=us(7); nt.append((i,l,r,h,b0|b1<<32,us(n)))
        sb=[us(2) for j in range(u())]
        if op==17 and M: continue
        if op==17:
            for k in [k for k in C if k<NB]: del C[k]; del K[k]
            for k in [k for k in TH if k!='ar' and k<TB]: del TH[k]
        try:
            added=[]
            if op==14:                                        # DEF: before its constant exists
                nm=names[x]; r=w[1]; need(nm not in gen,'defined twice'); c=C[r]; need(r>=NB); need(FV[c]==0,'open definition'); need(tyvars(c)<=TV[TY[c]],'hidden type variable'); gen[nm]=TY[c]; defs[nm]=c
            for q in sorted(nn,key=lambda q:(q[0]<NB,q[0])): C[q[0]],K[q[0]]=node(*q,C,K); added.append(q[0])
            res=[]
            for i,l,r,h,b,hs in nt:
                need(i<TB or (l>=NB and (not r or r>=NB) and all(z>=NB for z in hs) and (h==0 or h&ONE or h>=NB)),'persistent theorem')
                cl=eq(C[l],C[r]) if r else C[l]; need(TY[cl]==BOOL,'theorem not bool'); need(r or not iseq(cl),'unsplit'); H=frozenset(C[z] for z in hs); need(len(set(hs))==len(hs),'set with doubles')
                for z in hs: need(TY[C[z]]==BOOL,'hyp type'); chkbl(C[z],b)
                res.append((cl,H))
            check(op,x,w,res,C,K,TH,sb,names,tys,gen,opsd,tdefs,axs,nn)
        except (Bad,KeyError,IndexError) as e:
            print('VIOLATION',name,repr(e),'record',nrec,'kind',op,'mutant' if M else 'original',' '.join('%x'%z for z in w)); sys.stdout.flush(); V[0]+=1
            if not M or V[0]>20: return V[0]
        if M:
            for i in added: del C[i]; del K[i]
            for i in [k for k,v in vars_.items() if v in set(added)]: del vars_[i]
            if op==14: gen.pop(names[x],None)
            if op==15 : opsd.discard(tdefs[-1][5]); gen.pop(tdefs[-1][3]); gen.pop(tdefs[-1][4]); tdefs.pop()
            if op==13: axs.pop()
        else:
            for q,rr in zip(nt,res): TH[q[0]]=rr; RAW[q[0]]=(len(q[5]),q[2])
        count[op,M]=count.get((op,M),0)+1
    print(name,'records',nrec,'violations',V[0],'by kind (mutants):',' '.join('%d:%d'%(k,n) for (k,m),n in sorted(count.items()) if m)); return V[0]
def check(op,x,w,res,C,K,TH,sb,names,tys,gen,opsd,tdefs,axs,nn):
    N=lambda i: C[i&~ONE]; TT=lambda i: TH[i&~ONE]; no=frozenset()
    def one(c,h):
        need(len(res)==1,'results'); need(res[0][0]==c,'conclusion'); need(h<=res[0][1],'hypothesis lost'); need(res[0][1]<=h,'hypothesis added')
    if op in(0,1,2,18,17): need(not res); return
    if op==9: return one(eq(C[x],C[x]),no)
    if op==10: return one(C[x],frozenset([C[x]]))
    if op==11:
        t=X[C[x]]; need(t[0]=='@' and X[t[1]][0]=='\\'); body=X[t[1]][2]; arg=t[2]
        def inst(t,d):
            z=X[t]
            if z[0]=='b': return arg if z[1]==d else t
            if z[0]=='@': return mk(('@',inst(z[1],d),inst(z[2],d)))
            if z[0]=='\\': return mk(('\\',z[1],inst(z[2],d+1)))
            return t
        need(X[arg][0]=='v'); return one(eq(C[x],inst(body,0)),no)
    if op==5:
        (a,ha),(b,hb)=TH[x],TT(w[1]); f,g=dest(a); p,q=dest(b); return one(eq(mk(('@',f,p)),mk(('@',g,q))),ha|hb)
    if op==6:
        a,ha=TH[x]; v=N(w[1]); need(X[v][0]=='v'); l,r=dest(a); need(all(not FV[h]&FV[v] for h in ha),'free in hypothesis'); return one(eq(absv(v,l),absv(v,r)),ha)
    if op==7:
        (a,ha),(b,hb)=TH[x],TT(w[1]); p,q=dest(a); q2,r=dest(b); need(q==q2,'middle'); return one(eq(p,r),ha|hb)
    if op==8:
        (a,ha),(b,hb)=TH[x],TT(w[1]); need(len(res)==1 and res[0][0]==eq(a,b)); need((ha-{b})|(hb-{a})<=res[0][1],'hypothesis lost'); need(res[0][1]<=ha|hb); return
    if op==13: need(C[x]==res[0][0] and not res[0][1] and TY[C[x]]==BOOL); axs.append(C[x]); return
    if op==14: nm=names[x]; c=mk(('c',nm,gen[nm])); need(len(nn)==1 and C[nn[0][0]]==c); return one(eq(c,C[w[1]]),no)
    if op==12:
        a,ha=TH[x]; S={}; n=w[1]&0xffff
        for i in range(n): v,t=w[2+2*i:4+2*i]; need(T[tys[v]][0]=='v'); S[T[tys[v]][1]]=tys[t]
        mm,tm={},{}; return one(tinst(a,S,mm,tm),frozenset(tinst(h,S,mm,tm) for h in ha))
    if op in(3,4):
        S={};m=0
        for v,t in sb:
            c=C[v]; need(X[c][0]=='v' and TY[c]==TY[C[t]],'substitution'); need(S.get(c,C[t])==C[t],'two values'); S[c]=C[t]; m|=FV[c]
        memo={}; s=lambda t: sub(t,S,m,memo); a,ha=TH[x]; f=w[1]; p=2; n=f&0xffff; mp=None
        if op==3:
            sh=f>>16&31; hc=sh>>2
            if sh&2: p=4+2*n
        else: p=2+2*n; hc=4
        q=[] # premises used: theorem numbers; the kernel's order of hypotheses is its own, so match them by content
        if hc==2: q=[w[p]]; p+=1
        nh=len(ha)
        if hc==3: k=len(w)-p-(sh&1); q=[z for z in w[p:p+k]]; p+=k; kept=q.count(0xffffffff); q=[z for z in q if z!=0xffffffff]
        if op==3 and sh&1: mp=w[p]; p+=1
        if op==4:
            kept=0
            for i in range(nh_(x)):
                z=w[p]; p+=1
                if z&ONE: kept+=1
                else:
                    q.append(z)
                    if TH_eq(x,z,TH): p+=1
            if f>>29&1: mp=w[p]
        sh_=[s(h) for h in ha]; prem=[TH[z] for z in q]; pc={c for c,h in prem}
        for c in pc: need(c in sh_,'premise is no hypothesis')
        H=frozenset().union(*[h for c,h in prem]); c=s(a)
        if mp is not None: l,r=dest(c); need(l==TH[mp][0],'mp'); H|=TH[mp][1]; c=r
        need(len(res)==1 and res[0][0]==c,'conclusion of a lemma'); R=res[0][1]
        need(H<=R,'hypothesis of a premise lost')
        # which hypotheses were discharged: all that are missing in the result must be conclusions of premises
        for h in sh_: need(h in R or h in pc,'hypothesis lost')
        need(R<=H|set(sh_),'hypothesis added'); return
    if op==15:
        a,ha=TH[x]; o,ab,rp,NT,f1,f2=w[1:7]; need(not ha,'hyps'); z=X[a]; need(z[0]=='@'); P,wi=z[1],z[2]; need(FV[P]==0,'open P'); tv=tyvars(P); nt=T[tys[NT]]; need(nt[0]==names[o] and nt[0] not in {q[0] for q in opsd},'operator')
        args=[T[t] for t in nt[1:]]; need(all(t[0]=='v' for t in args)); need([t[1] for t in args]==sorted(tv),'type variables'); rt=TY[wi]; n1,n2=names[ab],names[rp]; need(n1!=n2 and n1 not in gen and n2 not in gen,'names')
        need(tys[f1]==fun(rt,tys[NT]) and tys[f2]==fun(tys[NT],rt),'types'); gen[n1]=tys[f1]; gen[n2]=tys[f2]; opsd.add((nt[0],len(args))); tdefs.append((P,rt,tys[NT],n1,n2,(nt[0],len(args)))); need(not res and not nn); return
    if op==16:
        P,rt,nt,n1,n2,_=tdefs[x]; ab,rp=mk(('c',n1,gen[n1])),mk(('c',n2,gen[n2])); l,r=dest(res[0][0]); need(len(res)==1 and not res[0][1])
        if w[1]&1: v=X[l][2]; need(X[v][0]=='v' and TY[v]==rt); need(l==mk(('@',P,v)) and r==eq(mk(('@',rp,mk(('@',ab,v)))),v),'tdef2')
        else: need(X[r][0]=='v' and TY[r]==nt and l==mk(('@',ab,mk(('@',rp,r)))),'tdef1')
        return
    if op==19:
        need(x in TH,'final theorem'); need(not PEND,'type operator used before its definition'); need({(n,a) for n,a in TH['ar']}<=opsd,'type operator never defined'); return
    raise Bad('kind of step')

def batch(f,name):
    import io
    tot=0;n=0;CT={}
    out=sys.stdout
    while True:
        h=f.read(4)
        if len(h)<4: break
        L=struct.unpack('<I',h)[0]; b=f.read(L); n+=1
        if not L: continue
        for c in (T,Tix,TV,TOP,X,Xix,FV,TY,VB,VBx): c.clear()
        ty(('bool',)); s=io.StringIO(); sys.stdout=s
        try: v=main(io.BytesIO(b),'%s file %d'%(name,n-1))
        except Bad as e: v=1; print('VIOLATION tables',e)
        finally: sys.stdout=out
        t=s.getvalue()
        if v: print(t,end=''); tot+=v
        for a,c in re.findall(r'(\d+):(\d+)',t.split('(mutants):')[-1]): CT[int(a)]=CT.get(int(a),0)+int(c)
    print(name,'files',n,'violations',tot,'mutants by kind',CT); return tot
if __name__=='__main__': sys.exit((batch if sys.argv[1]=='-b' else main)(sys.stdin.buffer,' '.join(sys.argv[2 if sys.argv[1]=='-b' else 1:]))>0)
