"""random whole files: tables, levels, definitions, type definitions, constants at instances; a batch for step
gen.py SEED COUNT MODE > batch     MODE: clean (few wrong choices), wild (wrong choices and damaged words)"""
import os,sys,random,struct
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/..'); sys.dont_write_bytecode=True
from attack import Asm,V,A,C,B,fn,NB,TB,P
D_=V('D')
def tv(t): return {str(t)} if isinstance(t,V) else set().union(*map(tv,t[1:])) if isinstance(t,tuple) else set()
def build(R,wild):
    bad=lambda p=0.06: wild and R.random()<p
    TVS=[A,C,D_] if R.random()<.3 else [A,C]
    nT=R.randrange(0,4); nD=R.randrange(1,6); pool=[B,*TVS,fn(A,B),fn(B,B)]; plan=[]; ops=[]; cons=[]; tys=[]; vs=set()
    bits=R.choice([1,2,5,64]); bit=lambda: R.randrange(bits); var=[]
    def V_(n,t):
        for v in var:
            if v[:2]==(n,t): return (n,t)
        var.append((n,t,bit())); return (n,t)
    names=[]
    dn=['d%d'%i for i in range(nD)]; 
    if R.random()<.3: dn[0]=R.choice(['N1','A','bool','fun','ind','mk1','C'])
    cdefs={}                                              # constant -> generic type
    def sterm(depth=0):                                   # a closed (mostly) term as a tree, and its type
        r=R.randrange(9 if cdefs else 6); u=R.choice(pool)
        if r==0: return ('c','=',fn(u,u,B)),fn(u,u,B)
        if r==1: return ('c','@',fn(fn(u,B),u)),fn(fn(u,B),u)
        if r==2 and R.random()<.6: 
            a,b=V_(R.choice('xy'),u),V_(R.choice('xy'),R.choice(pool)); v=R.choice([a,b]); return ('l',a,('l',b,('v',*v))),fn(u,b[1],v[1])
        if r==2: v=V_(R.choice('xy'),u); return ('l',v,('v',*v)),fn(u,u)
        if r==3 and depth<2: v=V_(R.choice('xy'),u); b,t=sterm(depth+1); return ('l',v,b),fn(u,t)
        if r==4 and depth<2: b,t=sterm(depth+1); return eqt(b,b,t),B
        if r==5 and depth==0 and R.random()<(.5 if wild else 0): v=V_('z',u); return ('v',*v),u
        if r>=6:
            c=R.choice(sorted(cdefs)); g=cdefs[c]; S={x:R.choice(pool) for x in tv(g)}; t=inst(g,S); return ('c',c,t),t
        return ('c','=',fn(B,B,B)),fn(B,B,B)
    def itree(t,S):
        k=t[0]
        if k=='c': return ('c',t[1],inst(t[2],S))
        if k=='v': return ('v',*V_(t[1],inst(t[2],S)))
        if k=='l': return ('l',V_(t[1][0],inst(t[1][1],S)),itree(t[2],S))
        return ('@',itree(t[1],S),itree(t[2],S),inst(t[3],S))
    def inst(t,S): return S.get(str(t),t) if isinstance(t,V) else (t[0],*[inst(x,S) for x in t[1:]]) if isinstance(t,tuple) else t
    def eqt(a,b,t): return ('@',('@',('c','=',fn(t,t,B)),a,fn(t,B)),b,B)
    def tyv(t): 
        k=t[0]
        if k in 'cv': return tv(t[2])
        if k=='l': return tv(t[1][1])|tyv(t[2])
        return tyv(t[1])|tyv(t[2])
    insts={}; alt={}; todo=['D']*nD+['T']*nT; R.shuffle(todo); k=0; lev=0
    for it in todo:
        if it=='D':
            for tr in range(20):
                b,t=sterm()
                if bad(.1) or (tyv(b)<=tv(t) and b[0]!='v'): break
            else: continue
            c=dn[k]; k+=1; plan.append(('D',c,b,t)); tys.append(t); 
            if bad(.05): c=R.choice(dn+['='])
            if c not in cdefs: cdefs[c]=t
            for z in range(R.randrange(3)):
                if tv(t): S={x:R.choice(pool) for x in tv(t) if R.random()<.8}; plan.append(('I',c,itree(b,S),inst(t,S),t,S)); tys.append(inst(t,S))
        else:
            lev+=1; b,t=sterm(); u=R.choice(pool); x=V_(R.choice('xyp'),u); Pt=('l',x,eqt(b,b,t)); tvs=sorted(tyv(Pt)); 
            if bad(): R.shuffle(tvs)
            if bad(): tvs=tvs[:-1]
            if bad() and tvs: tvs[-1]=tvs[0]
            if bad() and tvs: tvs[R.randrange(len(tvs))]=R.choice('ACD')
            if bad(.03) and tvs: tvs[-1]='bool'
            N=('N%d'%lev,*[V(q) if q!='bool' else B for q in tvs]); ab,rp='mk%d'%lev,'de%d'%lev
            if bad(): rp=R.choice([ab,'=','@',*dn])
            if bad(): ab=R.choice([rp,'=','@',*dn])
            ops.append((N[0],len(tvs)+1,lev if not bad(.1) else R.randrange(4))); w=x; nv=V_('n',N); plan.append(('T',N,Pt,u,w,ab,rp,nv,b,t)); pool.append(N if R.random()<.5 else (N[0],*[R.choice(pool[:5]) for _ in tvs]))
            Ni=(N[0],*[R.choice(pool[:4]) for _ in N[1:]]); tys+=[Ni,fn(u,Ni),fn(Ni,u)]; insts[N[0]]=Ni; alt[N[0]]=Nt=R.choice(pool) if bad(.04) else N; tys+=[fn(u,Nt),fn(Nt,u)]; tys+= [N,fn(u,N),fn(N,u),fn(u,B),fn(N,N,B),fn(u,u,B)]; cdefs[ab]=fn(u,N); cdefs[rp]=fn(N,u); cons+=[ab,rp]
    V_('p',B); V_('q',B); V_('r',B); V_('x',A); V_('f',fn(A,B))
    def allt(t):
        k=t[0]
        if k in 'cv': tys.append(t[2])
        elif k=='l': tys.append(t[1][1]); allt(t[2]); tys.append(fn(t[1][1],typ(t[2])))
        else: allt(t[1]); allt(t[2]); tys.append(typ(t))
    def typ(t): return t[2] if t[0] in 'cv' else fn(t[1][1],typ(t[2])) if t[0]=='l' else t[3]
    for x in plan: allt(x[2]); 
    tys+=[fn(B,B),fn(B,B,B),fn(fn(B,B),fn(B,B),B)]
    for c,t in list(cdefs.items()): tys.append(t); tys+= [fn(t,t,B)]
    V_('n',B)
    nm=[(c,0,0) for c in dn+cons if c not in('=','@','bool','fun','ind','A')and c not in[o[0] for o in ops]]+ops
    if wild and R.random()<.05: nm.append(('N9',1,R.randrange(1,4)))
    s=Asm(vars=var,types=tys,names=nm)
    lv=lambda t: max([0]+[s.names[s.N[t[0]]][2]]+[lv(x) for x in t[1:]]) if isinstance(t,tuple) else 0
    done=sum(lv(v[1])==0 for v in s.vs); cur=[0]
    def more_vars():
        nonlocal done
        n=sum(0<lv(v[1])<=cur[0] for v in s.vs[done:]) if not bad(.03) else R.randrange(3)
        n=0
        while done+n<len(s.vs) and (lv(s.vs[done+n][1])<=cur[0]): n+=1
        if bad(.03): n+=1
        if n: s.op('VARS',n)
        for i in range(n):
            if done<len(s.vs): v=s.vs[done]; s.v[(v[0],v[1])]=s.nn(1); done+=1
    memo={}
    def term(t,p):
        if (t,p) in memo: return memo[t,p]
        k=t[0]
        if k=='v': r=s.v[(t[1],t[2])]
        elif k=='c': r=s.const(t[1],t[2],p)
        elif k=='l': b=term(t[2],p); r=s.abs(s.v[t[1]],b,fn(t[1][1],typ(t[2])),p,R.randrange(2))
        else: a=term(t[1],p); b=term(t[2],p); r=s.comb(a,b,p)
        memo[t,p]=r; return r
    ths=[]; dth={}
    for x in plan:
        if x[0]=='I':
            _,c,b,t,g,S=x
            if c not in dth: continue
            cn=s.const(c,t,0); r=term(b,0); ths.append(s.tinst(dth[c],[(V(q),z) for q,z in S.items()],[cn,r])); continue
        if x[0]=='D': r=term(x[2],0 if bad(.03) else 1); c,th=s.define(x[1],r); dth[x[1]]=th; ths.append(th)
        else:
            _,N,Pt,u,w,ab,rp,nv,b,t=x; Pn=term(Pt,1); red=s.comb(Pn,s.v[w],1)
            if bad(.08): th=s.asm(red,1)                  # with a hypothesis
            else:
                bt=s.one('BETA',red); c=s.const('=',fn(B,B,B)); s.hint(0,0); e=s.two('EQ',s.refl(c),bt); s.n[0]+=2; s.hint(0,0); g=s.two('EQ',e,s.refl(red)); s.n[0]+=2; th=s.lem(s.lem(g,mp=s.refl(red)),mp=s.refl(term(b,1)))
            s.op('TDEF',th,s.N[N[0]],s.N[ab],s.N[rp],s.T[alt[N[0]]],s.T[fn(u,alt[N[0]])],s.T[fn(alt[N[0]],u)]); cur[0]+=1; more_vars()
            i=cur[0]-1; Ni=insts[N[0]]; mk,de=s.const(ab,fn(u,N) if not (bad(.1) and not tv(u)) else fn(u,Ni),0),s.const(rp,fn(N,u),0); n=s.v[nv]; l=s.comb(mk,s.comb(de,n)); ths.append(s.two2(i,0,l,n) if 0 else tdef2(s,i,0,l,n))
            a=s.v[w]; l=s.comb(Pn,a); e=s.eqn(s.comb(de,s.comb(mk,a)),a,u); ths.append(tdef2(s,i,1,l,e))
        if R.random()<.15: memo={k:v for k,v in memo.items() if k[1]}; s.op('RESET',0); s.n[0]=1; s.t[0]=0; ths=[t for t in ths if t>=TB]
    if R.random()<.3: ths.append(s.one('AX',term(eqt(('v','p',B),('v','q',B),B),1)))
    if R.random()<.5 and ths:                             # type instance of a definition
        pass
    if not ths: ths=[s.refl(s.v[('p',B)])]
    if R.random()<.05: ths=[s.asm(s.v[('p',B)])]              # a theorem with a hypothesis is no answer to a goals file
    s.end(R.choice(ths)); return s
def tdef2(s,i,k,l,r): s.op('TDEF2',i,k,l,r); return s.th(0)
def damage(R,b):
    b=bytearray(b); h=struct.unpack_from('<16I',b); n=[(3*h[2]+1)>>1,(h[9]+1)>>1,(3*h[4]+1)>>1,(h[8]+7)>>3,(h[5]+1)>>1,(h[6]+1)>>1,h[7],(h[12]+1)>>1]; o=[8]
    for x in n: o.append(o[-1]+x)
    o=[8*x for x in o]
    for _ in range(R.choice([1,1,2,3])):
        sec=R.choice([0,0,0,1,1,1,1,2,2,3,3,4,4,4,9])
        if sec==3: 
            i=o[3]+R.randrange(max(1,h[8])); b[i]=R.choice([b[i-1],b[i]+1,b[i]-1,65,b[min(i+1,o[4]-1)],48+R.randrange(75)])&255; continue
        if sec==9: i=4*R.randrange(2,13)
        else: i=o[sec]+4*R.randrange(max(1,(o[sec+1]-o[sec])//4))
        v=struct.unpack_from('<I',b,i)[0]; w=struct.unpack_from('<I',b,max(64,i-4*R.randrange(1,7)))[0]
        v=R.choice([v+1,v-1,w,w,R.randrange(8),R.randrange(max(1,h[2])),2*R.randrange(h[2])+R.randrange(2),R.randrange(h[3]),v^1<<R.randrange(32),v^1,v+2,v-2])&0xffffffff; struct.pack_into('<I',b,i,v)
        if R.random()<.2 and sec in(1,2,4): j=i+4*R.randrange(1,4); i,j=min(i,j),max(i,j); b[i:i+4],b[j:j+4]=b[j:j+4],b[i:i+4]
    return bytes(b)
if __name__=='__main__':
    seed,N,mode=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; out=sys.stdout.buffer; fail=0
    for i in range(N):
        R=random.Random(seed*1000003+i)
        try: s=build(R,mode!='clean'); b=s.file()
        except (KeyError,IndexError) as e: fail+=1; continue
        if mode=='wild' and R.random()<.7: b=damage(R,b)
        out.write(struct.pack('<I',len(b))+b)
    print('generated',N-fail,'failed',fail,file=sys.stderr)
