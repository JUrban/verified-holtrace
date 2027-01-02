"""Small files for definitions, type definitions, goals files and the limit of binders, by the second reader.
  defs.py [CHECKER]   prints every verdict, WRONG before a wrong one"""
import subprocess,struct,tempfile
import os,sys; sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CHK=sys.argv[1] if len(sys.argv)>1 else os.path.dirname(os.path.abspath(__file__))+'/../../build/flt2s/bin/chk'; CHK=os.path.abspath(CHK); os.chdir(tempfile.mkdtemp(prefix='defs-'))
from fin import *
from attack import _eqt
import fin
n_=[0,0]
def go(name,want,s,goal=None,swap=None):
    b=s.file(swap); open('t2.ls','wb').write(b); a=[CHK]+(['-g','t2.50'] if goal else [])+['t2.ls']
    if goal: open('t2.50','w').write(goal)
    r=subprocess.run(a,capture_output=True,text=True,timeout=100); got=r.returncode==0; n_[got!=want]+=1
    print('%-8s %-44s %-8s %s'%('' if got==want else 'WRONG',name,'accepted' if got else 'refused' if r.returncode==1 else 'EXIT %d'%r.returncode,(r.stderr.strip() or r.stdout.strip()).split('\n')[-1][:80]))
D='0123456789ABCDEFGHIJKLMNOPQRSTUV'
def num(n):
    r=''
    while True:
        r=D[n%32]+r; n//=32
        if not n: return r+' '
class G:                                                 # a goals file
    def __init__(s): s.o=['HOLTrace 1']; s.ty={}; s.nt=0; s.nm=0; s.th=0
    def T(s,t):
        if t not in s.ty:
            if isinstance(t,V): s.o.append('a'+t)
            else: a=[s.T(x) for x in t[1:]] if isinstance(t,tuple) else []; s.o.append('b'+num(len(a))+''.join(map(num,a))+(t[0] if isinstance(t,tuple) else t))
            s.ty[t]=s.nt; s.nt+=1
        return s.ty[t]
    def n(s,l): s.o.append(l); s.nm+=1; return s.nm-1
    def c(s,c,t): k=s.T(t); return s.n('c'+num(k)+c)
    def v(s,c,t): k=s.T(t); return s.n('d'+num(k)+c)
    def a(s,f,x,t): k=s.T(t); return s.n('e'+num(k)+num(f)+num(x))
    def l(s,v,b,t): k=s.T(t); return s.n('f'+num(k)+num(v)+num(b))
    def eq(s,x,y,t): return s.a(s.a(s.c('=',fn(t,t,B)),x,fn(t,B)),y,B)
    def X(s,t): s.o.append('X'+num(t)); return s
    def C(s,t,n): s.o.append('C'+num(t)+n)
    def A(s,t,P,op,ab,rp,vs=()): k=s.T(t); s.o.append('t'); s.th+=1; s.o.append('A'+num(k)+num(P)+'!]'+']'.join([op,ab,rp,*vs])+']')
    def text(s): return '\n'.join(s.o)+'\n'
# ---- type definitions whose predicate has type variables
def tdef(targs,Tdecl,ar,order=None,names=('mk','dest'),again=False,defd=None,inst=False,tdef2=0,abty=None):
    """P = \\p:bool. I = I with I over A -> C: the new type must have both"""
    U=fn(A,C); N=('N',*Tdecl); s=Asm(vars=[('p',B,0),('q',B,1),('r',B,2),('z',U,3),('n',N,7)],types=[fn(B,B),fn(U,U),fn(B,N),fn(N,B),N]+_eqt(B)+_eqt(N)+_eqt(fn(U,U)),names=[('N',ar,1),('mk',0,0),('dest',0,0),('mk2',0,0),('k',0,0)])
    v=s.v; i=s.abs(v['z'],v['z'],fn(U,U),1); body=s.eqn(i,i,fn(U,U),1); Pr=s.abs(v['p'],body,fn(B,B),1); red=s.comb(Pr,v['p'],1); b=s.one('BETA',red); c=s.const('=',BB)
    w=s.lem(sym(s,c,b,red),mp=s.refl(i))                  # |- P p
    if defd: s.define(defd,Pr)
    t=lambda: s.op('TDEF',w,s.N['N'],s.N[names[0]],s.N[names[1]],s.T[N],s.T[fn(B,N)],s.T[fn(N,B)]); t()
    if again: t()
    s.op('VARS',1); n=s.nn(1); mk,de=s.const('mk',fn(B,N),1),s.const('dest',fn(N,B),1); l=s.comb(mk,s.comb(de,n,1),1); s.op('TDEF2',0,0,l,n); return s.end(s.th(0))
go('two type variables',1,tdef(0,(A,C),3))
go('wrong order of arguments',0,tdef(0,(C,A),3))
go('one argument missing',0,tdef(0,(A,),2))
go('no argument',0,tdef(0,('bool',),2))
go('argument twice',0,tdef(0,(A,A),3))
go('argument not a variable',0,tdef(0,(A,'bool'),3))
go('same definition twice',0,tdef(0,(A,C),3,again=True))
go('name of abs already defined',0,tdef(0,(A,C),3,defd='mk'))
go('= as abs',0,tdef(0,(A,C),3,names=('=','dest')))
# ---- goals: a proof with the type N of the booleans equal to themselves, conclusion mk (dest n) = n
import attack
NT=('N',); pr=attack._tdef()
def gt(P=0,ab='mk',rp='dest',op='N',rty=B,line=1,conc=0,pre=None,var='n'):
    g=G(); p=g.v('p',B); q=g.v('q',B); b=g.eq(p,p,B) if P!=1 else g.eq(p,q,B); Pr=g.l(p if P!=2 else q,b,fn(B,B))
    if line: g.A(rty,Pr,op,ab,rp)
    n=g.v(var,NT); mk=g.c('mk',fn(B,NT)); de=g.c('dest',fn(NT,B)); l=g.a(mk,g.a(de,n,B),NT)
    if pre: g.X(pre(g))
    return g.X(g.eq(l,n,NT) if not conc else g.eq(n,l,NT)).text()
go('typedef goal',1,pr,gt())
go('typedef goal, other predicate',0,pr,gt(P=1)); go('typedef goal, other binder',0,pr,gt(P=2))
go('typedef goal, abs and rep exchanged',0,pr,gt(ab='dest',rp='mk')); go('typedef goal, representing type',0,pr,gt(rty=fn(B,B)))
go('typedef goal, no A line',0,pr,gt(line=0)); go('typedef goal, sides exchanged',0,pr,gt(conc=1))
go('typedef goal, variable not in the proof',0,pr,gt(var='zzz')); go('typedef goal, an X that is no axiom',0,pr,gt(pre=lambda g:g.v('p',B)))
# ---- definitions: same name, other right side, other type; missing names
def dproof(extra=0,ax=None):
    s=Asm(vars=pq,types=[fn(B,B)]+_eqt(fn(B,B)),names=[('T',0,0),('F',0,0),('U',0,0)]); v=s.v; bb=fn(B,B); i=s.abs(v['p'],v['p'],bb,1); T0=s.eqn(i,i,bb,1); Tc,Td=s.define('T',T0)
    F0=s.eqn(i,s.abs(v['p'],Tc,bb,1),bb,1); Fc,Fd=s.define('F',F0); return s,Tc,Td,Fc,Fd,T0,F0
def dgoal(rhsT=0,conc='T',tv=B,U=0,body=0):
    g=G(); bb=fn(B,B); p=g.v('p',B); q=g.v('q',B); i=g.l(p,p,bb); i2=g.l(q,q,bb); g.C(g.eq(g.v('T',tv),g.eq(i,i if rhsT!=1 else i2,bb),B),'T')
    if U: g.C(g.eq(g.v('U',B),g.c('T',B),B),'U')
    return g.X(g.eq(g.c('T',B),g.eq(i,i,bb),B) if not body else g.c(conc,B)).text()
s,Tc,Td,Fc,Fd,T0,F0=dproof(); s.end(Td)
go('T = (I = I)',1,s,dgoal()); go('other bound name in the definition',0,s,dgoal(1)); go('type of the defined variable',0,s,dgoal(tv=fn(B,B))); go('a definition that the proof lacks',0,s,dgoal(U=1))
s,Tc,Td,Fc,Fd,T0,F0=dproof(); t=s.one('AX',Fc); s.end(t)
g=G(); bb=fn(B,B); p=g.v('p',B); i=g.l(p,p,bb); g.C(g.eq(g.v('T',B),g.eq(i,i,bb),B),'T'); g.C(g.eq(g.v('F',B),g.eq(i,g.l(p,g.c('T',B),bb),bb),B),'F'); f=g.c('F',B)
go('F as an axiom, without -g',1,s); g.X(f); go('F as an axiom, goal F',0,s,g.text()); g.X(f); go('F as an axiom, X F twice',0,s,g.text())
# a conclusion with a hypothesis, and the number 0 as a node
s=Asm(vars=pq); s.end(s.asm(s.v['p'])); g=G(); go('hypothesis in the theorem',0,s,g.X(g.v('p',B)).text())
s=Asm(vars=pq); s.end(s.refl(0)); go('node 0',0,s); g=G(); go('node 0 against a goal',0,s,g.X(g.v('p',B)).text())
# name of abs already a constant, with a good definition
U=fn(A,C)
def tdx(defd):
    N=('N',A,C); s=Asm(vars=[('p',B,0),('q',B,1),('r',B,2),('z',U,3),('n',N,7)],types=[fn(B,B),fn(U,U),fn(B,N),fn(N,B),N]+_eqt(B)+_eqt(N)+_eqt(fn(U,U)),names=[('N',3,1),('mk',0,0),('dest',0,0)])
    v=s.v; i=s.abs(v['z'],v['z'],fn(U,U),1); body=s.eqn(i,i,fn(U,U),1); Pr=s.abs(v['p'],body,fn(B,B),1); red=s.comb(Pr,v['p'],1); b=s.one('BETA',red); c=s.const('=',BB)
    w=s.lem(sym(s,c,b,red),mp=s.refl(i)); s.define(defd,s.abs(v['p'],v['p'],fn(B,B),1)); s.op('TDEF',w,s.N['N'],s.N['mk'],s.N['dest'],s.T[N],s.T[fn(B,N)],s.T[fn(N,B)]); return s.end(s.refl(v['p']))
go('abs is a defined constant',0,tdx('mk')); go('rep is a defined constant',0,tdx('dest')); go('constant with the name of the type',1,tdx('N'))
# constant defined twice: after the type definition
# second theorem of a type definition with instances of abs/rep; type operators A(1) and M(2), M used before its definition
def two(mode):
    N=('N',); M_=('M',); s=Asm(vars=pq+[('n',N,7),('m',M_,8)],types=[fn(B,B),fn(B,N),fn(N,B),fn(B,M_),fn(M_,B),N,M_]+_eqt(B)+_eqt(N),names=[('N',1,1),('M',1,2),('mk',0,0),('dest',0,0),('mk2',0,0),('dest2',0,0)])
    v=s.v; Pr=s.abs(v['p'],s.eqn(v['p'],v['p'],B,1),fn(B,B),1); red=s.comb(Pr,v['p'],1); b=s.one('BETA',red); c=s.const('=',BB); w=s.lem(sym(s,c,b,red),mp=s.refl(v['p']))
    d=lambda n,m,k,x: s.op('TDEF',w,s.N[n],s.N[m],s.N[k],s.T[x],s.T[fn(B,x)],s.T[fn(x,B)])
    if mode=='first M': d('M','mk2','dest2',M_)
    d('N','mk','dest',N)
    if mode=='early': s.op('VARS',2)
    if mode in('both','names'): d('M','mk2' if mode=='both' else 'mk','dest2',M_)
    if mode=='both': s.op('VARS',2)
    return s.end(s.refl(v['p']))
go('two types in order',1,two('both')); go('second type never defined',0,two('one')); go('second type used before it is defined',0,two('early')); go('second type first',0,two('first M')); go('abs of the first type again',0,two('names'))
# TDEF2 with the predicate or a constant changed
def th(mode):
    N=('N',); s=Asm(vars=pq+[('n',N,7),('f',fn(B,N),8),('P',fn(B,B),9)],types=[fn(B,B),fn(B,N),fn(N,B),N]+_eqt(B)+_eqt(N),names=[('N',1,1),('mk',0,0),('dest',0,0)]); v=s.v
    Pr=s.abs(v['p'],s.eqn(v['p'],v['p'],B,1),fn(B,B),1); red=s.comb(Pr,v['p'],1); b=s.one('BETA',red); c=s.const('=',BB); w=s.lem(sym(s,c,b,red),mp=s.refl(v['p'])); s.op('TDEF',w,s.N['N'],s.N['mk'],s.N['dest'],s.T[N],s.T[fn(B,N)],s.T[fn(N,B)]); s.op('VARS',2); n,f=s.nn(1),s.nn(1); PP=s.v['P']
    mk,de=s.const('mk',fn(B,N)),s.const('dest',fn(N,B)); T=s.eqn(v['p'],v['p'],B)
    if mode=='ok1': l,r,k=s.comb(mk,s.comb(de,n)),n,0
    if mode=='variable for abs': l,r,k=s.comb(f,s.comb(de,n)),n,0
    if mode=='other variable': l,r,k=s.comb(Pr,v['p']),s.eqn(s.comb(de,s.comb(mk,v['q'])),v['p'],B),1
    if mode=='ok2': l,r,k=s.comb(Pr,v['p']),s.eqn(s.comb(de,s.comb(mk,v['p'])),v['p'],B),1
    if mode=='compound for the variable': l,r,k=s.comb(Pr,T),s.eqn(s.comb(de,s.comb(mk,T)),T,B),1
    if mode=='variable for P': l,r,k=s.comb(PP,v['p']),s.eqn(s.comb(de,s.comb(mk,v['p'])),v['p'],B),1
    if mode=='not an equation': l,r,k=s.comb(Pr,v['p']),s.comb(de,s.comb(mk,v['p'])),1
    s.op('TDEF2',0,k,l,r); return s.end(s.th(0))
for m,x in (('ok1',1),('ok2',1),('variable for abs',0),('other variable',0),('compound for the variable',0),('variable for P',0),('not an equation',0)):
    try: go('TDEF2 '+m,x,th(m))
    except KeyError as e: print(m,'builder',e)
# ---- the type variables on an A line
def tv(vs):
    pr=tdef(0,(A,C),3); g=G(); U=fn(A,C); z=g.v('z',U); I=g.l(z,z,fn(U,U)); P=g.l(g.v('p',B),g.eq(I,I,fn(U,U)),fn(B,B)); g.A(B,P,'N','mk','dest',vs)
    N=('N',A,C); n=g.v('n',N); return pr,g.X(g.eq(g.a(g.c('mk',fn(B,N)),g.a(g.c('dest',fn(N,B)),n,B),N),n,N)).text()
go('A line with its type variables',1,*tv((A,C)))
for x in ((C,A),(A,),(A,C,C),(A,'zz'),()): go('A line with the type variables %s'%','.join(x),0,*tv(x))
# ---- a constant and a type operator of the same name
bb=fn(B,B); N=('N',)
def shared_pin(gdef,cline):
    """a type N and a constant N; the constant is defined in the proof as gdef; the goal is |- N"""
    s=Asm(vars=pq+[('n',N,7)],types=[bb,fn(B,N),fn(N,B),N]+_eqt(B)+_eqt(N)+_eqt(bb),names=[('N',1,1),('mk',0,0),('dest',0,0)]); v=s.v
    Pr=s.abs(v['p'],s.eqn(v['p'],v['p'],B,1),bb,1); red=s.comb(Pr,v['p'],1); b=s.one('BETA',red); c=s.const('=',BB); w=s.lem(sym(s,c,b,red),mp=s.refl(v['p'])); s.op('TDEF',w,s.N['N'],s.N['mk'],s.N['dest'],s.T[N],s.T[fn(B,N)],s.T[fn(N,B)])
    i=s.abs(v['p'],v['p'],bb,1); T0=s.eqn(i,i,bb,1); Nc,Nd=s.define('N',T0); s.end(s.lem(sym(s,c,Nd,Nc),mp=s.refl(i)))      # |- N
    g=G(); p=g.v('p',B); g.A(B,g.l(p,g.eq(p,p,B),bb),'N','mk','dest')
    if cline: i=g.l(p,p,bb); g.C(g.eq(g.v('N',B),g.eq(i,i,bb),B),'N')
    return s,g.X(g.c('N',B)).text()
go('constant N, type N, both in the goals file',1,*shared_pin(0,1)); go('constant N has no C line, only the type N',0,*shared_pin(0,0))
def shared_pin2():
    """type N only through a constant N: its type definition is not compared"""
    import attack; s=attack._tdef(extra=[]); g=G(); return s,g
# ---- 2^14 binders are the limit
bb=fn(B,B)
def f(n,val):
    s=Asm(vars=pq+[('y',B,3),('h',fn(bb,B),4),('k',fn(B,bb,B),5)],types=[bb]); v=s.v
    def t(x):
        u=x
        for i in range(n): u=s.comb(v['h'],s.abs(v['y'],u,bb))
        return s.comb(s.comb(v['k'],u),s.abs(v['q'],x,bb))
    L=s.asm(t(v['p'])); y=t(v[val]); s.hint(2,2); s.r+=[y,y]; return s.end(s.lem(L,[(v['p'],v[val])],hyps=[None],bv=1))
for n in (8191,8192,40000):
    for val in 'rq': go('%d binders, p := %s'%(2*n+2,val),n==8191 and val=='r',f(n,val))
print('%d right, %d wrong verdicts'%tuple(n_)); sys.exit(n_[1]>0)
