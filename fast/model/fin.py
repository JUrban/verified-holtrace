from attack import *
from attack import _eqt
def sym(s,c,th,l):                                        # |- l = r  gives  |- r = l
    s.hint(0,0); e=s.two('EQ',s.refl(c),th); s.n[0]+=2
    s.hint(0,0); g=s.two('EQ',e,s.refl(l)); s.n[0]+=2
    return s.lem(g,mp=s.refl(l))
def to_false(s,M):
    """M: |- r = q for two boolean variables (bits 2 and 1); gives |- F, F := (\\q. q) = (\\q. T)"""
    v=s.v; bb=fn(B,B); c=s.const('=',BB)
    idp=s.abs(v['q'],v['q'],bb,1); T0=s.eqn(idp,idp,bb,1); Tc,Td=s.define('T',T0)
    ab=s.abs(v['q'],Tc,bb,1); F0=s.eqn(idp,ab,bb,1); Fc,Fd=s.define('F',F0)
    M2=s.lem(M,[(v['r'],v['q']),(v['q'],Tc)],bv=6)        # |- q = T
    s.hint(2,2); s.r+=[idp,ab]; N=s.fun(M2,v['q'],bb)     # |- (\q. q) = (\q. T)
    return s.lem(sym(s,c,Fd,Fc),mp=N)                     # |- F
def goal_false():
    out=['HOLTrace 1']; D='0123456789ABCDEFGHIJKLMNOPQRSTUV'
    def num(n): r=''
    def num(n):
        r=''
        while True:
            r=D[n%32]+r; n//=32
            if not n: return r+' '
    ty={}; tm=[0]
    def T(t):
        if t not in ty:
            a=[T(x) for x in t[1:]] if isinstance(t,tuple) else []; out.append('b'+num(len(a))+''.join(num(x) for x in a)+(t[0] if isinstance(t,tuple) else t)); ty[t]=len(ty)
        return ty[t]
    def n(l): out.append(l); tm[0]+=1; return tm[0]-1
    const=lambda c,t: (lambda k: n('c'+num(k)+c))(T(t)); var=lambda c,t: (lambda k: n('d'+num(k)+c))(T(t))
    comb=lambda a,b,t: (lambda k: n('e'+num(k)+num(a)+num(b)))(T(t)); ab=lambda a,b,t: (lambda k: n('f'+num(k)+num(a)+num(b)))(T(t))
    bb=fn(B,B); eq=lambda a,b,t: comb(comb(const('=',fn(t,t,B)),a,fn(t,B)),b,B)
    q=var('q',B); i=ab(q,q,bb); out.append('C'+num(eq(var('T',B),eq(i,i,bb),B))+'T')
    out.append('C'+num(eq(var('F',B),eq(i,ab(q,const('T',B),bb),bb),B))+'F')
    out.append('X'+num(const('F',B))); return '\n'.join(out)+'\n'
