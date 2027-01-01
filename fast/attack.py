"""False proofs, one broken condition each, and a few true ones.
usage: attack.py [CHECKER]     every 'bad' file must be refused, every 'good' one accepted"""
import struct,subprocess,sys,tempfile,os,shutil
from concurrent.futures import ThreadPoolExecutor
NB=TB=1<<22; P=1<<31
OPS='COMB ABS CONST LEM LEMS EQ FUN TRANS DED REFL ASM BETA TINST AX DEF TDEF TDEF2 RESET VARS END'.split(); O={n:i for i,n in enumerate(OPS)}
B='bool'
def fn(*a): return a[0] if len(a)==1 else ('fun',a[0],fn(*a[1:]))
class V(str): pass                                       # type variable
A=V('A'); C=V('C')
class Asm:
    def __init__(s,types=(),vars=(),names=(),raw=None):
        """names: (string, arity+1, level); vars: (name, type, bit)"""
        s.fix=[('bool',1,0),('=',0,0),('fun',3,0),('ind',1,0),('@',0,0),('A',0,0)]; ext={}
        def nm(x):
            if x not in [f[0] for f in s.fix]: ext.setdefault(x,(0,0))
        for n in names: ext[n[0]]=n[1:]
        ts=[]
        def add(t):
            if isinstance(t,tuple): [add(x) for x in t[1:]]
            elif isinstance(t,V): nm(str(t))
            if t not in ts: ts.append(t)
        for t in (B,fn(A,A,B),fn(fn(A,B),A),fn(B,B,B),*types,*[v[1] for v in vars]): add(t)
        for v in vars: nm(v[0])
        s.names=s.fix+[(k,*ext[k]) for k in sorted(ext,key=lambda x:x.encode())]; s.N={n[0]:i for i,n in enumerate(s.names)}
        s.T={}; order=[]; lv={}
        def key(t): a=t[1:] if isinstance(t,tuple) else (); op=2*s.N[t[0] if isinstance(t,tuple) else str(t)]+isinstance(t,V); return (max([s.T[x] for x in a],default=-1)+1,op,tuple(s.T[x] for x in a))
        left=list(ts)
        while left:
            r=[t for t in left if not isinstance(t,tuple) or all(x in s.T for x in t[1:])]; t=min(r,key=key); left.remove(t); s.T[t]=len(order); order.append(t); op=t[0] if isinstance(t,tuple) else t; lv[t]=max([0 if isinstance(t,V) else s.names[s.N[op]][2]]+[lv[x] for x in t[1:]] if isinstance(t,tuple) else [0 if isinstance(t,V) else s.names[s.N[op]][2]])
        s.tw=[]
        for t in order: s.tw+=[key(t)[1]]+[s.T[x] for x in t[1:]] if isinstance(t,tuple) else [key(t)[1]]
        s.nt=len(order); vs=sorted(vars,key=lambda v:(lv[v[1]],s.T[v[1]],s.N[v[0]])); s.vw=[x for v in vs for x in (s.N[v[0]],s.T[v[1]],v[2])]; s.nv=len(vs)
        s.w=[];s.r=[];s.h=[]; s.n=[1,NB]; s.t=[0,TB]; s.v={}
        k=sum(lv[v[1]]==0 for v in vs)
        if k: s.op('VARS',k)
        for i,v in enumerate(vs[:k]): s.v[v[0]]=s.v[(v[0],v[1])]=NB+i
        s.n[1]+=k; s.vs=vs
    def op(s,o,x,*w): s.w+=[O[o]|x<<5,*w]
    def nn(s,p): s.n[p]+=1; return s.n[p]-1
    def th(s,p): s.t[p]+=1; return s.t[p]-1
    def comb(s,a,b,p=0): s.op('COMB',0,a,b|p<<31); return s.nn(p)
    def abs(s,v,b,t,p=0,keep=0): s.op('ABS',v,b|p<<31,s.T[t]|keep<<31); return s.nn(p)
    def const(s,c,t,p=0): s.op('CONST',s.N[c],s.T[t]|p<<31); return s.nn(p)
    def eqn(s,a,b,t,p=0): return s.comb(s.comb(s.const('=',fn(t,t,B),p),a,p),b,p)
    def one(s,o,x,p=0): s.op(o,x,p<<31); return s.th(p)
    def two(s,o,x,y,p=0): s.op(o,x,y|p<<31); return s.th(p)
    def refl(s,t,p=0): return s.one('REFL',t,p)
    def asm(s,t,p=0): return s.one('ASM',t,p)
    def hint(s,*h): s.h+=h
    def lem(s,L,pairs=(),hyps=(),mp=None,bv=None,p=0,gen=0): hc=0 if not hyps else 3 if len(hyps)>1 or gen else 1 if hyps[0] is None else 2; s.op('LEM',L,len(pairs)|((mp is not None)|(bv is not None)<<1|hc<<2)<<16|p<<31,*([bv&0xffffffff,bv>>32] if bv is not None else []),*[x for q in pairs for x in q],*[0xffffffff if y is None else y for y in hyps if hc>1],*([mp] if mp is not None else [])); return s.th(p)
    def lems(s,L,pairs,rest,mp=False,p=0): s.op('LEMS',L,len(pairs)|mp<<29|p<<31,*[x for q in pairs for x in q],*rest); return s.th(p)
    def ded(s,x,y,p,q,al=0): s.op('DED',x,y,p,q|al<<31); return s.th(0)
    def fun(s,x,v,t,p=0): s.op('FUN',x,v|p<<31,s.T[t]); return s.th(p)
    def tinst(s,x,pairs,rest): s.op('TINST',x,len(pairs),*[s.T[t] for q in pairs for t in q],*rest); return s.th(0)
    def define(s,c,r): s.op('DEF',s.N[c],r); return s.nn(1),s.th(1)
    def end(s,t): s.op('END',t); return s
    def file(s,swap=None):
        st=b''.join(n[0].encode() for n in s.names); nw=[x for n in s.names for x in (len(n[0].encode()),n[1],n[2])]; tw=list(s.tw); vw=list(s.vw)
        if swap: nw,tw,vw,st=swap(nw,tw,vw,st)
        hb=[]; h=list(s.h)
        while h: c,h=h[:32],h[32:]; hb.append(sum(x<<2*i for i,x in enumerate(c)))
        pad=lambda w: struct.pack('<%dI'%len(w),*w)+b'\0'*(4*(len(w)&1)); pf=[0]*16
        hd=[0x544C4F48,0x31304C48,len(s.names),s.nt,s.nv,len(s.w),len(s.r),len(hb),len(st),len(tw),s.T[fn(A,A,B)],s.T[fn(fn(A,B),A)],16,0,0,0]
        return struct.pack('<16I',*hd)+pad(nw)+pad(tw)+pad(vw)+st+b'\0'*(-len(st)%8)+pad(s.w)+pad(s.r)+struct.pack('<%dQ'%len(hb),*hb)+pad(pf)
tests=[]
def good(f): tests.append((f.__name__,1,f)); return f
def bad(f): tests.append((f.__name__,0,f)); return f
pq=[('p',B,0),('q',B,1),('r',B,2)]; BB=fn(B,B,B)
# ---- structure
@good
def refl_ok(): s=Asm(vars=pq); return s.end(s.refl(s.v['p']))
@bad
def comb_not_function(): s=Asm(vars=pq); return s.end(s.refl(s.comb(s.v['p'],s.v['q'])))
@bad
def comb_wrong_type(): s=Asm(vars=pq+[('f',fn(A,B),3)]); return s.end(s.refl(s.comb(s.v['f'],s.v['q'])))
@bad
def abs_not_variable(): s=Asm(vars=pq,types=[fn(B,B)]); c=s.eqn(s.v['p'],s.v['q'],B); return s.end(s.refl(s.abs(c,s.v['p'],fn(B,B))))
@bad
def abs_wrong_type(): s=Asm(vars=pq,types=[fn(A,B)]); return s.end(s.refl(s.abs(s.v['p'],s.v['p'],fn(A,B))))
def _eqt(t): return [fn(t,t,B)]
@good
def eqn_ok(): s=Asm(vars=pq,types=_eqt(B)); return s.end(s.refl(s.eqn(s.v['p'],s.v['q'],B)))
@bad
def const_wrong_instance(): s=Asm(vars=pq,types=[fn(A,B,B)]); return s.end(s.refl(s.const('=',fn(A,B,B))))
@bad
def const_undefined(): s=Asm(vars=pq,names=[('zz',0,0)]); return s.end(s.refl(s.const('zz',B)))
@bad
def node_not_yet(): s=Asm(vars=pq); return s.end(s.refl(NB+3))
@bad
def node_after_reset(): s=Asm(vars=pq,types=_eqt(B)); e=s.eqn(s.v['p'],s.v['q'],B); s.op('RESET',0); return s.end(s.refl(e))
@bad
def theorem_after_reset(): s=Asm(vars=pq,types=_eqt(B)); e=s.refl(s.v['p']); s.op('RESET',0); return s.end(e)
@bad
def persistent_node_on_nursery(): s=Asm(vars=pq,types=_eqt(B)); c=s.const('=',fn(B,B,B)); x=s.comb(c,s.v['p'],1); return s.end(s.refl(x))
@bad
def persistent_theorem_on_nursery(): s=Asm(vars=pq,types=_eqt(B)); return s.end(s.refl(s.eqn(s.v['p'],s.v['q'],B),1))
@bad
def persistent_assumption_on_nursery(): s=Asm(vars=pq,types=_eqt(B)); return s.end(s.asm(s.eqn(s.v['p'],s.v['q'],B),1))
@bad
def steps_after_end():
    s=Asm(vars=pq,types=_eqt(B)); t=s.refl(s.eqn(s.v['p'],s.v['q'],B)); s.end(t); s.op('RESET',0); s.const('=',fn(B,B,B)); s.const('=',fn(B,B,B)); s.const('=',fn(B,B,B)); return s
@bad
def no_end(): s=Asm(vars=pq); s.refl(s.v['p']); return s
@bad
def two_ends(): s=Asm(vars=pq); t=s.refl(s.v['p']); s.end(t); return s.end(t)
# ---- rules
@good
def assume_ok(): s=Asm(vars=pq); return s.end(s.asm(s.v['p']))
@bad
def assume_not_bool(): s=Asm(vars=[('x',A,0)]); return s.end(s.asm(s.v['x']))
@bad
def eq_of_no_equation(): s=Asm(vars=pq); a=s.asm(s.v['p']); s.hint(0,0); return s.end(s.two('EQ',a,a))
@bad
def eq_types(): s=Asm(vars=pq+[('f',fn(A,B),3)]); a,b=s.refl(s.v['f']),s.refl(s.v['p']); s.hint(0,0); return s.end(s.two('EQ',a,b))
@bad
def eq_existing_other():
    s=Asm(vars=pq+[('f',fn(B,B),3)]); x=s.comb(s.v['f'],s.v['p']); a,b=s.refl(s.v['f']),s.refl(s.v['q']); s.hint(2); s.r.append(x); return s.end(s.two('EQ',a,b))
@good
def fun_ok(): s=Asm(vars=pq,types=[fn(B,B)]); s.hint(0); return s.end(s.fun(s.refl(s.v['p']),s.v['p'],fn(B,B)))
def _fun_hyp(bit):
    s=Asm(vars=[('p',B,0),('q',B,bit),('r',B,2)],types=[fn(B,B)]+_eqt(B)); e=s.eqn(s.v['p'],s.v['q'],B); a=s.asm(e); s.hint(0,0); return s.end(s.fun(a,s.v['q'],fn(B,B)))
@bad
def fun_free_in_hypothesis(): return _fun_hyp(1)
@bad
def fun_free_in_hypothesis_shared_bit(): return _fun_hyp(0)
@bad
def fun_not_variable(): s=Asm(vars=pq,types=[fn(B,B)]+_eqt(B)); e=s.eqn(s.v['p'],s.v['q'],B); a=s.refl(s.v['p']); s.hint(0); return s.end(s.fun(a,e,fn(B,B)))
@bad
def fun_type(): s=Asm(vars=pq,types=[fn(A,B)]); a=s.refl(s.v['p']); s.hint(0); return s.end(s.fun(a,s.v['p'],fn(A,B)))
@bad
def trans_middle(): s=Asm(vars=pq); return s.end(s.two('TRANS',s.refl(s.v['p']),s.refl(s.v['q'])))
def _trans(b1,b2):
    s=Asm(vars=pq,types=[fn(B,B)]); x=s.abs(s.v['p'],s.v[b1],fn(B,B)); y=s.abs(s.v['q'],s.v[b2],fn(B,B)); return s.end(s.two('TRANS',s.refl(x),s.refl(y)))
@good
def trans_alpha(): return _trans('p','q')
@bad
def trans_alpha_free(): return _trans('q','q')
@bad
def trans_alpha_free2(): return _trans('p','p')
@bad
def trans_alpha_type():
    s=Asm(vars=pq+[('x',A,4),('z',B,5)],types=[fn(B,B),fn(A,B)]); x=s.abs(s.v['p'],s.v['z'],fn(B,B)); y=s.abs(s.v['x'],s.v['z'],fn(A,B)); return s.end(s.two('TRANS',s.refl(x),s.refl(y)))
@good
def deduct_ok(): s=Asm(vars=pq); a,b=s.asm(s.v['p']),s.asm(s.v['q']); return s.end(s.ded(a,b,s.v['p'],s.v['q']))
@bad
def deduct_other_conclusion(): s=Asm(vars=pq); a,b=s.asm(s.v['p']),s.asm(s.v['q']); return s.end(s.ded(a,b,s.v['p'],s.v['r']))
@good
def beta_ok(): s=Asm(vars=pq,types=[fn(B,B)]); f=s.abs(s.v['p'],s.v['p'],fn(B,B)); return s.end(s.one('BETA',s.comb(f,s.v['p'])))
@bad
def beta_argument(): s=Asm(vars=pq,types=[fn(B,B)]); f=s.abs(s.v['p'],s.v['p'],fn(B,B)); return s.end(s.one('BETA',s.comb(f,s.v['q'])))
@bad
def beta_no_redex(): s=Asm(vars=pq+[('f',fn(B,B),3)]); return s.end(s.one('BETA',s.comb(s.v['f'],s.v['q'])))
# ---- lemmas, fast
ALL=(1<<64)-1
@good
def lemma_ok(): s=Asm(vars=pq); L=s.refl(s.v['p']); return s.end(s.lem(L,[(s.v['p'],s.v['q'])],bv=1))
@bad
def lemma_pair_type(): s=Asm(vars=pq+[('x',A,4)]); L=s.refl(s.v['p']); return s.end(s.lem(L,[(s.v['p'],s.v['x'])],bv=1))
@bad
def lemma_pair_no_variable(): s=Asm(vars=pq,types=_eqt(B)); e=s.eqn(s.v['p'],s.v['q'],B); L=s.refl(s.v['p']); return s.end(s.lem(L,[(e,s.v['p'])],bv=1))
@good
def lemma_discharge(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lem(L,hyps=[s.asm(s.v['p'])]))
@bad
def lemma_discharge_other(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lem(L,hyps=[s.asm(s.v['q'])]))
@bad
def lemma_discharge_other_bound(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lem(L,[(s.v['p'],s.v['r'])],hyps=[s.asm(s.v['q'])],bv=1))
def _two(x,y):                                           # f p p against f x y
    s=Asm(vars=pq+[('f',BB,3)]); ap=lambda a,b: s.comb(s.comb(s.v['f'],a),b); L=s.asm(ap(s.v['p'],s.v['p'])); return s.end(s.lem(L,hyps=[s.asm(ap(s.v[x],s.v[y]))],bv=1))
@good
def lemma_discharge_general(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lem(L,hyps=[s.asm(s.v['p'])],gen=1))
@bad
def lemma_discharge_other_general(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lem(L,hyps=[s.asm(s.v['q'])],gen=1))
@bad
def lemma_hides_hypothesis(): s=Asm(vars=pq); return s.end(s.lem(s.asm(s.v['p'])))
@bad
def lemma_hides_hypotheses(): s=Asm(vars=pq); s.op('DED',s.asm(s.v['p']),s.asm(s.v['q']),s.v['p'],s.v['q']); return s.end(s.lem(s.th(0),hyps=[None]))
@good
def lemma_same_value(): s=_two('q','q'); s.h=[0,0]; return s
@bad
def lemma_two_values(): s=_two('q','r'); s.h=[0,0]; return s
@good
def lemma_mp(): s=Asm(vars=pq,types=_eqt(B)); L=s.refl(s.v['p']); return s.end(s.lem(L,mp=s.asm(s.v['p'])))
@bad
def lemma_mp_other(): s=Asm(vars=pq); L=s.refl(s.v['p']); return s.end(s.lem(L,mp=s.asm(s.v['q'])))
@bad
def lemma_mp_no_equation(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lem(L,hyps=[None],mp=s.asm(s.v['p'])))
@bad
def lemma_wrong_result():
    s=Asm(vars=pq+[('f',fn(B,B),3)]); x=s.comb(s.v['f'],s.v['p']); y=s.comb(s.v['f'],s.v['r']); L=s.refl(x); s.hint(2,2); s.r+=[y,y]; return s.end(s.lem(L,[(s.v['p'],s.v['q'])],bv=1))
def _capture(mode,bitq=1,binder='q',val='q'):            # |- (\q. p) = (\q. p), p := q
    s=Asm(vars=[('p',B,0),('q',B,bitq),('r',B,2)],types=[fn(B,B)]); x=s.abs(s.v[binder],s.v['p'],fn(B,B)); y=s.abs(s.v['q'],s.v['q'],fn(B,B)); L=s.refl(x); pr=[(s.v['p'],s.v[val])]
    if mode=='new': s.hint(0,0); return s.end(s.lem(L,pr,bv=1))
    if mode=='old': s.hint(2,2); s.r+=[y,y]; return s.end(s.lem(L,pr,bv=1))
    if mode=='free': s.hint(2,2); s.r+=[y,y]; return s.end(s.lem(L,bv=1))
    return s.end(s.lems(L,pr,[y,y]))
@bad
def capture_new(): return _capture('new')
@bad
def capture_existing(): return _capture('old')
@bad
def capture_by_matching(): return _capture('free')
@bad
def capture_new_shared_bit(): return _capture('new',0)
@bad
def capture_existing_shared_bit(): return _capture('old',0)
def _kept(val,keep=1):                                   # |- (\\q. p) = (\\q. p), p := val, with the bit of q left in the filter
    s=Asm(vars=[('p',B,0),('q',B,1),('r',B,1)],types=[fn(B,B)]); x=s.abs(s.v['q'],s.comb(s.comb(s.const('=',fn(B,B,B)),s.v['p']),s.v['q']),fn(B,B),0,keep); L=s.refl(x); s.hint(0,0,0,0,0,0); return s.end(s.lem(L,[(s.v['p'],s.v[val])],bv=1))
@good
def kept_bit(): return _kept('r')
@bad
def kept_bit_captures(): return _kept('q')
@bad
def cleared_bit_captures(): return _kept('q',0)
@bad
def capture_slow(): return _capture('slow')
@bad
def capture_slow_shared_bit(): return _capture('slow',0)
@good
def no_capture_shared_bit(): return _capture('new',0,'q','r')
def _bound(mode):                                        # |- (\p. p) = (\p. p), p := q is not (\p. q)
    s=Asm(vars=pq,types=[fn(B,B)]); x=s.abs(s.v['p'],s.v['p'],fn(B,B)); y=s.abs(s.v['p'],s.v['q'],fn(B,B)); L=s.refl(x)
    if mode: return s.end(s.lems(L,[(s.v['p'],s.v['q'])],[y,y]))
    s.hint(0,0); return s.end(s.lem(L,[(s.v['p'],s.v['q'])],bv=ALL))
@good
def bound_closed():                                      # nothing to replace: the lemma itself
    s=Asm(vars=pq,types=[fn(B,B)]); x=s.abs(s.v['p'],s.v['p'],fn(B,B)); return s.end(s.lem(s.refl(x),[(s.v['p'],s.v['q'])],bv=ALL))
@bad
def bound_replaced():
    s=Asm(vars=pq+[('f',BB,3)],types=[fn(B,B)]); x=s.abs(s.v['p'],s.comb(s.comb(s.v['f'],s.v['p']),s.v['r']),fn(B,B)); L=s.refl(x); s.hint(0,0,0,0,0,0); return s.end(s.lem(L,[(s.v['p'],s.v['q'])],bv=ALL))
@bad
def bound_replaced_slow(): return _bound(1)
def _alpha(b2,bind=1):                                   # premise (\q. b2) for the hypothesis-like term (\p. p)
    s=Asm(vars=pq+[('g',fn(fn(B,B),B),3)],types=[fn(B,B)]); f=lambda v,b: s.comb(s.v['g'],s.abs(s.v[v],s.v[b],fn(B,B))); L=s.asm(f('p',bind and 'p' or 'r')); y=s.asm(f('q',b2)); s.hint(*[0]*4); return s.end(s.lem(L,hyps=[y],bv=4 if not bind else 0))
@good
def premise_alpha(): return _alpha('q')
@bad
def premise_alpha_free(): return _alpha('p')
@bad
def premise_alpha_captures(): return _alpha('q',0)
@bad
def lemma_hints_end(): s=Asm(vars=pq+[('f',fn(B,B),3)]); L=s.refl(s.comb(s.v['f'],s.v['p'])); return s.end(s.lem(L,[(s.v['p'],s.v['q'])],bv=1))
# ---- lemmas, slow
def _head(prem,mpv='p'):                                 # {f p q} |- f p q with f := (=)
    s=Asm(vars=pq+[('f',BB,3)],types=_eqt(B)); c=s.const('=',BB); e=s.comb(s.comb(c,s.v['p']),s.v['q']); z=s.comb(s.comb(c,s.v['p']),s.v['p']); L=s.asm(s.comb(s.comb(s.v['f'],s.v['p']),s.v['q'])); m=s.asm(s.v[mpv])
    y,t=(s.asm(e),e) if prem else (s.refl(s.v['p']),z); return s.end(s.lems(L,[(s.v['f'],c)],[y,t,m,e,s.v[mpv]],True))
@good
def slow_equation_by_instance(): return _head(1)
@bad
def slow_equation_wrong_premise(): return _head(0)
@bad
def slow_equation_wrong_mp(): return _head(1,'r')
@bad
def slow_kept_other(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lems(L,[(s.v['p'],s.v['q'])],[P|s.v['r'],s.v['q']]))
@good
def slow_kept(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lems(L,[(s.v['p'],s.v['q'])],[P|s.v['q'],s.v['q']]))
@bad
def slow_other_result(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lems(L,[(s.v['p'],s.v['q'])],[P|s.v['q'],s.v['r']]))
# ---- types
@good
def tinst_ok(): s=Asm(vars=[('x',A,0),('x',B,1)]); return s.end(s.tinst(s.refl(s.v[('x',A)]),[(A,B)],[s.v[('x',B)]]*2))
@bad
def tinst_half(): s=Asm(vars=[('x',A,0),('x',B,1)]); return s.end(s.tinst(s.refl(s.v[('x',A)]),[(A,B)],[s.v[('x',A)],s.v[('x',B)]]))
@bad
def tinst_constant_half(): s=Asm(types=_eqt(B)); a,b=s.const('=',fn(A,A,B)),s.const('=',BB); return s.end(s.tinst(s.refl(a),[(A,B)],[a,b]))
@bad
def tinst_other_name(): s=Asm(vars=[('x',A,0),('y',B,1)]); return s.end(s.tinst(s.refl(s.v['x']),[(A,B)],[s.v['y']]*2))
@bad
def tinst_captures():
    s=Asm(vars=[('x',A,0),('x',B,1)],types=[fn(A,B),fn(B,B)]); a=s.abs(s.v[('x',A)],s.v[('x',B)],fn(A,B)); b=s.abs(s.v[('x',B)],s.v[('x',B)],fn(B,B)); return s.end(s.tinst(s.refl(a),[(A,B)],[b,b]))
@good
def tinst_merges_free():                                 # x:A and x:bool become one free variable: allowed
    s=Asm(vars=[('x',A,0),('x',B,1),('f',fn(A,B,B),2),('f',fn(B,B,B),3)],types=[fn(B,B)]); t=s.comb(s.comb(s.v[('f',fn(A,B,B))],s.v[('x',A)]),s.v[('x',B)]); u=s.comb(s.comb(s.v[('f',fn(B,B,B))],s.v[('x',B)]),s.v[('x',B)]); return s.end(s.tinst(s.refl(t),[(A,B)],[u,u]))
@bad
def tinst_captures_deep():                               # \x:A. f x (x:bool), where the free x is caught
    s=Asm(vars=[('x',A,0),('x',B,1),('f',fn(A,B,B),2),('f',fn(B,B,B),3)],types=[fn(A,B),fn(B,B)]); t=s.abs(s.v[('x',A)],s.comb(s.comb(s.v[('f',fn(A,B,B))],s.v[('x',A)]),s.v[('x',B)]),fn(A,B)); u=s.abs(s.v[('x',B)],s.comb(s.comb(s.v[('f',fn(B,B,B))],s.v[('x',B)]),s.v[('x',B)]),fn(B,B)); return s.end(s.tinst(s.refl(t),[(A,B)],[u,u]))
@bad
def tinst_swaps():                                       # the two sides of an application are not exchanged
    s=Asm(vars=[('x',A,0),('y',A,1),('x',B,2),('y',B,3),('f',fn(A,A,B),4),('f',fn(B,B,B),5)]); t=s.comb(s.comb(s.v[('f',fn(A,A,B))],s.v[('x',A)]),s.v[('y',A)]); u=s.comb(s.comb(s.v[('f',fn(B,B,B))],s.v[('y',B)]),s.v[('x',B)]); return s.end(s.tinst(s.refl(t),[(A,B)],[u,u]))
@bad
def tinst_no_variable(): s=Asm(vars=[('x',A,0),('x',B,1)]); return s.end(s.tinst(s.refl(s.v[('x',B)]),[(B,A)],[s.v[('x',A)]]*2))
# ---- definitions
def _T(s,p=1): i=s.abs(s.v['p'],s.v['p'],fn(B,B),p); return s.eqn(i,i,fn(B,B),p)
DT=dict(types=[fn(B,B)]+_eqt(fn(B,B)),names=[('T',0,0)])
@good
def define_ok(): s=Asm(vars=pq,**DT); return s.end(s.define('T',_T(s))[1])
@bad
def define_twice(): s=Asm(vars=pq,**DT); t=_T(s); s.define('T',t); return s.end(s.define('T',t)[1])
@bad
def define_open(): s=Asm(vars=pq,**DT); return s.end(s.define('T',s.v['p'])[1])
@bad
def define_nursery(): s=Asm(vars=pq,**DT); return s.end(s.define('T',_T(s,0))[1])
@bad
def define_equality(): s=Asm(vars=pq,**DT); return s.end(s.define('=',_T(s))[1])
@bad
def define_hidden_type_variable():
    s=Asm(vars=[('x',A,0)],types=[fn(A,A)]+_eqt(fn(A,A)),names=[('T',0,0)]); i=s.abs(s.v['x'],s.v['x'],fn(A,A),1); return s.end(s.define('T',s.eqn(i,i,fn(A,A),1))[1])
@bad
def define_itself():
    s=Asm(vars=pq,**DT); c=s.const('T',B,1); return s.end(s.define('T',c)[1])
# new type N of the booleans equal to themselves: P = \p. p = p
def _tdef(op='N',ar=1,lv=1,hyp=0,opn=0,use=1,th2=None,names=('mk','dest'),extra=(),early=0):
    N=('N',) ; s=Asm(vars=pq+([('n',N,7)] if not early else [('n',N,7)]),types=[fn(B,B),fn(B,N),fn(N,B)]+_eqt(B)+_eqt(N)+[B],names=[('N',ar,lv),('mk',0,0),('dest',0,0),*extra])
    if early: return s.end(s.refl(s.const('=',fn(N,N,B))))
    z=s.v['r'] if opn else s.v['p']; body=s.eqn(z,z,B,1); Pr=s.abs(s.v['p'],body,fn(B,B),1); red=s.comb(Pr,s.v['p'],1); b=s.one('BETA',red,1)       # |- P p = (p = p)
    r=s.refl(z,1); w=a=s.asm(red,1)
    if not hyp:                                          # (p = p) = P p  by  EQ on  |- b = b
        c=s.const('=',BB,1); e1=s.refl(c,1); s.hint(1,1); h=s.two('EQ',e1,b,1); s.n[1]+=2
        e2=s.refl(red,1); s.hint(1,1); g=s.two('EQ',h,e2,1); s.n[1]+=2; k=s.refl(red,1)       # |- (P p = P p) = ((p = p) = P p)
        sy=s.lem(g,mp=k,p=1); w=s.lem(sy,mp=r,p=1)
    s.op('TDEF',w,s.N['N'],s.N[names[0]],s.N[names[1]],s.T[N],s.T[fn(B,N)],s.T[fn(N,B)]); s.op('VARS',1); n=s.nn(1)
    mk,de=s.const('mk',fn(B,N),1),s.const('dest',fn(N,B),1)
    if th2 is None: l=s.comb(mk,s.comb(de,n,1),1); s.op('TDEF2',0,0,l,n)
    else: u=s.comb(de,s.comb(mk,s.v['q'],1),1); l=s.comb(Pr,s.v[th2],1); e=s.eqn(u,s.v['q'],B,1); s.op('TDEF2',0,1,l,e)
    return s.end(s.th(0))
@good
def typedef_ok(): return _tdef()
@good
def typedef_second(): return _tdef(th2='q')
@bad
def typedef_second_other(): return _tdef(th2='r')
@bad
def typedef_hypothesis(): return _tdef(hyp=1)
@bad
def typedef_open(): return _tdef(opn=1)
@bad
def typedef_level(): return _tdef(lv=2)
@bad
def typedef_same_names(): return _tdef(names=('mk','mk'))
@bad
def typedef_used_before(): return _tdef(early=1)
@bad
def typedef_other_operator_same_level(): return _tdef(extra=[('M',1,1)])
# ---- tables
def _tab(f):
    s=Asm(vars=pq,types=[fn(B,B)]); s.end(s.refl(s.v['p'])); s.swap=f; return s
@bad
def variable_twice(): return _tab(lambda n,t,v,st:(n,t,v[:3]+v[:2]+v[5:],st))
@bad
def variables_unordered(): return _tab(lambda n,t,v,st:(n,t,v[3:6]+v[:3]+v[6:],st))
@bad
def name_twice(): return _tab(lambda n,t,v,st:(n,t,v,st[:-1]+st[-2:-1]))
@bad
def name_fixed_again(): return _tab(lambda n,t,v,st:(n,t,v,st[:-3]+b'A'+st[-2:]))
@bad
def type_twice():
    s=Asm(vars=pq,types=[fn(B,B),fn(A,A)]); s.end(s.refl(s.v['p'])); i=s.T[fn(B,B)]; s.swap=lambda n,t,v,st:(n,_dup(t),v,st); return s
def _dup(t):                                             # the last type again in place of itself: fun of the same arguments twice
    return t[:-3]+t[-6:-3]
@bad
def file_short(): s=Asm(vars=pq); s.end(s.refl(s.v['p'])); s.cut=8; return s
# ---- limits, both found by a second reader: the kernel accepted |- F with them
@bad
def capture_after_many_binders():                        # 2^32 binders are passed: a counter that wrapped forgot the one that catches q
    ct=[B]
    for i in range(32): ct.append(fn(B,ct[-1]))
    s=Asm(vars=[('p',B,0),('q',B,1),('r',B,2),('y',B,3),('h',fn(ct[-1],B),4),('f',BB,5)],types=ct); v=s.v
    def pad(t):
        for i in range(32): t=s.abs(v['y'],t,ct[i+1])
        t=s.comb(v['h'],t)
        for i in range(26): t=s.comb(s.comb(v['f'],t),t)
        return t
    c=s.const('=',BB); eq=lambda x,y: s.comb(s.comb(c,x),y); lq=s.abs(v['q'],v['p'],fn(B,B)); L0=s.one('BETA',s.comb(lq,v['q'])); s.hint(0); L1=s.lem(L0,[(v['q'],v['r'])],bv=2); red=s.nn(0)   # |- (\\q. p) r = p
    a=pad(v['p']); X=eq(a,a); b=pad(v['q']); Y=eq(b,b); A1=s.asm(X); D=s.ded(A1,L1,X,eq(red,v['p'])); L2=s.lem(D,hyps=[None],mp=A1)   # a = a |- (\\q. p) r = p
    s.hint(0,0,2); s.r.append(Y); L3=s.lem(L2,[(v['p'],v['q'])],hyps=[None],bv=1); return s.end(s.lem(L3,hyps=[s.refl(b)]))
@bad
def too_many_names():                                    # a name must fit in 27 bits of a node, or two variables look the same
    s=Asm(vars=pq); s.end(s.refl(s.v['p'])); n=(1<<26)+2; b=bytearray(s.file()[:64]); struct.pack_into('<I',b,8,n); struct.pack_into('<10I',b,12,0,0,0,0,0,0,0,0,0,16); s.sparse=(bytes(b),64+((3*n+1)//2)*8+64); return s
# ---- node 0: no term, and as a right side it means "none"; the kernel accepted |- F with the first of these
@bad
def tinst_right_side_zero(): s=Asm(vars=pq); return s.end(s.tinst(s.refl(s.v['p']),[],[s.v['p'],0]))     # |- p = p  gives  |- p
@bad
def tinst_left_side_zero(): s=Asm(vars=pq); return s.end(s.tinst(s.refl(s.v['p']),[],[0,s.v['p']]))
@bad
def refl_zero(): s=Asm(vars=pq); return s.end(s.refl(0))
@bad
def assume_zero(): s=Asm(vars=pq); return s.end(s.asm(0))
@bad
def equation_with_zero(): s=Asm(vars=pq,types=_eqt(B)); return s.end(s.asm(s.eqn(s.v['p'],0,B)))            # would be stored as |- p
@bad
def zero_equals(): s=Asm(vars=pq,types=_eqt(B)); return s.end(s.refl(s.eqn(0,s.v['p'],B)))
@bad
def abs_of_zero(): s=Asm(vars=pq,types=[fn(B,B)]); return s.end(s.refl(s.abs(s.v['p'],0,fn(B,B))))
@bad
def lemma_value_zero(): s=Asm(vars=pq); L=s.asm(s.v['p']); return s.end(s.lem(L,[(s.v['p'],0)],hyps=[None],bv=1))
# ---- a goal that is an equation: p = p, and four other ones
HEAD='HOLTrace 1\nb0bool\nb2!!fun\nb2@!fun\n'              # bool, bool>bool, bool>bool>bool
GOALS=[('equation_goal',1,HEAD+'c!=\nd#p\ne@@!\ne#!@\nX!\n'),
 ('equation_goal_type_of_eq',0,HEAD+'b2#!fun\nc!=\nd$p\ne#@!\ne$!@\nX!\n'),
 ('equation_goal_other_side',0,HEAD+'c!=\nd#p\nd#q\ne@#@\ne#!@\nX!\n'),
 ('equation_goal_type_of_side',0,HEAD+'c!=\nd@p\nd#p\ne@##\ne#!#\nX!\n'),
 ('equation_goal_two_requests',0,HEAD+'c!=\nd#p\ne@@!\ne#!@\nX@\nX!\n')]
if __name__=='__main__':
    here=os.path.dirname(os.path.abspath(__file__)); chk=sys.argv[1] if len(sys.argv)>1 else here+'/../build/flt2s/bin/chk'; d=tempfile.mkdtemp(); wrong=0
    def one(x):
        name,want,f=x; s=f(); b=s.file(getattr(s,'swap',None)); b=b[:len(b)-getattr(s,'cut',0)]; p=d+'/'+name; b,z=getattr(s,'sparse',(b,len(b)))
        with open(p,'wb') as o: o.write(b); o.truncate(z)
        return subprocess.run([chk,p],capture_output=True,text=True,timeout=300)
    with ThreadPoolExecutor(4) as ex: runs=list(ex.map(one,tests))
    for (name,want,f),r in zip(tests,runs):
        got=r.returncode==0; msg=(r.stderr.strip() or r.stdout.strip()).split('\n')[-1][:70]
        if got!=bool(want) or (not got and r.returncode!=1): wrong+=1; print('WRONG  ',end='')
        elif '-v' not in sys.argv[2:]: continue
        print('%-38s %-4s %s: %s'%(name,'good' if want else 'bad','accepted' if got else 'refused' if r.returncode==1 else 'exit %d'%r.returncode,msg))
    for name,want,g in GOALS:
        p=d+'/'+name; open(p,'wb').write(refl_ok().file()); open(p+'.50','w').write(g); r=subprocess.run([chk,'-g',p+'.50',p],capture_output=True,text=True,timeout=60); got=r.returncode==0
        if got!=bool(want) or (not got and r.returncode!=1): wrong+=1; print('WRONG  ',end='')
        elif '-v' not in sys.argv[2:]: continue
        print('%-38s %-4s %s: %s'%(name,'good' if want else 'bad','accepted' if got else 'refused' if r.returncode==1 else 'exit %d'%r.returncode,(r.stderr.strip() or r.stdout.strip()).split('\n')[-1][:70]))
    print('%d true and %d false proofs, %d wrong verdicts'%(sum(t[1] for t in tests),sum(not t[1] for t in tests),wrong)); shutil.rmtree(d); sys.exit(wrong>0)
