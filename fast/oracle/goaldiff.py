"""goal.h against a separate, slow reading of the goals file: definitions, type definitions with their type variables,
axioms and the theorem are compared as structural terms. Prints a line with ACCEPTED if only the kernel accepts.
goaldiff.py SEED COUNT [FILE.ls]    random files, or this file, each with its own goals file and damaged ones"""
import sys,random,struct,subprocess,os,tempfile
HERE=os.path.dirname(os.path.abspath(__file__)); BIN=os.environ.get('BIN',HERE+'/build'); sys.path[:0]=[HERE,HERE+'/..']; sys.dont_write_bytecode=True; sys.setrecursionlimit(100000)
import oracle as O
from oracle import mk,ty,fun,eq,absv,BOOL
NB=1<<22; ONE=1<<31; AM=(1<<27)-1
DIG='0123456789ABCDEFGHIJKLMNOPQRSTUV'
class Proof:
    def __init__(s,path):
        b=subprocess.run([BIN+'/step',path,'1','0'],capture_output=True).stdout; p=[0]
        def us(n): r=struct.unpack_from('<%dI'%n,b,p[0]); p[0]+=4*n; return r
        u=lambda: us(1)[0]
        s.names=[]
        for i in range(u()): l,a,lv=us(3); s.names.append(b[p[0]:p[0]+l].decode()); p[0]+=l
        s.types=[]
        for i in range(u()): op,n=us(2); a=us(n); s.types.append((op&1,s.names[op>>1],a))
        us(2); s.node={}; s.thm={}; s.items=[]; s.ax=[]; s.final=None; s.nt={}
        while True:
            t=u()
            if t==0: break
            w=us(u())
            for a in (0,1):
                for j in range(u()): i,a_,b_,t_,_,_=us(6); s.node[i]=(a_>>29,a_&AM,b_,t_)
            for a in (0,1):
                for j in range(u()): i,l,r,h,_,_,n=us(7); s.thm[i]=(l,r,us(n))
            for j in range(u()): us(2)
            op=w[0]&31; x=w[0]>>5
            if op==14: s.items.append(('C',s.names[x],w[1]))
            if op==15: l=s.thm[x][0]; P=s.node[l][1]; s.items.append(('A',s.node[s.node[l][2]][3],P,*[s.names[z] for z in w[1:4]])); s.nt[s.names[w[1]]]=w[4]
            if op==13: s.ax.append(x)
            if op==19: s.final=s.thm[x]
    def tree(s,i):                                        # with names, as the goals file has it
        k,a,b,t=s.node[i]
        return ('v' if k==1 else 'c',s.names[a],s.T(t)) if k<3 else ('@' if k==3 else '\\',s.tree(a),s.tree(b))
    def newty(s,o): return s.T(s.nt[o])[1:]
    def T(s,t): v,n,a=s.types[t]; return ('v',n) if v else (n,*[s.T(x) for x in a])
def num(n):
    r=''
    while True:
        r=DIG[n%32]+r; n//=32
        if not n: return r+' '
def typ(t):
    if t[0] in 'vc' and len(t)==3 and isinstance(t[1],str) : return t[2]
    if t[0]=='@': return typ(t[1])[2]
    return ('fun',typ(t[1]),typ(t[2]))
class Exp:
    def __init__(s,R): s.o=['HOLTrace 1']; s.ty={}; s.tm={}; s.nt=s.nm=0; s.R=R
    def ref(s,k,n):
        d=n-k; r=s.R.randrange(3)
        return num(k) if r==0 or d>10 and r==1 else '!@#$%^&*()'[d-1] if d<=10 else '-'+num(d)
    def t(s,t):
        if t not in s.ty:
            if t[0]=='v' and len(t)==2 and isinstance(t[1],str): l='a'+t[1]
            else: a=[s.t(x) for x in t[1:]]; l='b'+num(len(a))+''.join(s.ref(x,s.nt) for x in a)+t[0]
            s.o.append(l); s.ty[t]=s.nt; s.nt+=1
        return s.ty[t]
    def m(s,t):
        if t not in s.tm:
            y=s.t(typ(t))
            if t[0] in 'vc': l=('d' if t[0]=='v' else 'c')+s.ref(y,s.nt)+t[1]
            else: a,b=s.m(t[1]),s.m(t[2]); l=('e' if t[0]=='@' else 'f')+s.ref(y,s.nt)+s.ref(a,s.nm)+s.ref(b,s.nm)
            s.o.append(l); s.tm[t]=s.nm; s.nm+=1
        return s.tm[t]
B_=('bool',)
def teq(a,b): y=typ(a); return ('@',('@',('c','=',('fun',y,('fun',y,B_))),a),b)
def export(p,R,axlines=True):
    e=Exp(R)
    for it in p.items:
        if it[0]=='C': r=p.tree(it[2]); k=e.m(teq(('v',it[1],typ(r)),r)); e.o.append('C'+e.ref(k,e.nm)+it[1])
        else: k=e.t(p.T(it[1])); q=e.m(p.tree(it[2])); e.o+=['t!','A'+e.ref(k,e.nt)+e.ref(q,e.nm)+'!]'+']'.join([*it[3:],*[x[1] for x in p.newty(it[3])]])+']']
    if axlines:
        for a in p.ax: 
            if R.random()<.8: k=e.m(p.tree(a)); e.o.append('X'+e.ref(k,e.nm))
    l,r,h=p.final; g=p.tree(l) if not r else teq(p.tree(l),p.tree(r)); k=e.m(g); e.o.append('X'+e.ref(k,e.nm)); return e.o
# ---- the separate reading
class No(Exception): pass
def no(c,*m):
    if not c: raise No(*m)
def parse(lines):
    no(lines[0]=='HOLTrace 1'); ty_=[];tm=[];C=[];A=[];X=[]; cur=0
    for L in lines[1:]:
        no(L,'empty'); c,r=L[0],L[1:]
        pos=[0]
        def n_():
            i=pos[0]; v=0; k=i
            while k<len(r) and r[k] in DIG: v=v*32+DIG.index(r[k]); k+=1
            if k==i: no(k<len(r) and r[k]==' ','number'); pos[0]=k+1; return 0
            if k<len(r) and r[k]==' ': k+=1
            no(v<1<<32); pos[0]=k; return v
        def ref(tab):
            i=pos[0]; no(i<len(r),'short'); n=len(tab)
            if r[i] in '!@#$%^&*()': pos[0]+=1; v=n-1-'!@#$%^&*()'.index(r[i])
            elif r[i]=='-': pos[0]+=1; d=n_(); no(d>0); v=n-d
            else: v=n_()
            no(0<=v<n,'reference'); return tab[v]
        if c=='a': no(r.isprintable() and r.isascii()); ty_.append(('v',r))
        elif c=='b': k=n_(); no(k<=14); a=[ref(ty_) for _ in range(k)]; ty_.append((r[pos[0]:],*a))
        elif c in 'cd': t=ref(ty_); tm.append(('v' if c=='d' else 'c',r[pos[0]:],t))
        elif c in 'ef': ref(ty_); a=ref(tm); b=ref(tm); no(pos[0]==len(r)); tm.append(('@' if c=='e' else '\\',a,b))
        elif c=='C': t=ref(tm); C.append((r[pos[0]:],t))
        elif c=='A': t=ref(ty_); P=ref(tm); q=r[pos[0]:].split(']'); no(len(q)>=5 and q[-1]==''); A.append((t,P,*q[1:4],tuple(q[4:-1])))
        elif c=='X': X.append(ref(tm)); no(pos[0]==len(r))
        elif c in 'tRUBEFVPZSTD/': pass
        else: raise No('line')
    return C,A,X
def cty(t): return ty(('v',t[1])) if t[0]=='v' and len(t)==2 and isinstance(t[1],str) else ty((t[0],*[cty(x) for x in t[1:]]))
def can(t):
    if t[0] in 'vc' : return mk((t[0],t[1],cty(t[2])))
    if t[0]=='@': return mk(('@',can(t[1]),can(t[2])))
    no(t[1][0]=='v'); return absv(can(t[1]),can(t[2]))
def consts(t,out): 
    st=[t]
    while st:
        t=st.pop()
        if t[0]=='c': out.append(('k',t[1]))
        if t[0] in 'vc': ops(t[2],out)
        else: st+=[t[1],t[2]]
    return out
def ops(t,out):
    if t[0]=='v' and len(t)==2 and isinstance(t[1],str): return
    if t[0] not in('bool','fun','ind'): out.append(('t',t[0]))
    for x in t[1:]: ops(x,out)
TA,TB_=('v','A'),('v','B'); F=lambda *a: a[0] if len(a)==1 else ('fun',a[0],F(*a[1:]))
v=lambda n,t:('v',n,t); c=lambda n,t:('c',n,t); ap=lambda f,*a: f if not a else ap(('@',f,a[0]),*a[1:]); lam=lambda x,b:('\\',x,b)
def bind(q,x,b): return ap(c(q,F(F(x[2],B_),B_)),lam(x,b))
imp=lambda a,b: ap(c('==>',F(B_,B_,B_)),a,b)
def axioms():
    AB=F(TA,TB_); t=v('t',AB); x=v('x',TA); P=v('P',F(TA,B_)); I=('ind',); f=v('f',F(I,I)); one=c('ONE_ONE',F(F(I,I),B_)); onto=c('ONTO',F(F(I,I),B_))
    return [bind('!',t,teq(lam(x,ap(t,x)),t)), bind('!',P,bind('!',x,imp(ap(P,x),ap(P,ap(c('@',F(F(TA,B_),TA)),P))))), bind('?',f,ap(c('/\\',F(B_,B_,B_)),ap(one,f),ap(c('~',F(B_,B_)),ap(onto,f))))]
def extra():
    AB=F(TA,TB_); f=v('f',AB); x1,x2,x,y=v('x1',TA),v('x2',TA),v('x',TA),v('y',TB_)
    return {'ONE_ONE':lam(f,bind('!',x1,bind('!',x2,imp(teq(ap(f,x1),ap(f,x2)),teq(x1,x2))))),'ONTO':lam(f,bind('!',y,bind('?',x,teq(y,ap(f,x)))))}
def spec(p,lines):
    """raises No if the goals file is not answered by the proof"""
    C,A,X=parse(lines); no(X,'no goal'); pd={i[1]:i[2] for i in p.items if i[0]=='C'}; pt={i[3]:i for i in p.items if i[0]=='A'}
    known={('k','='),('k','@')}; gC={}; gT={}
    for n,t in C: no(n not in gC,'twice'); gC[n]=t
    for t,P,o,a,r,vs in A: gT.setdefault(o,(t,P,a,r,vs)); no(can(gT[o][1])==can(P) and gT[o][2:]==(a,r,vs))
    byc={}; 
    for o,(t,P,a,r,vs) in gT.items(): byc[a]=o; byc[r]=o
    ok={}
    def same(k):                                          # is this name the same thing on both sides, and all it depends on?
        if k in known: return
        if k in ok: no(ok[k],'cyclic'); return
        ok[k]=False; K,n=k
        if K=='k' and n in gC:
            t=gC[n]; no(t[0]=='@' and t[1][0]=='@' and t[1][1][:2]==('c','='),'definition'); rhs=t[2]; no(t[1][2]==('v',n,typ(rhs)),'defined variable'); no(n in pd,'not defined in the proof')
            no(typ(t[1][1])==F(typ(rhs),typ(rhs),B_)); no(can(rhs)==can(p.tree(pd[n])),'other definition'); [same(q) for q in set(consts(rhs,[]))]
        else:
            o=n if K=='t' else byc.get(n); no(o in gT and o in pt,'unknown name %s'%n); t,P,a,r,vs=gT[o]; it=pt[o]; no(tuple(x[1] for x in p.newty(o))==vs,'type variables of %s'%o); no(can(P)==can(p.tree(it[2])) and (a,r)==it[4:6] and t==p.T(it[1]),'other type definition'); ops(t,[]); [same(q) for q in set(consts(P,[]))]
        ok[k]=True
    g=X[-1]; [same(q) for q in set(consts(g,[]))]
    l,r,h=p.final; no(not h,'hypotheses'); no(can(g)==(eq(can(p.tree(l)),can(p.tree(r))) if r else can(p.tree(l))),'other theorem')
    ax=[can(p.tree(a)) for a in p.ax]
    for x in X[:-1]: no(can(x) in ax,'X is no axiom')
    three={can(a):a for a in axioms()}; ex=extra()
    for a in ax:
        no(a in three,'axiom')
        for q in set(consts(three[a],[])):
            if q[1] in ex and q not in known and q[1] not in gC: no(q[1] in pd and can(p.tree(pd[q[1]]))==can(ex[q[1]]),'ONE_ONE'); [same(z) for z in set(consts(ex[q[1]],[]))]
            else: same(q)
def damage(R,o):
    o=list(o); names=[l[l.rfind(' ')+1:] for l in o if l[0] in 'C']+['!','?','==>','T','=','@','N1','d0','d1','mk1','de1','x','y','p','A','B','bool','ind','zz','zy']
    for _ in range(R.choice([1,1,1,2,3])):
        i=R.randrange(1,len(o)); 
        if R.random()<.5: i=max(1,len(o)-1-R.randrange(min(40,len(o)-1)))
        if R.random()<.3: k=[j for j,l in enumerate(o) if l[0] in 'CAX']; i=R.choice(k or [i])
        l=o[i]; r=R.randrange(11)
        if r==0: del o[i]
        elif r==1: o.insert(i,R.choice(o[1:]))
        elif r==2: j=min(len(o)-1,i+1); o[i],o[j]=o[j],o[i]
        elif r==3: o.insert(i,l)
        elif r==4 and l[0] in 'cdaCb': 
            k=max([0]+[l.rfind(z) for z in ' !@#$%^&*()'])
            o[i]=l[:max(1,k+1)]+R.choice(names)
        elif r==5: o[i]=R.choice('abcdefCXAt')+l[1:]
        elif r in(6,7) and l[0]=='A' and R.random()<.6:      # its type variables
            q=l.split(']'); z=q[4:-1]; k=R.randrange(6)
            if k==0 and z: z=z[:-1]
            elif k==1: z=z+[R.choice(['A','C','D','zz',''])]
            elif k==2: R.shuffle(z)
            elif k==3 and z: z[R.randrange(len(z))]=R.choice(['A','C','D','zz','','bool','N1'])
            o[i]=']'.join(q[:4]+z+['' if k!=4 else R.choice(['A',' ','x'])])
            if k==5: o[i]=o[i][:-1]
        elif r==6 and l[0]=='A' and ']' in l: q=l.split(']'); a,b=R.randrange(1,len(q)),R.randrange(1,len(q)); q[a],q[b]=(q[b],q[a]) if R.random()<.5 else (R.choice(names),q[b]); o[i]=']'.join(q)
        else:
            if len(l)>1: j=R.randrange(1,len(l)); o[i]=l[:j]+R.choice('!@#$%^&*()'+'0123456789'+'- ')+l[j+R.randrange(2):]
        if len(o)<2: break
    return o
def chk(path,o,tmp):
    open(tmp,'w').write('\n'.join(o)+'\n'); r=subprocess.run([BIN+'/chk','-g',tmp,path],capture_output=True,text=True); return r.returncode==0,(r.stderr.strip() or 'ok').split('\n')[-1],r.returncode
def verdict(p,o):
    try: spec(p,o); return True,'ok'
    except No as e: return False,str(e)
    except (O.Bad,IndexError,KeyError,TypeError) as e: return False,repr(e)
if __name__=='__main__':
    import gen
    seed,N=int(sys.argv[1]),int(sys.argv[2]); d=tempfile.mkdtemp(prefix='goaldiff-')+'/x'; cnt={}; wrong=0; why={}
    def test(p,path,o,tag):
        global wrong
        a,ma,rc=chk(path,o,d+'.50'); b,mb=verdict(p,o); cnt[tag,a,b]=cnt.get((tag,a,b),0)+1
        if a and not b: wrong+=1; print('ACCEPTED, but:',mb,'seed',seed); open('wrong%d_%d.50'%(seed,wrong),'w').write('\n'.join(o)+'\n'); open('wrong%d_%d.ls'%(seed,wrong),'wb').write(open(path,'rb').read()); print('  kept as wrong%d_%d'%(seed,wrong))
        if b and not a: why[ma]=why.get(ma,0)+1
        if rc not in(0,1): print('exit',rc)
    R=random.Random(seed)
    if len(sys.argv)>3: p=Proof(sys.argv[3])
    for i in range(N):
        if len(sys.argv)<=3:
            s=gen.build(R,False); open(d+'.ls','wb').write(s.file()); path=d+'.ls'; p=Proof(path)
            if p.final is None: continue
            for c_ in (O.X,O.Xix,O.FV,O.TY,O.VBx): c_.clear()
        else: path=sys.argv[3]
        o=export(p,R); test(p,path,o,'exact')
        for k in range(12 if len(sys.argv)<=3 else 1): test(p,path,damage(R,o),'damaged')
    print('seed',seed,{'%s chk=%d spec=%d'%k:n for k,n in cnt.items()},'refused by chk only:',why)
    for x in ('.ls','.50'):
        if os.path.exists(d+x): os.remove(d+x)
    os.rmdir(os.path.dirname(d)); sys.exit(wrong>0)
