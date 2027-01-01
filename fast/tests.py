"""Tests of the binary checker.   tests.py hanno | fuzz FILE.ls N [SEED] | big FILE.ls N [SEED] | goals GOALS FILE.ls N [SEED]

hanno: every file of holtrace-opt's own tests (valid and invalid) through
  conv and chk; the verdict of `holtrace-opt validate` is the reference.
fuzz: damaged copies of a small binary proof. A copy that chk accepts is
  exported with exp and must be valid for `holtrace-opt validate`.
big: the same for a large proof, fewer at a time.
goals: damaged copies of a goals file, half of them damaged in a line that the
  statement depends on. `statement` below reads the definitions, the type
  definitions and the goal a second time, on its own; a damaged file that chk
  accepts must still state exactly the same."""
import os,random,subprocess,sys,tempfile,collections,glob,struct
from concurrent.futures import ThreadPoolExecutor
R=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); D=R+'/build/flt2s/'; B=D+'bin/'; H=D+'holtrace-opt/target/release/holtrace-opt'
T=tempfile.mkdtemp(prefix='fast-tests-')
def run(a,t=120,env=None):
    try: p=subprocess.run(a,capture_output=True,timeout=t,env=env); return p.returncode,(p.stdout+p.stderr).decode(errors='replace')
    except subprocess.TimeoutExpired: return 'timeout',''
def hanno():
    fs=sorted(glob.glob(D+'holtrace-opt/crates/fastcheck/tests/v1/*.50')); res=collections.Counter(); odd=[]
    def one(f):
        ref=run([H,'validate',f])[0]; o=T+'/'+os.path.basename(f)+'.ls'; c=run([B+'conv',f,o]); k=run([B+'chk',o]) if c[0]==0 else (None,'')
        return f,ref,c,k
    with ThreadPoolExecutor(6) as ex:
        for f,ref,c,k in ex.map(one,fs):
            ok=k[0]==0; res[(('valid' if ref==0 else 'invalid'),('accepted' if ok else 'refused'))]+=1
            if ok!=(ref==0): odd.append((os.path.basename(f),ref,(c[1].strip().splitlines() or [''])[0 if c[0] else -1][:90],c[0],k[0]))
    print(len(fs),'files:',dict(res)); [print('  ',*x) for x in odd]
    lost=[x[0] for x in odd if x[1]==0 and not x[0].startswith('claim')]; print('valid files without claims that were refused:',len(lost),*lost); return not lost and not any(r=='invalid' and a=='accepted' for r,a in res)
def sections(b):
    h=struct.unpack_from('<16I',b,0); n=[(3*h[2]+1)//2,(h[9]+1)//2,(3*h[4]+1)//2,(h[8]+7)//8,(h[5]+1)//2,(h[6]+1)//2,h[7],(h[12]+1)//2]
    o=[('header',0,8)]; p=8
    for x,nm in zip(n,['names','types','variables','strings','steps','references','hints','prefetch']): o.append((nm,p,p+x)); p+=x
    return o
def damage(b,r):
    """one change of a 32-bit word, or of one bit or byte, in a section chosen first"""
    s=[x for x in sections(b) if x[2]>x[1] and x[0]!='prefetch']; w=[1,2,2,2,1,8,3,3]; nm,lo,hi=r.choices(s,[dict(zip(['header','names','types','variables','strings','steps','references','hints'],w))[x[0]] for x in s])[0]
    i=8*lo+4*r.randrange(2*(hi-lo)); v=struct.unpack_from('<I',b,i)[0]; k=r.randrange(8)
    if k==7: n=r.choice([0,0,0,v&31,v&1<<31,1<<31,0xffffffff])
    elif k==0: n=v^(1<<r.randrange(32))
    elif k==1: n=(v+r.choice([-2,-1,1,2]))&0xffffffff
    elif k==2: n=struct.unpack_from('<I',b,8*lo+4*r.randrange(2*(hi-lo)))[0]
    elif k==3: n=(v+32*r.choice([-3,-2,-1,1,2,3]))&0xffffffff
    elif k==4: n=r.randrange(1<<32)
    elif k==5: n=(v&31)|(r.randrange(1<<27)<<5)
    else:
        j=8*lo+4*r.randrange(2*(hi-lo)); n=struct.unpack_from('<I',b,j)[0]; return nm,i,v,n,(j,v)
    return nm,i,v,n,None
def fuzz(f,N,seed,par,tmo,N0=0):
    import mmap; fh=open(f,'rb'); b=mmap.mmap(fh.fileno(),0,prot=mmap.PROT_READ); res=collections.Counter(); why=collections.Counter(); bad=[]
    def one(k):
        r=random.Random(seed*1000003+k); nm,i,v,n,sw=damage(b,r)
        if n==v: return None
        g='%s/%d.ls'%(T,k); env=dict(os.environ,PATCH='%d:%d'%(i,n)+(',%d:%d'%sw if sw else ''))
        c=run([B+'chkp',f],tmo,env); out=(nm,'refused' if c[0]==1 else 'accepted' if c[0]==0 else 'stopped: %s'%c[0]); msg=c[1].strip().splitlines()[-1][:60] if c[0]==1 else ''; note=None
        if c[0]==0:
            x=g+'.50'; e=run([B+'expp',f,x],600,env); val=run([H,'validate',x],600) if e[0]==0 else (None,e[1]); out=(nm,'accepted, export valid' if val[0]==0 else 'ACCEPTED, EXPORT NOT VALID'); note=None if val[0]==0 else (k,'PATCH='+env['PATCH'],e[0],val[0],(val[1] or e[1]).strip()[-200:])
            if os.path.exists(x): os.remove(x)
        return out,msg,note
    with ThreadPoolExecutor(par) as ex:
        for x in ex.map(one,range(N0,N0+N)):
            if x: res[x[0]]+=1; why[x[1]]+=1; x[2] and bad.append(x[2])
    for k,v in sorted(res.items()): print('%6d %-11s %s'%(v,*k))
    print('reasons:',dict(why.most_common(40))); [print('CHECK',T,*x) for x in bad[:20]]; print('accepted without a valid export:',len(bad)); return not bad
DIG='0123456789ABCDEFGHIJKLMNOPQRSTUV'; REL='!@#$%^&*()'
def statement(text):
    """(definitions, type definitions, X terms) with full terms, and the lines they depend on"""
    ids={}; mk=lambda t: ids.setdefault(t,len(ids)); rev=[]; ty=[]; tm=[]; defs={}; tds={}; xs=[]; used=set(); need=[]
    ls=text.decode('latin1').split('\n'); assert ls[0]=='HOLTrace 1'
    def num(l,i):
        if l[i]==' ': return 0,i+1
        j=i
        while j<len(l) and l[j] in DIG: j+=1
        assert j>i; return int(l[i:j],32),j+(j<len(l) and l[j]==' ')
    def ref(l,i,tab):
        if l[i] in REL: k=len(tab)-1-REL.index(l[i]); i+=1
        elif l[i]=='-': k,i=num(l,i+1); k=len(tab)-k
        else: k,i=num(l,i)
        assert 0<=k<len(tab); return tab[k],i
    for no,l in enumerate(ls[1:-1],2):
        c=l[:1]; i=1
        if c=='a': ty.append((mk(('tv',l[1:])),no,()))
        elif c=='b':
            n,i=num(l,1); a=[]
            for _ in range(n): x,i=ref(l,i,ty); a.append(x)
            ty.append((mk(('ty',l[i:],*[x[0] for x in a])),no,a))
        elif c in 'cd' and c: t,i=ref(l,1,ty); tm.append((mk((c,l[i:],t[0])),no,(t,)))
        elif c in 'ef' and c: t,i=ref(l,1,ty); a,i=ref(l,i,tm); b,i=ref(l,i,tm); assert i==len(l); tm.append((mk((c,a[0],b[0])),no,(a,b)))
        elif c=='C': t,i=ref(l,1,tm); assert l[i:] not in defs; defs[l[i:]]=t[0]; need.append((t[0],no,(t,)))
        elif c=='A': t,i=ref(l,1,ty); p,i=ref(l,i,tm); q=l[i:].split(']'); tds[q[1]]=(t[0],p[0],q[2],q[3]); need.append((0,no,(t,p)))
        elif c=='X': t,i=ref(l,1,tm); assert i==len(l); xs.append(t[0]); need.append((0,no,(t,)))
    while need:
        x=need.pop()
        if x[1] not in used: used.add(x[1]); need+=x[2]
    return ids,(defs,tds,xs),used
def expand(st):                                          # the same numbers for the same terms in two files
    ids,(defs,tds,xs),_=st; inv=list(ids); h=[]; import hashlib
    for t in inv: h.append(hashlib.sha256(repr(tuple(('#',h[x]) if isinstance(x,int) else x for x in t)).encode()).hexdigest())
    return {k:h[v] for k,v in defs.items()},{k:(h[a],h[b],c,d) for k,(a,b,c,d) in tds.items()},[h[x] for x in xs]   # the last X is the goal, the others are axioms
def goals(gf,f,N,seed=1,par=16):
    G=open(gf,'rb').read(); st=statement(G); want=expand(st); L=G.split(b'\n'); use=sorted(st[2]); res=collections.Counter(); bad=[]
    print('%d lines, the statement depends on %d'%(len(L)-1,len(use)))
    def one(k):
        r=random.Random(seed*1000003+k); ls=list(L); dep=k%2==0; n=(r.choice(use) if dep else r.randrange(2,len(ls)))-1; l=bytearray(ls[n]); kind=r.choice(['char','char','digit','drop','swap','twice'])
        if kind in('char','digit'):
            cs=[i for i,x in enumerate(l) if kind=='char' or chr(x) in DIG]
            if not cs: return None
            i=r.choice(cs); l[i]=ord(r.choice(DIG+REL+('' if kind=='digit' else 'abcdefXCAt/- ]'))); ls[n]=bytes(l)
        elif kind=='drop': del ls[n]
        elif kind=='twice': ls.insert(n,ls[n])
        elif n+1<len(ls)-1: ls[n],ls[n+1]=ls[n+1],ls[n]
        g=b'\n'.join(ls)
        if g==G: return None
        p='%s/g%d'%(T,k); open(p,'wb').write(g); c=run([B+'chk','-g',p,f],600)
        try: new=expand(statement(g)); same=new[:2]==want[:2] and new[2][-1:]==want[2][-1:] and set(new[2])<=set(want[2])
        except (AssertionError,IndexError,ValueError): same=None
        os.remove(p); return ('used line' if dep else 'any line',{True:'same statement',False:'another statement',None:'not readable'}[same],'accepted' if c[0]==0 else 'refused' if c[0]==1 else 'stopped %s'%c[0]),(k,kind,n+1,L[n],ls[n] if n<len(ls) else b'',c[1].strip()[-100:])
    with ThreadPoolExecutor(par) as ex:
        for x in ex.map(one,range(N)):
            if x:
                res[x[0]]+=1
                if x[0][2].startswith('stopped') or (x[0][2]=='accepted' and x[0][1]!='same statement'): bad.append(x)
    for k,v in sorted(res.items()): print('%6d  %-10s %-18s %s'%(v,*k))
    [print('CHECK',*x) for x in bad[:20]]; print('accepted with another statement, or stopped:',len(bad)); return not bad
if __name__=='__main__':
    a=sys.argv; ok=hanno() if a[1]=='hanno' else goals(a[2],a[3],int(a[4]),int(a[5]) if len(a)>5 else 1) if a[1]=='goals' else fuzz(a[2],int(a[3]),int(a[4]) if len(a)>4 else 1,6,60)
    if not os.listdir(T): os.rmdir(T)
    sys.exit(not ok)
