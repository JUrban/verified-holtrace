"""The window over the steps and the prefetch lists: long steps at every place of its border, END before the end, lists
longer than it, truncated files.  Three builds must agree: the normal window (chk), 64 words (chk64), and one that holds
the whole file (chkall); and the verdict must be the expected one.      window.py [quick] [first]     first: stop at the first wrong one"""
import os,sys,struct,subprocess,tempfile,shutil
from concurrent.futures import ThreadPoolExecutor
HERE=os.path.dirname(os.path.abspath(__file__)); BIN=os.environ.get('BIN',HERE+'/build'); sys.path.insert(0,HERE+'/..'); sys.dont_write_bytecode=True
from attack import *
D=tempfile.mkdtemp(prefix='window-'); cnt=[0,0]; Q='quick' in sys.argv
def sections(b):
    h=struct.unpack_from('<16I',b); n=[(3*h[2]+1)>>1,(h[9]+1)>>1,(3*h[4]+1)>>1,(h[8]+7)>>3,(h[5]+1)>>1,(h[6]+1)>>1,h[7],(h[12]+1)>>1]; o=[8]
    for x in n: o.append(o[-1]+x)
    return h,[8*x for x in o]
def prefetch(b,w):                                       # another prefetch section
    h,o=sections(b); b=bytearray(b[:o[7]]); struct.pack_into('<I',b,48,len(w)); return bytes(b)+struct.pack('<%dI'%len(w),*w)+b'\0'*(4*(len(w)&1))
def run(name,want,b,expect=None):
    p='%s/%s'%(D,name.replace(' ','_')); open(p,'wb').write(b); r=[subprocess.run([BIN+'/'+c,p],capture_output=True,text=True) for c in ('chk','chk64','chkall')]; os.remove(p)
    v=[(x.returncode,x.stdout,x.stderr) for x in r]; ok=v[0]==v[1]==v[2] and (v[0][0]==0)==want and v[0][0] in(0,1) and (expect is None or expect in v[0][1]+v[0][2])
    cnt[ok]+=1
    if not ok: print('WRONG',name,'wanted',want,expect,[(x[0],(x[1]+x[2])[:120]) for x in v],flush=True)
    if not ok and 'first' in sys.argv: shutil.rmtree(D,ignore_errors=True); os._exit(1)
pq=[('p',B,0),('q',B,1),('r',B,2),('f',fn(B,B,B),3)]
def steps(pad,f,want,expect,**k):
    """f makes the proof after pad steps of one word"""
    s=Asm(vars=pq,types=[fn(B,B)],**k); s.w=s.w[:0]+[O['RESET']]*pad+s.w; f(s); return s.file()
def comb(n,bad):                                          # one COMB step with n applications
    def f(s):
        fp=s.comb(s.v['f'],s.v['p']); w=[]; x=s.v['q']
        for i in range(n): w+=[fp,x]; x=s.nn(0)
        if bad: w[-2]=s.v['p']
        s.op('COMB',n-1,*w); s.end(s.refl(x))
    return f
def hyps(s,n):                                            # {p=q, q=p, ..} n different equations as hypotheses, by pairing
    t=[]; c=s.const('=',BB); x=s.v['p']; fq=s.comb(s.v['f'],s.v['q']); e=[]
    for i in range(n): y=s.comb(fq,x); k=s.comb(s.comb(c,x),y); e.append((k,x,y)); t.append(s.asm(k)); x=y
    th=list(t)
    while len(th)>1: th=[s.two('TRANS',th[i],th[i+1]) if i+1<len(th) else th[i] for i in range(0,len(th),2)]
    return th[0],t,e                                      # e1..en |- x0 = xn
def many(kind,n,np,bad):
    """a step with n hypotheses and np pairs; every second hypothesis has a premise (itself), the others stay"""
    def f(s):
        L,t,e=hyps(s,n); pr=[s.v['r'],s.v['r']]*np; x0,xn=e[0][1],e[-1][2]; q=[]
        if kind=='LEM':
            q=[0xffffffff if i&1 else t[i] for i in range(n)]
            if bad==1: q[-1]=t[0]
            s.op('LEM',L,np|(2|12)<<16,4,0,*pr,*q)           # mask: the bit of r only
        if kind=='LEMS':
            for i in range(n): q+=[P|e[i][0]] if i&1 else [t[i],e[i][0]]
            if bad==1: q[-1]=P|e[0][0]
            s.op('LEMS',L,np,*pr,*q,x0,xn)
        if kind=='TINST':
            q=[k for k,_,_ in e]
            if bad==1: q[-1]=e[0][0]
            s.op('TINST',L,np,*[s.T[A],s.T[A]]*np,*q,x0,xn)
        r=s.th(0); s.end(r)
        if bad==2: s.w[-1]=O['END']|(r+1)<<5
    return f
def start(f):                                             # first word and length of the longest step
    s=Asm(vars=pq,types=[fn(B,B)]); best=[0,0]; op=s.op
    def o(k,x,*w):
        if len(w)>=best[1]: best[:]=[len(s.w),len(w)]
        op(k,x,*w)
    s.op=o; f(s); return best
jobs=[]; add=lambda *a: jobs.append(a)
# ---- 64 words: every place of the step in the window. 65536 words: the step starts around the border
for nm,f,bads in [('comb%d'%n,lambda b,n=n:comb(n,b),(1,)) for n in (1,20,32,33,200)]+[('%s_%d_%d'%(k,n,np),lambda b,k=k,n=n,np=np:many(k,n,np,b),(1,2)) for k in ('LEM','LEMS','TINST') for n,np in ((2,0),(3,40),(60,1),(64,0),(150,33))]:
    at,ln=start(f(0)); ex=None
    for d in range(0,67,1 if not Q else 7):
        add('%s_pad%d'%(nm,d),True,lambda d=d,f=f:steps(d,f(0),1,0),ex); add('%s_pad%d_bad'%(nm,d),False,lambda d=d,f=f,b=bads[d%len(bads)]:steps(d,f(b),0,0),None)
    for d in list(range(-68,6,1 if not Q else 9))+[-ln-1,-ln,-ln+1,-ln-2]:
        k=65536-at+d
        if k>0: add('%s_far%d'%(nm,d),True,lambda k=k,f=f:steps(k,f(0),1,0),ex); add('%s_far%d_bad'%(nm,d),False,lambda k=k,f=f,b=bads[d%len(bads)]:steps(k,f(b),0,0),None)
# ---- steps longer than the normal window, up to the limits of the format
for d in (0,1,63,64,65):
    add('comb_long_%d'%d,True,lambda d=d:steps(d,comb(150000,0),1,0),None); add('comb_long_%d_bad'%d,False,lambda d=d:steps(d,comb(150000,1),0,0),None)
    for k in ('LEM','LEMS','TINST'):
        add('%s_long_%d'%(k,d),True,lambda d=d,k=k:steps(d,many(k,9000,65535,0),1,0),'9000 hypotheses'); add('%s_long_%d_bad'%(k,d),False,lambda d=d,k=k:steps(d,many(k,9000,65535,1+d%2),0,0),None)
if not Q: add('LEM_65536',True,lambda:steps(3,many('LEM',65536,65535,0),1,0),'65536 hypotheses')
# ---- END, and then more words; a file that stops inside a step
def ending(pad,tail): 
    s=Asm(vars=pq); s.w=[O['RESET']]*pad+s.w; s.end(s.refl(s.v['p'])); s.w+=tail; return s.file()
for base in (0,65536-4):
    for d in range(0,70,1 if not Q else 5):
        add('end_%d'%(base+d),True,lambda k=base+d:ending(k,[]),None)
        for m in (1,2,63,64,65,70000): add('end_%d_then_%d'%(base+d,m),False,lambda k=base+d,m=m:ending(k,[O['RESET']]*m),'rejected')
def cut(k,d,f):                                           # the steps end d words before they should; the words behind look right but are not steps
    b=steps(k,f,1,0); h,o=sections(b); w=h[5]-d; c=bytearray(b[:o[4]+4*w]); c+=b'\0'*(4*(w&1)); struct.pack_into('<I',c,20,w); return bytes(c)+b[o[5]:]
for d in range(1,12):
    for k in (0,7,50,65400): add('cut_%d_%d'%(d,k),False,lambda d=d,k=k:cut(k,d,many('LEM',3,2,0)),'rejected'); add('cut_comb_%d_%d'%(d,k),False,lambda d=d,k=k:cut(k,d,comb(40,0)),'rejected')
# ---- prefetch lists
def pre(w,n=4000):
    s=Asm(vars=pq); s.w=[O['RESET']]*n+s.w; s.end(s.refl(s.v['p'])); return prefetch(s.file(),w)
import random; R=random.Random(1); ls=lambda ns:[x for n in ns for x in [n]+[R.randrange(1<<32) for _ in range(n)]]
for i in range(40 if not Q else 8):
    w=ls([R.choice([0,1,61,62,63,64,65,130,R.randrange(300),R.randrange(70000) if i%4==0 else 5]) for _ in range(R.randrange(1,300))]); add('prefetch%d'%i,True,lambda w=w:pre(w),None)
    u=ls([R.choice([0,5,62,63,64,200]) for _ in range(R.randrange(0,60))]); add('prefetch%d_bad'%i,False,lambda w=u+[R.choice([2,65,70000,2**32-1]),7]:pre(w),'prefetch')
add('prefetch_none',True,lambda:pre([]),None); add('prefetch_long',True,lambda:pre(ls([65535,65536,65537,200000,1])),None)
# ---- the length of the file and header words
g=ending(5,[])
for d in (-8,8,-4,4,1,-1,64): add('size%+d'%d,False,lambda d=d:g[:d] if d<0 else g+b'\0'*d,'rejected')
for i in range(2,13):
    for x in (0xffffffff,0xfffffffe,0x80000000,0x7fffffff,0x55555556,0xaaaaaaab):
        add('header%d_%x'%(i,x),False,lambda i=i,x=x:g[:4*i]+struct.pack('<I',x)+g[4*i+4:],'rejected')
with ThreadPoolExecutor(3) as ex: list(ex.map(lambda j:run(j[0],j[1],j[2](),j[3]),jobs))
print('window: %d right, %d wrong'%(cnt[1],cnt[0])); os.rmdir(D) if not os.listdir(D) else None; sys.exit(cnt[0]>0)
