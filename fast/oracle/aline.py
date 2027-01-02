"""the A line of a goals file for a type with 0 to 6 type variables: the right line, and every way to get its end wrong"""
import os,sys,random,struct,subprocess,tempfile
HERE=os.path.dirname(os.path.abspath(__file__)); BIN=os.environ.get('BIN',HERE+'/build'); sys.path[:0]=[HERE,HERE+'/..']; sys.dont_write_bytecode=True
from attack import *
from goaldiff import Proof,export
d=tempfile.mkdtemp(prefix='aline-'); p=d+'/x'; n_=[0,0]
def proof(tv):
    """P = \\p. I = I with I over tv[0] -> .. -> bool, type N of all of them, conclusion mk (dest n) = n"""
    U=fn(*map(V,tv),B); N=('N',*map(V,sorted(tv))); s=Asm(vars=[('p',B,0),('z',U,1),('n',N,2)],types=[fn(B,B),fn(U,U),fn(B,N),fn(N,B),fn(N,N,B),fn(B,B,B),fn(fn(U,U),fn(U,U),B)],names=[('N',len(tv)+1,1),('mk',0,0),('dest',0,0),('zz',0,0)]); v=s.v
    i=s.abs(v['z'],v['z'],fn(U,U),1); e=s.eqn(i,i,fn(U,U),1); P=s.abs(v['p'],e,fn(B,B),1); red=s.comb(P,v['p'],1); c=s.const('=',BB); bt=s.one('BETA',red)
    s.hint(0,0); x=s.two('EQ',s.refl(c),bt); s.n[0]+=2; s.hint(0,0); g=s.two('EQ',x,s.refl(red)); s.n[0]+=2; w=s.lem(s.lem(g,mp=s.refl(red)),mp=s.refl(i))
    s.op('TDEF',w,s.N['N'],s.N['mk'],s.N['dest'],s.T[N],s.T[fn(B,N)],s.T[fn(N,B)]); s.op('VARS',1); n=s.nn(1); l=s.comb(s.const('mk',fn(B,N)),s.comb(s.const('dest',fn(N,B)),n)); s.op('TDEF2',0,0,l,n); return s.end(s.th(0))
def go(want,name,o):
    open(p+'.50','w').write('\n'.join(o)+'\n'); r=subprocess.run([BIN+'/chk','-g',p+'.50',p+'.ls'],capture_output=True,text=True); ok=(r.returncode==0)==want and r.returncode in(0,1); n_[ok]+=1
    if not ok: print('WRONG',name,'exit',r.returncode,r.stderr.strip())
for k,tv in enumerate(([],['A'],['A','C'],['C','A'],['A','B','C'],['B','D','A','C'],['A','AA','B','B1','C'],['A','N','fun','mk','p','zzz'])):
    open(p+'.ls','wb').write(proof(tv).file()); o=export(Proof(p+'.ls'),random.Random(k)); i=next(i for i,l in enumerate(o) if l[0]=='A'); h=o[i].split(']')[:4]; t=sorted(tv)
    f=lambda x: o[:i]+[x]+o[i+1:]; L=lambda z: ']'.join(h+z+['']); assert o[i]==L(t); go(True,'right %s'%t,o)
    bad={L(t[:-1]) for _ in t}|{L(t[1:]) for _ in t}|{L(t+[x]) for x in ('A','C','zz','nowhere','')}|{L([x]+t) for x in ('A','zz','nowhere','')}|{L(t[:j]+[x]+t[j+1:]) for j in range(len(t)) for x in ('zz','nowhere','','bool','Z',t[j]+' ',t[j].lower(),t[j-1]) if x!=t[j]}
    bad|={L(t[:j]+[t[j+1],t[j]]+t[j+2:]) for j in range(len(t)-1)}|{L(t[::-1])}|{L(t)+x for x in (' ','A','x',']')}|{L(t)[:-1],L(t)[:-2],']'.join(h[:3]),']'.join(h[:3])+']'}
    for x in sorted(bad-{L(t)}): go(False,x,f(x))
    q=f(L(t)+'\n'); go(False,'empty line after it',q); go(False,'last line of the file, cut',o[:i]+[L(t)[:-1]])
for x in ('.ls','.50'): os.remove(p+x)
os.rmdir(d); print('A line: %d right, %d wrong'%(n_[1],n_[0])); sys.exit(n_[0]>0)
