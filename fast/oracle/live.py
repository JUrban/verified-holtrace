"""the proof file is changed while chk is busy with a slow step: what was read stays, the rest is read as it is then.   live.py [N=25]"""
import os,sys,struct,subprocess,tempfile,time
HERE=os.path.dirname(os.path.abspath(__file__)); BIN=os.environ.get('BIN',HERE+'/build'); sys.path[:0]=[HERE,HERE+'/..']; sys.dont_write_bytecode=True
from attack import *
def sections(b):
    h=struct.unpack_from('<16I',b); n=[(3*h[2]+1)>>1,(h[9]+1)>>1,(3*h[4]+1)>>1,(h[8]+7)>>3,(h[5]+1)>>1,(h[6]+1)>>1,h[7],(h[12]+1)>>1]; o=[8]
    for x in n: o.append(o[-1]+x)
    return h,[8*x for x in o]
def slow(n):
    s=Asm(vars=[('p',B,0),('q',B,1),('f',fn(B,B,B),2)]); v=s.v; k=s.refl(v['p'],1)
    def big():
        t=v['q']
        for i in range(n): t=s.comb(s.comb(v['f'],t),t)
        return t
    a,b=big(),big(); s.two('TRANS',s.refl(a),s.refl(b)); at=len(s.w); s.w+=[O['RESET']]*200000; s.end(k); return s.file(),at
f,at=slow(int(sys.argv[1]) if len(sys.argv)>1 else 25); h,o=sections(f); st=o[4]; end=st+4*h[5]; d=tempfile.mkdtemp(prefix='live-'); p=d+'/x.ls'; bad=0
def go(name,want,change):
    global bad
    open(p,'wb').write(f); c=subprocess.Popen([BIN+'/chk',p],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True); time.sleep(.5*T) if change else 0
    if change: assert c.poll() is None,'too fast'; change()
    a,e=c.communicate(); got=(e or a.split('\n')[1]).strip(); ok=got==want; bad+=not ok; print('ok   ' if ok else 'WRONG',name,c.returncode,got)
def put(off,b):
    def g():
        with open(p,'r+b') as q: q.seek(off); q.write(b)
    return g
T=0; t=time.time(); go('left alone','p = p',None); T=time.time()-t
go('tables and steps that were read: no effect','p = p',lambda:(put(0,b'\0'*64)(),put(64,b'\xff'*(o[3]-64))(),put(st,b'\xff'*(4*at))()))
go('a step that was not read yet, now an unknown kind','rejected: unknown step',put(st+4*(at+150000),b'\xff'*4))
go('END names another theorem','rejected: theorem',put(end-4,struct.pack('<I',O['END']|5<<5)))
go('file cut inside the steps','rejected: reading the file',lambda:os.truncate(p,st+4*(at+150000)))
go('file longer','p = p',lambda:open(p,'ab').write(b'\0'*800) and None)
def other(): open(p+'2','wb').write(b'x'*100); os.rename(p+'2',p)
go('another file under the name','p = p',other)
os.remove(p); os.rmdir(d); sys.exit(bad>0)
