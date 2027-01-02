"""the file is changed while chk runs: {X, p} |- X = p, LEM keeps p when it is first read and forgets it when read again"""
import os,sys,struct,subprocess,tempfile,time
sys.path.insert(0,os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); from attack import *
CHK=os.path.abspath(os.path.dirname(os.path.abspath(__file__))+'/../../build/flt2s/bin/chk') if len(sys.argv)<3 else os.path.abspath(sys.argv[2]); os.chdir(tempfile.mkdtemp(prefix='race-'))   # race.py [SIZE=28] [CHECKER]
def race(n=28):
    s=Asm(vars=[('p',B,0),('q',B,1),('f',fn(B,B,B),2)]); v=s.v
    def big():
        t=v['q']
        for i in range(n): t=s.comb(s.comb(v['f'],t),t)
        return t
    b1,b2=big(),big(); X=s.eqn(b1,b1,B); a=s.asm(X); b=s.asm(v['p']); L=s.ded(a,b,X,v['p']); r=s.refl(b2)
    s.op('LEM',L,13<<16,r,0xffffffff,r); at=len(s.w)-2; t=s.th(0); s.end(t); return s,at
s,at=race(int(sys.argv[1]) if len(sys.argv)>1 else 28); f=s.file(); open('race.ls','wb').write(f)
h=struct.unpack_from('<16I',f); off=8*(8+((3*h[2]+1)>>1)+((h[9]+1)>>1)+((3*h[4]+1)>>1)+((h[8]+7)>>3))+4*at; assert f[off:off+4]==b'\xff'*4
t=time.time(); r=subprocess.run([CHK,'race.ls'],capture_output=True,text=True); T=time.time()-t; print('left alone (%.1f s): exit'%T,r.returncode,r.stdout.split('\n')[0:2])
p=subprocess.Popen([CHK,'race.ls'],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True); time.sleep(.75*T)
with open('race.ls','r+b') as g: g.seek(off); g.write(b'\0\0\0\0')
o,e=p.communicate(); print('changed at 3/4 of the run: exit',p.returncode,o.split('\n')[0:2],e.strip())
r=subprocess.run([CHK,'race.ls'],capture_output=True,text=True); print('the changed file by itself: exit',r.returncode,r.stderr.strip())
