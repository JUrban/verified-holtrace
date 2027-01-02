"""makes fuzzo.c: ../model/fuzz.c that also writes every accepted step to file descriptor 3, for oracle.py
fuzzo.py OUT.c      then: fuzzo TABLES.ls SEED STEPS 3>&1 1>/dev/null | oracle.py NAME"""
import sys,os
H=os.path.dirname(os.path.abspath(__file__)); s=open(H+'/../model/fuzz.c').read(); em=open(H+'/step.c').read()
def one(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a)); s=s.replace(a,b)
outs=em[em.index('static FILE*O;'):em.index('typedef struct { k32 nc[2]')]; e=em[em.index('static void emit('):]; e=e[:e.index('\nstatic ')]
e=e.replace('emit(k32 tag,snap*s){ k32 op=*s->kp&31; o1(tag); o1(KP-s->kp); fwrite(s->kp,4,KP-s->kp,O);',"emit2(k32*s0,const k32*wp,k32 n){ k32 op=*wp&31; o1('S'); o1(n); fwrite(wp,4,n,O);").replace('s->nc[a]','s0[a]').replace('s->tc[a]','s0[2+a]'); assert 's->' not in e
t=em[em.index('  o1(KNM); for'):]; t=t[:t.index('o1(KM[N_SEL].cty-1);')]+'o1(KM[N_SEL].cty-1);'
one('#include "../kern.h"\n#undef exit\n#undef fprintf\n','#include "kern.h"\n#undef exit\n#undef fprintf\n'+outs+'\n'+e+'\nstatic void tables(void){'+t+'}\n')
one('okc[op]++;','okc[op]++; emit2(sn,w,KP-w);')
one('kload(fd,st.st_size); k32 x=*KP++; kstep(x);','O=fdopen(3,"w"); kload(fd,st.st_size); tables(); k32 sn_[6]={NC[0],NC[1],TC[0],TC[1],HC[0],HC[1]}; const k32*w0=KP; k32 x=*KP++; kstep(x); emit2(sn_,w0,KP-w0);')
one('NC[1]=i1; TC[1]=TB; HC[1]=HB;','NC[1]=i1; TC[1]=TB; HC[1]=HB; o1(81);o1(2);o1(NC[1]);o1(TC[1]);o1(0);o1(0);o1(0);o1(0);o1(0);')
k=s.rindex('for(int i=0;i<20;i++) if(cnt[i]) printf'); s=s[:k]+'o1(0);fflush(O); '+s[k:]; open(sys.argv[1],'w').write(s)
