# Which source lines cause an event?  srcprof.py EVENT PERIOD BINARY(-g) ARGS...
import subprocess,collections,sys,os
ev,per,bin_=sys.argv[1:4]; args=sys.argv[4:]; tmp=os.environ.get('TMPDIR','/tmp')+'/srcprof.%d'%os.getpid()
subprocess.run(['perf','record','-q','-c',per,'-o',tmp,'-e',ev,'taskset','-c','40',bin_]+args,stdout=subprocess.DEVNULL)
m=subprocess.run(['perf','script','-i',tmp,'--show-mmap-events','-F','ip,sym,symoff'],capture_output=True,text=True).stdout.splitlines(); os.remove(tmp)
nm={l.split()[2]:int(l.split()[0],16) for l in subprocess.run(['nm',bin_],capture_output=True,text=True).stdout.splitlines() if len(l.split())==3}
c=collections.Counter()
for l in m:
    f=l.split()
    if len(f)==2 and '+0x' in f[1]:
        s,o=f[1].rsplit('+0x',1)
        if s in nm: c[nm[s]+int(o,16)]+=1
a=list(c); out=subprocess.run(['addr2line','-i','-e',bin_],input='\n'.join(hex(x)+'\n0x0' for x in a),capture_output=True,text=True).stdout.split('??:0')
t=sum(c.values()); d=collections.Counter()
for x,o in zip(a,out): 
    ls=[y.split('/')[-1].split(' ')[0] for y in o.strip().splitlines()]; d[' < '.join(ls[:3])]+=c[x]
for l,n in d.most_common(int(os.environ.get('N','28'))): print('%5.1f%% %s'%(100*n/t,l))
