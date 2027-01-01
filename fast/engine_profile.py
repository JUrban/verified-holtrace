"""Attribute samples in the 26,621-byte engine to the component files in build/.
usage: engine_profile.py IPS   (lines: count hexaddress)"""
import sys, glob, os
B="/project/build/"
elf=open(B+"holtrace-statements","rb").read()
import subprocess
sym={l.split()[2]:int(l.split()[0],16) for l in subprocess.check_output(["nm",B+"holtrace-statements"],text=True).splitlines() if len(l.split())==3}
base=sym["ht_class_data_174080"]
sec=[l.split() for l in subprocess.check_output(["readelf","-SW",B+"holtrace-statements"],text=True).replace("[ ","[").splitlines() if ".ht_scale" in l][0]
img=elf[int(sec[4],16)+base-int(sec[3],16):][:26621]
parts=[]
for f in glob.glob(B+"*.bin")+glob.glob(B+"wide28-yhuoy2sd/build/*.bin")+glob.glob(B+"*/build/raw*.bin")+glob.glob(B+"v4/release/build/*.bin"):
    b=open(f,"rb").read()
    if not 24<=len(b)<=3000: continue
    i=img.find(b)
    while i>=0:
        parts.append((len(b),i,os.path.basename(f)[:-4])); i=img.find(b,i+1)
own=[None]*len(img)
for n,i,name in sorted(set(parts),reverse=True):
    for k in range(i,i+n): own[k]=name
rows=[l.split() for l in open(sys.argv[1])]
ips=[(int(c),int(a,16)) for c,a in rows]
page=[a for _,a in ips]
lo=(min(page)>>12<<12)
# load address: the image is contiguous; align low 12 bits with the ELF address
import collections
best=None
for cand in range(-16,2):
    b=(min(page)&~0xfff)+cand*4096+(base&0xfff)
    inside=sum(c for c,a in ips if b<=a<b+26621)
    if best is None or inside>best[0]: best=(inside,b)
b=best[1]; tot=sum(c for c,_ in ips); h=collections.Counter()
for c,a in ips:
    k=a-b
    h[(own[k] or "code %d"%(k//256*256)) if 0<=k<len(own) else "outside"]+=c
for n,c in h.most_common(28): print("%5.1f%% %s"%(100*c/tot,n))
