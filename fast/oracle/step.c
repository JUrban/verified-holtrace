/* Runs a proof file step by step in the real kernel (../kern.h, ../kdefs.h) and writes every accepted step for oracle.py.
 *   step FILE SEED K       before each step K damaged variants of it are tried from a snapshot
 *   step - SEED K < batch  many files (each: 32-bit length, bytes), each in a child process; each output framed by its length
 * The file is served by vread() in place of pread(): with short counts, and it reports a byte that is read twice.
 * Output: tables, then records 'S' (step of the file) and 'M' (damaged step) with words, new nodes and theorems and the substitution. */
#include <stdio.h>
#include <stdlib.h>
#include <setjmp.h>
#include <stdint.h>
#include <string.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <sys/wait.h>
static jmp_buf JB; static const char *MSG="";
#define exit(c) longjmp(JB,1)
#define fprintf(f,fmt,s) (MSG=(s))
static uint8_t*VF,*VS; static uint64_t VN; static int TWICE; static uint32_t rnd(uint32_t);
static long vread(int fd,void*p,uint64_t n,uint64_t off){ if(off>=VN) return 0; if(n>VN-off) n=VN-off; if(!rnd(3)) n=1+rnd(n<1000?n:1000); for(uint64_t i=off;i<off+n;i++) if(VS[i]++) TWICE=1; memcpy(p,VF+off,n); return n; }
#define pread vread
#include "kern.h"
#undef pread
#undef exit
#undef fprintf
static uint64_t rs; static uint32_t rnd(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return n?(rs>>11)%n:0;}
static FILE*O; static void o1(k32 x){fwrite(&x,4,1,O);} static void o8(k64 x){o1(x);o1(x>>32);}
typedef struct { k32 nc[2],tc[2],hc[2],knv,ktd,kndef,knax,kfin,kvlv,bn; k64 kvkey,bb; const k32*kp,*kr,*kvars; const k64*kb; } snap;
static kname*KM2;
static void save(snap*s){ memcpy(s->nc,NC,8);memcpy(s->tc,TC,8);memcpy(s->hc,HC,8);s->knv=KNV;s->ktd=KTD;s->kndef=KNDEF;s->knax=KNAX;s->kfin=KFINAL;s->kvlv=KVLV;s->kvkey=KVKEY;s->bn=BN;s->bb=BB;s->kp=KP;s->kr=KR;s->kvars=KVARS;s->kb=KB; memcpy(KM2,KM,sizeof(kname)*KNM); }
static void rest(snap*s){ memcpy(NC,s->nc,8);memcpy(TC,s->tc,8);memcpy(HC,s->hc,8);KNV=s->knv;KTD=s->ktd;KNDEF=s->kndef;KNAX=s->knax;KFINAL=s->kfin;KVLV=s->kvlv;KVKEY=s->kvkey;BN=s->bn;BB=s->bb;KP=s->kp;KR=s->kr;KVARS=s->kvars;KB=s->kb; memcpy(KM,KM2,sizeof(kname)*KNM); TI=0; }
static int go1(void){ if(setjmp(JB)) return 0; k32 w=*KP++; kstep(w); NEED(KP<=KPEND&&KR<=KREND&&KB<=KBEND,"end of a section"); return 1; }
static k32 pers0; 
static void emit(k32 tag,snap*s){ k32 op=*s->kp&31; o1(tag); o1(KP-s->kp); fwrite(s->kp,4,KP-s->kp,O);
  k32 reset=op==O_RESET; for(int a=0;a<2;a++){ k32 f=reset&&!a?NC[a]:s->nc[a]; o1(NC[a]-f); for(k32 i=f;i<NC[a];i++){ o1(i);o1(KN[i].a);o1(KN[i].b);o1(KNT[i]);o8(KN[i].bl);} }
  for(int a=0;a<2;a++){ k32 f=reset&&!a?TC[a]:s->tc[a]; o1(TC[a]-f); for(k32 i=f;i<TC[a];i++){ k32 n,one; const k32*e=elems(KT[i].h,&n,&one); o1(i);o1(KT[i].l);o1(KT[i].r);o1(KT[i].h);o8(setbl(KT[i].h));o1(n);fwrite(e,4,n,O);} }
  if(op==O_LEM||op==O_LEMS){ o1(NBD); for(k32 j=0;j<NBD;j++){o1(BD[j]);o1(VM[KN[BD[j]].b].m);} } else o1(0); }
static k32 rnode(void){ switch(rnd(5)){ case 0: return rnd(NC[0]); case 1: case 2: {k32 k=NC[0]<20?NC[0]:20; return NC[0]-1-rnd(k);} case 3: {k32 n=NC[1]-NB;k32 k=n<30?n:30; return NC[1]-1-rnd(k);} default: return NB+rnd(NC[1]-NB);} }
static k32 rth(void){ k32 n=TC[0],m=TC[1]-TB; if(n&&(!m||rnd(2))) return rnd(2)?rnd(n):n-1-rnd(n<10?n:10); return TB+rnd(m); }
static k32 same(k32 v){ /* another node of the same type, or a variable */ k32 p=v&~ONE; if(!okn(p)) return v; for(int k=0;k<60;k++){ k32 x=rnode(); if(okn(x)&&KNT[x]==KNT[p]&&x!=p) return x|(v&ONE);} return v; }
static k32 val(k32 v){ switch(rnd(13)){ case 0: return rnode(); case 1: return rth(); case 2: return rnd(KNTY); case 3: return v^ONE; case 4: return v^(1u<<rnd(32)); case 5: return ~0u; case 6: return rnd(8); case 7: return rnode()|ONE; case 8: return v+1; case 9: return v-1; default: return same(v);} }
static int QUIET; static int one(k8*f,k64 size,k32 K){ VF=f; VN=size; VS=calloc(size+1,1);
  if(setjmp(JB)){ if(!QUIET){fputs("load: ",stderr);fputs(MSG,stderr);fputs("\n",stderr);} return 1; }
  kload(0,size); k64 H5=((k32*)f)[5],H12=((k32*)f)[12]; KM2=malloc(sizeof(kname)*KNM);
  o1(KNM); for(k32 i=0;i<KNM;i++){ o1(KM[i].len);o1(KM[i].arity);o1(KM[i].lvl); fwrite(KM[i].p,1,KM[i].len,O); }
  o1(KNTY); for(k32 i=0;i<KNTY;i++){ k32 n=KY[i].n&~ONE; o1(KY[i].op);o1(n); for(k32 j=0;j<n;j++) o1(n<=2?(j?KY[i].a1:KY[i].a0):KARG[KY[i].a0+j]); }
  o1(KM[N_EQ].cty-1);o1(KM[N_SEL].cty-1);
  k64 acc=0,tot=0,ns=0; static k64 A[32],Tt[32]; snap s; 
  k32 pc=0; for(;;){ if(KPEND-KP<KMIN&&WP.left) kslide(&WP,&KP,&KPEND); if(KP==KPEND) break; /* as krun() */
    if(!(pc++%PFN)){ if(setjmp(JB)) break; kprefetch(); }
    if(KPEND-WP.buf>H5||KFEND-WF.buf>H12||TWICE){ fputs(TWICE?"VIOLATION a byte is read twice\n":"VIOLATION window too long\n",stderr); _exit(7); }
    save(&s); k32*w=(k32*)s.kp; k32 op=*w&31; 
    if(!go1()){ if(!QUIET){fputs("original refused: ",stderr);fputs(MSG,stderr);fputs("\n",stderr);} break; }
    k32 nw=KP-s.kp,nr=KR-s.kr; k32 hb=(KB-s.kb)*32-BN+s.bn; /* hints used */ if(!K){ emit('S',&s); ns++; continue; } rest(&s);
    if(op!=O_END&&op!=O_RESET) { k32 kk=op>=O_TINST&&op<=O_TDEF2?K*40:K; for(k32 m=0;m<kk;m++){ k32 sv[6],*pv[6]; int np=0; k64 hs=0,*hp=0,bbs=BB; int k=1+!rnd(3)+!rnd(6);
      for(int j=0;j<k;j++){ k32 r=rnd(20); k32*p; if(r<3&&nr){ p=(k32*)s.kr+rnd(nr); } else if(r<6&&hb&&!hp){ k32 b=rnd(hb); if(b<s.bn){ BB^=(k64)(1+rnd(3))<<(2*b); } else { hp=(k64*)s.kb+((b-s.bn)>>5); if(hp<KBEND){hs=*hp; *hp^=(k64)(1+rnd(3))<<(2*((b-s.bn)&31));} else hp=0; } continue; } else p=w+rnd(nw+(rnd(8)==0));
        if(p>=KPEND&&p<(k32*)KPEND+1) continue; pv[np]=p; sv[np++]=*p;
        if(p==w){ if(rnd(4)) *p=(*p&31)|(rnd(2)?rth():op==O_ABS||op==O_REFL||op==O_ASM||op==O_BETA||op==O_AX?rnode():rnd(KNM))<<5; else if(rnd(3)==0) *p=(*p&~31)|rnd(20); else *p^=32u<<rnd(8); }
        else if(op==O_LEM&&(w[1]>>17&1)&&p<w+4&&p>=w+2&&rnd(5)) { if(rnd(2)) *p=~0u; else *p^=1u<<rnd(32); }
        else if(op==O_LEM&&p==w+1&&rnd(3)) *p^=1u<<(rnd(3)?16+rnd(4):rnd(3)?31:rnd(3));
        else if((op==O_DEF||op==O_TDEF)&&rnd(3)==0) *p=rnd(KNM); else if(op==O_LEM&&rnd(4)==0) *p=rth(); else *p=val(*p); }
      tot++;Tt[*w&31]++; if(go1()){ acc++; A[*w&31]++; emit('M',&s);} rest(&s); BB=bbs; if(hp) *hp=hs; while(np) {np--; *pv[np]=sv[np];} } }
    if(!go1()){ fputs("original refused the second time\n",stderr); return 1; } emit('S',&s); ns++; }
  o1(0); fflush(O); if(QUIET) return 0; char b[200]; sprintf(b,"steps %llu, damaged %llu, accepted %llu:",(unsigned long long)ns,(unsigned long long)tot,(unsigned long long)acc); fputs(b,stderr); for(int i=0;i<20;i++) if(Tt[i]){ sprintf(b," %d:%llu/%llu",i,(unsigned long long)A[i],(unsigned long long)Tt[i]); fputs(b,stderr);} fputs("\n",stderr); return 0; }

int main(int c,char**v){ rs=strtoull(v[2],0,0)*0x9E3779B97F4A7C15ull+1; k32 K=atoi(v[3]);
  if(strcmp(v[1],"-")){ int fd=open(v[1],O_RDONLY); struct stat st; fstat(fd,&st); k8*f=mmap(0,st.st_size,PROT_READ|PROT_WRITE,MAP_PRIVATE,fd,0); O=stdout; static char buf[1<<20]; setvbuf(O,buf,_IOFBF,1<<20); return one(f,st.st_size,K); }
  QUIET=1; k32 n; k64 cnt=0,ld=0,cr=0,fin=0,tw=0; while(fread(&n,4,1,stdin)==1){ k8*f=mmap(0,n+4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); if(fread(f,1,n,stdin)!=n) return 2; cnt++; rs=rs*6364136223846793005ull+1442695040888963407ull; if(!rs) rs=1; fflush(stdout);
    int p=fork(); if(!p){ char*mb; size_t ml; O=open_memstream(&mb,&ml); int r=one(f,n,K); fflush(O); k32 L=r?0:ml; write(1,&L,4); for(k32 i=0;i<L;){ long z=write(1,mb+i,L-i); if(z<=0) _exit(9); i+=z; } _exit(r?1:KFINAL!=~0u&&KP==KPEND&&!WP.left?0:3); }
    int st; waitpid(p,&st,0); int e=WIFEXITED(st)?WEXITSTATUS(st):99; if(e==99||e==7){ k32 z=0; fwrite(&z,4,1,stdout); fflush(stdout); if(e==7) tw++; else cr++; } else if(e==1) ld++; else if(!e) fin++; munmap(f,n+4096); }
  fprintf(stderr,"files %llu: refused when loading %llu, crashed %llu, VIOLATION-of-reading %llu, accepted to the end %llu\n",(unsigned long long)cnt,(unsigned long long)ld,(unsigned long long)cr,(unsigned long long)tw,(unsigned long long)fin); return tw>0; }
