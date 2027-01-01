/* Writes what the kernel accepted as ordinary HOLTrace 1 inferences, for an
 * independent check.   usage: exp FILE OUT [NAME]
 * A step "use lemma" becomes INST, a DEDUCT and an EQ_MP for each discharged
 * hypothesis, and an EQ_MP. The values of the variables are those the kernel
 * found. Conclusions may differ from the kernel's in bound names. */
#include "kern.h"
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
static const k8*F; static k64 SZ; static const char*NAME="EXPORTED"; static FILE*O;
static k32*TN,*YN,*HN,*MARKV,MST; static k32 NT,NY,NH;            /* numbers in the text, + 1 */
static void num(k32 n,int last){ char b[16]; int i=0; do b[i++]="0123456789ABCDEFGHIJKLMNOPQRSTUV"[n&31]; while(n>>=5); while(i) putc(b[--i],O); if(!last) putc(' ',O); }
static void nam(k32 n){ fwrite(KM[n].p,1,KM[n].len,O); }
static k32 ty(k32 t){ if(YN[t]) return YN[t]-1; ktype*y=KY+t; k32 n=y->n&~PERS_; if(y->op&1){ putc('a',O); nam(y->op>>1); putc('\n',O); } else { k32 a[n+1]; for(k32 i=0;i<n;i++) a[i]=ty(n<=2?(i?y->a1:y->a0):KARG[y->a0+i]); putc('b',O); num(n,0); for(k32 i=0;i<n;i++) num(a[i],0); nam(y->op>>1); putc('\n',O); } YN[t]=++NY; return NY-1; }
static k32 line(char c,k32 t,k32 a,k32 b){ putc(c,O); num(t,0); num(a,0); num(b,1); putc('\n',O); return NT++; }
static k32 leaf(char c,k32 t,k32 n){ putc(c,O); num(t,0); nam(n); putc('\n',O); return NT++; }
static k32 tm(k32 t){ if(TN[t]) return TN[t]-1; knode*n=KN+t; k32 r,k=PK(n); if(k==KCOMB||k==KABS){ k32 a=tm(PA(n)),b=tm(n->b),y=ty(KNT[t]); r=line(k==KCOMB?'e':'f',y,a,b); } else { k32 y=ty(KNT[t]); r=leaf(k==KVAR?'d':'c',y,PA(n)); } TN[t]=r+1; return r; }
static k32 inf(char c){ putc(c,O); return NH++; }
static void end(void){ putc('\n',O); }
static k32 two(char c,k32 a,k32 b){ k32 r=inf(c); num(a,0); num(b,1); end(); return r; }
static k32 one(char c,k32 t){ k32 r=inf(c); num(t,1); end(); return r; }
/* the same theorem with exactly this conclusion */
static k32 exact(k32 h,k32 t){ return two('P',one('R',t),h); }
static k32 VL[1<<16],NVL;
static void vars(k32 t){ for(;;){ knode*n=KN+t; if(!n->bl) return; k32 k=PK(n); if(k==KVAR){ if(MARKV[n->b]!=MST){ MARKV[n->b]=MST; NEED(NVL<1<<16,"variables"); VL[NVL++]=t; } return; } vars(PA(n)); t=n->b; } }
static k32 fn(k32 a,k32 b){ fputs("b2 ",O); num(a,0); num(b,0); fputs("fun\n",O); return NY++; }
static k32 eqcomb(k32 t,k32 l,k32 r){ k32 b=ty(N_BOOL),a=ty(t),i=fn(a,b),j=fn(a,i),c=leaf('c',j,N_EQ); return line('e',b,line('e',i,c,l),r); }
static k32 eqterm(k32 l,k32 r){ k32 x=tm(l),y=tm(r); return eqcomb(KNT[l],x,y); }
static k32 thterm(kthm*t){ return t->r?eqterm(t->l,t->r):tm(t->l); }
static k32 TDA[1<<12],TDD[1<<12];
static void step(void){ const k32*q=KP; k32 w=*KP++,op=w&31,x=w>>5; k32 t0=TC[0],t1=TC[1]; kthm L={0}; k32 prem[1<<12],np=0,mp=~0u,nh,oneb; const k32*e=0;
  if(op==O_LEM||op==O_LEMS){ L=*rt(x); MST++; NVL=0; e=elems(L.h,&nh,&oneb); vars(L.l); if(L.r) vars(L.r); for(k32 i=0;i<nh;i++) vars(e[i]); const k32*p=q+1; k32 f=*p++,sh=f>>16&31; if(op==O_LEM&&sh&2) p+=2; if(op!=O_LEM||sh&2) p+=2*(f&0xffff); for(k32 i=0;i<nh&&!(op==O_LEM&&sh>>2==1);i++){ k32 y=*p++; NEED(np<1<<12,"premises"); if(op==O_LEM?y!=~0u:!(y&PERS_)){ prem[np++]=y; if(op==O_LEMS&&rt(y)->r) p++; } } if(op==O_LEM?sh&1:f>>29&1) mp=*p; }
  k32 name=x,rty=0; if(op==O_TDEF) rty=KNT[KN[KT[x].l].b];
  kstep(w); k32 r;
  switch(op){
  case O_COMB: case O_ABS: case O_CONST: case O_VARS: return;
  case O_RESET: memset(TN,0,4*(k64)NB); return;
  case O_LEM: case O_LEMS: { r=HN[x]-1; int any=0; for(k32 i=0;i<NVL;i++){ knode*v=KN+VL[i]; if((v->bl&BV)&&VM[v->b].st==KST&&VM[v->b].m!=VL[i]){ tm(VL[i]); tm(VM[v->b].m); any=1; } }
      if(any){ k32 s=inf('S'); num(r,0); for(k32 i=0;i<NVL;i++){ knode*v=KN+VL[i]; if((v->bl&BV)&&VM[v->b].st==KST&&VM[v->b].m!=VL[i]){ num(tm(VL[i]),0); num(tm(VM[v->b].m),0); } } end(); r=s; }
      for(k32 i=0;i<np;i++){ k32 y=HN[prem[i]]-1; r=two('P',two('Z',y,r),y); } if(mp!=~0u) r=two('P',r,HN[mp]-1); break; }
  case O_EQ: case O_TRANS: case O_DED: r=two(op==O_EQ?'E':op==O_TRANS?'V':'Z',HN[x]-1,HN[q[1]&~PERS_]-1); break;
  case O_FUN: { k32 v=tm(q[1]&~PERS_); r=inf('F'); num(v,0); num(HN[x]-1,1); end(); break; }
  case O_REFL: case O_ASM: case O_BETA: case O_AX: r=one(op==O_REFL?'R':op==O_ASM?'U':op==O_BETA?'B':'X',tm(x)); break;
  case O_TINST: { k32 n=q[1]&0xffff; if(!n){ r=HN[x]-1; break; } for(k32 i=0;i<2*n;i++) ty(q[2+i]); r=inf('T'); num(HN[x]-1,0); for(k32 i=0;i<2*n;i++) num(ty(q[2+i]),0); end(); break; }
  case O_DEF: { kdef*D=KDF+KNDEF-1; k32 y=tm(D->rhs),v=leaf('d',ty(KNT[D->rhs]),name),t=eqcomb(KNT[D->rhs],v,y); r=inf('C'); num(t,0); nam(name); end(); break; }
  case O_TDEF: { ktdef*D=KTDF+KTD-1; kthm*w0=KT+x; k32 h=exact(HN[x]-1,thterm(w0)),P=tm(D->P),t=ty(rty); k32 a=inf('A'); num(t,0); num(P,0); num(h,1); putc(']',O); nam(D->op); putc(']',O); nam(D->abs); putc(']',O); nam(D->rep); putc(']',O); ktype*y=KY+D->nty; k32 n=y->n&~PERS_; for(k32 i=0;i<n;i++){ nam(KY[n<=2?(i?y->a1:y->a0):KARG[y->a0+i]].op>>1); putc(']',O); } end(); TDA[KTD-1]=a; TDD[KTD-1]=one('D',KTD-1); return; }
  case O_TDEF2: { int d=q[1]&1; r=d?TDD[x]:TDA[x]; k32 v=d?(KN+q[2])->b:q[3]; kname*m=KM+NA(v); char c=d?'r':'a'; if(m->len!=1||*m->p!=c){ /* the text format fixes the name of the variable */ k32 t=ty(KNT[v]),b=tm(v); putc('d',O); num(t,0); putc(c,O); putc('\n',O); k32 a=NT++; k32 i=inf('S'); num(r,0); num(a,0); num(b,1); end(); r=i; } break; }
  case O_END: { kthm*t=KT+KFINAL; r=exact(HN[x]-1,thterm(t)); putc('/',O); num(r,0); fputs(NAME,O); end(); return; }
  default: kfail("export"); }
  if(TC[0]!=t0) HN[t0]=r+1; else if(TC[1]!=t1) HN[t1]=r+1; else kfail("export: no theorem"); }
static void go(void){ kload(F,SZ); TN=karea(4ull*MAXI,0); HN=karea(4ull*MAXI,0); YN=karea(4ull*KNTY+64,0); MARKV=karea(4ull<<27,0); fputs("HOLTrace 1 noclaims\n",O); while(KP<KPEND){ step(); NEED(KP<=KPEND&&KR<=KREND&&KB<=KBEND,"end of a section"); } NEED(KFINAL!=~0u,"no theorem"); if(fclose(O)){ perror("write"); exit(2); } printf("%u inferences, %u terms, %u types\n",NH,NT,NY); fflush(stdout); _exit(0); }
#ifdef PATCH
/* for the tests: PATCH=index:word,... changes words of the file in memory */
static void patch(k8*f){ const char*s=getenv("PATCH"); while(s&&*s){ char*e; k64 i=strtoull(s,&e,0); k32 v=strtoul(e+1,&e,0); memcpy(f+i,&v,4); s=*e?e+1:e; } }
#define PROT_FILE PROT_READ|PROT_WRITE
#else
#define PROT_FILE PROT_READ
#define patch(f)
#endif
static void onstack(void(*f)(void)){ k8*s=mmap(0,1ull<<32,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE|MAP_STACK,-1,0); NEED(s!=MAP_FAILED,"stack"); k8*top=s+(1ull<<32)-64;
  __asm__ volatile("movq %%rsp,%%rbx; movq %0,%%rsp; call *%1; movq %%rbx,%%rsp"::"r"(top),"r"(f):"rbx","rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11","memory","cc"); }
int main(int argc,char**argv){ if(argc<3) return 2; int fd=open(argv[1],O_RDONLY); struct stat st; if(fd<0||fstat(fd,&st)||st.st_size<64) return 2; SZ=st.st_size; F=mmap(0,SZ,PROT_FILE,MAP_PRIVATE,fd,0); if(F==MAP_FAILED||!(O=fopen(argv[2],"wb"))) return 2; patch((k8*)F); if(argc>3) NAME=argv[3]; onstack(go); return 1; }
