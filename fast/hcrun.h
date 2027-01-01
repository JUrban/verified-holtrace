/* Lines and rules of HOLTrace 1 files without claims, on top of hc.h.
 * ON_INF(tag,p,q,n,l,r,h) is called after each inference. */
#ifndef HCRUN_H
#define HCRUN_H
#include "hc.h"
static u32 *TM,*TR; static u32 NTM=0,NTR=0; static thm *TH; static u32 NTH=0;
typedef struct { u32 l1,r1,l2,r2; u32 tyop,abs,rep; } tdef; static tdef *TD; static u32 NTD=0;
typedef struct { u32 name,cty,rhs; } cdef; static cdef *CD; static u32 NCD=0;
static u32 *AX; static u32 NAX=0;
typedef struct { u32 th,name; } label; static label *LB; static u32 NLB=0;
static const u8 *filebase,*P; static u64 filesize;
static u64 lineno_of(const char*q){ u64 n=1; for(const u8*p=filebase;p<(const u8*)q;p++) n+=*p=='\n'; return n; }
static u8 DIG[256];
static u32 TPA[1<<12],TPB[1<<12],NTP;
#ifndef ON_INF
#define ON_INF(tag,p,q)   /* may also look at the local variable a and at VAL, VARS, NP, TPA, TPB, NTP */
#endif
static inline u64 num(void){ u64 v=0; u32 d=DIG[*P]; if(d<32){ do{ v=v<<5|d; if(v>>32) fail("number too large"); d=DIG[*++P]; }while(d<32); if(*P==' ') P++; return v; } if(*P==' '){ P++; return 0; } fail("number expected"); }
static inline u32 ref(u32 n){ u32 d=DIG[*P]; u64 v; if(d>32&&d<43){ P++; v=d-32; } else if(*P=='-'){ P++; v=num(); if(!v) fail("reference"); } else { v=num(); if(v>=n) fail("reference"); return v; } if(v>n) fail("reference"); return n-v; }
static inline u32 rtm(void){ return TM[ref(NTM)]; }
static inline u32 rty(void){ return TR[ref(NTR)]; }
static inline u32 rth(void){ return ref(NTH); }
static inline void eol(void){ if(*P++!='\n') fail("end of line expected"); }
static u32 rname(void){ const u8*q=P; while(*P>=32&&*P<127) P++; if(*P!='\n'||P==q) fail("name"); u32 r=intern(q,P-q); P++; return r; }
static u32 rsub(void){ const u8*q=P; while(*P>=32&&*P<127&&*P!=']') P++; if(*P!=']') fail("name"); u32 r=intern(q,P-q); P++; return r; }
static void tymatch(u32 g,u32 t,u32 s){ type*y=TY+g,*z=TY+t; if(y->name&1){ if(y->st==s){ if(y->m!=t) fail("constant type"); } else { y->st=s; y->m=t; } return; }
  if(y->name!=z->name||(y->meta&YNARGS)!=(z->meta&YNARGS)) fail("constant type"); u32 n=y->meta&YNARGS; for(u32 i=0;i<n;i++) tymatch(targs(TY+g)[i],targs(TY+t)[i],s); }
static u32 tvl[1<<16],ntvl;
static void tyvars(u32 t,u32 s){ type*y=TY+t; if(!(y->meta&YF_TV)||y->st==s) return; y->st=s; if(y->name&1){ tvl[ntvl++]=t; return; } for(u32 i=0,n=y->meta&YNARGS;i<n;i++) tyvars(targs(TY+t)[i],s); }
static void tmtyvars(u32 t,u32 s,u32 s2){ node*n=ND+t; if(!(n->t&F_TV<<KSH)||n->st==s2) return; n->st=s2; u32 k=(n->t>>KSH)&7; if(k<=ABS){ tmtyvars(n->a,s,s2); tmtyvars(n->b,s,s2); } else tyvars(n->b,s); }
static int cname(u32 a,u32 b){ name*x=NM+a,*y=NM+b; u32 n=x->len<y->len?x->len:y->len; int c=memcmp(x->p,y->p,n); return c?c:(x->len>y->len)-(x->len<y->len); }
static inline void setth(u32 l,u32 r,u32 h){ TH[NTH]=(thm){l,r,h}; NTH++; }

static void hc_run(const u8*file,u64 size){
  filebase=file; filesize=size; P=file; curline=(const char*)P;
  memset(DIG,255,256); for(int i=0;i<10;i++) DIG['0'+i]=i; for(int i=0;i<22;i++) DIG['A'+i]=10+i; const char*sh="!@#$%^&*()"; for(int i=0;i<10;i++) DIG[(u8)sh[i]]=33+i;
  TM=area(1ull<<34,1); TR=area(1ull<<30,0); TH=area(1ull<<34,1); TD=area(1ull<<24,0); CD=area(1ull<<26,0); AX=area(1ull<<26,0); LB=area(1ull<<26,0);
  const char*hd="HOLTrace 1 noclaims\n"; if(size<20||memcmp(file,hd,20)||file[size-1]!='\n') fail("header"); P+=20; const u8*end=file+size;
  while(P<end){ curline=(const char*)P; u8 c=*P++; u32 a,b,x,y,t; 
    switch(c){
    case 'e': t=rty(); a=rtm(); b=rtm(); eol(); { type*f=TY+typ(a); if(!(f->meta&YF_FUN)||f->a0!=typ(b)||f->a1!=t) fail("application"); } TM[NTM++]=mkcomb(a,b); break;
    case 'f': t=rty(); a=rtm(); b=rtm(); eol(); if(kind(a)!=VAR) fail("abstraction"); { type*f=TY+t; if(!(f->meta&YF_FUN)||f->a0!=typ(a)||f->a1!=typ(b)) fail("abstraction type"); } TM[NTM++]=mkabs(a,b,t); break;
    case 'd': t=rty(); a=rname(); TM[NTM++]=mkvar(a,t); break;
    case 'c': t=rty(); a=rname(); if(!NM[a].cty) fail("unknown constant"); tymatch(NM[a].cty,t,++STAMP); TM[NTM++]=mkleaf(a,t,CONST,0); break;
    case 'a': a=rname(); TR[NTR++]=mktype(2*a+1,0,0); break;
    case 'b': { u64 n=num(); if(n>1000) fail("arity"); u32 v[n+1]; for(u32 i=0;i<n;i++) v[i]=rty(); a=rname(); if(NM[a].arity!=n+1) fail("type operator"); TR[NTR++]=mktype(2*a,n,v); break; }
    case 'R': a=rtm(); eol(); setth(a,a,0); ON_INF(c,0,0); break;
    case 'U': a=rtm(); eol(); if(typ(a)!=BOOL) fail("assumption"); { u32 l,r; norm(a,&l,&r); setth(l,r,single(a)); } ON_INF(c,0,0); break;
    case 'B': a=rtm(); eol(); if(kind(a)!=COMB||kind(ND[a].a)!=ABS||ND[ND[a].a].a!=ND[a].b) fail("beta"); setth(a,ND[ND[a].a].b,0); ON_INF(c,0,0); break;
    case 'E': x=rth(); y=rth(); eol(); { thm f=TH[x],g=TH[y]; if(!f.r||!g.r) fail("equation expected"); type*q=TY+typ(f.l); if(!(q->meta&YF_FUN)||q->a0!=typ(g.l)) fail("application"); u32 l=mkcomb(f.l,g.l); u32 r=f.l==f.r&&g.l==g.r?l:mkcomb(f.r,g.r); setth(l,r,uni(f.h,g.h)); } ON_INF(c,x,y); break;
    case 'F': a=rtm(); x=rth(); eol(); { thm f=TH[x]; if(!f.r) fail("equation expected"); if(kind(a)!=VAR) fail("variable expected"); if(HS[f.h].bl&ND[a].bl) for(u32 i=0;i<HS[f.h].len;i++) if(isfree(a,HEL[HS[f.h].off+i])) fail("free in a hypothesis");
        t=mkfun(typ(a),typ(f.l)); u32 l=mkabs(a,f.l,t); u32 r=f.l==f.r?l:mkabs(a,f.r,t); setth(l,r,f.h); } ON_INF(c,x,0); break;
    case 'V': x=rth(); y=rth(); eol(); { thm f=TH[x],g=TH[y]; if(!f.r||!g.r) fail("equation expected"); if(f.r!=g.l&&!aeq(f.r,g.l)) fail("middle terms differ"); setth(f.l,g.r,uni(f.h,g.h)); } ON_INF(c,x,y); break;
    case 'P': x=rth(); y=rth(); eol(); { thm f=TH[x],g=TH[y]; if(!f.r) fail("equation expected"); u32 l,r; norm(f.l,&l,&r); if(!((l==g.l&&r==g.r)||(!!r==!!g.r&&aeq(l,g.l)&&(!r||aeq(r,g.r))))) fail("premises differ"); norm(f.r,&l,&r); setth(l,r,uni(f.h,g.h)); } ON_INF(c,x,y); break;
    case 'Z': x=rth(); y=rth(); eol(); { thm f=TH[x],g=TH[y]; u32 p=termof(f.l,f.r),q=termof(g.l,g.r); u32 h=removeh(f.h,q); h=uni(h,removeh(g.h,p)); setth(p,q,h); } ON_INF(c,x,y); break;
    case 'S': x=rth(); { static u32 V[1<<16],W[1<<16]; u32 n=0; while(*P!='\n'){ if(n>=1<<16) fail("pairs"); W[n]=rtm(); V[n]=rtm(); if(kind(W[n])!=VAR||typ(W[n])!=typ(V[n])) fail("instance"); n++; } P++; VAL=V; VARS=W; NP=n; setpairs(); thm f=TH[x]; u32 l=vs(f.l),r=f.r?vs(f.r):0; if(!r) norm(l,&l,&r); u32 h=f.h; if(HS[h].bl&BV) h=hmap(h,vs); setth(l,r,h); } ON_INF(c,x,0); break;
    case 'T': x=rth(); { SY=++STAMP; NTP=0; while(*P!='\n'){ a=rty(); b=rty(); if(!(TY[a].name&1)) fail("type variable expected"); if(NTP>=1<<12) fail("pairs"); TPA[NTP]=a; TPB[NTP++]=b; if(TY[a].st!=SY){ TY[a].st=SY; TY[a].m=b; } } P++; SI=++STAMP; thm f=TH[x]; u32 l=inst(f.l),r=f.r?inst(f.r):0; if(!r) norm(l,&l,&r); setth(l,r,hmap(f.h,inst)); } ON_INF(c,x,0); break;
    case 'X': a=rtm(); eol(); if(typ(a)!=BOOL) fail("axiom"); { int old=0; for(u32 i=0;i<NAX;i++) old|=AX[i]==a; if(!old) AX[NAX++]=a; u32 l,r; norm(a,&l,&r); setth(l,r,0); } ON_INF(c,0,0); break;
    case 'C': a=rtm(); { u32 l,r; norm(a,&l,&r); if(!r) fail("definition"); u32 nm=rname(); if(kind(l)!=VAR||ND[l].a!=nm||NM[nm].cty||ND[r].bl) fail("definition"); u32 s=++STAMP; ntvl=0; tyvars(ND[l].b,s); u32 k=ntvl; tmtyvars(r,s,++STAMP); if(ntvl!=k) fail("type variables of a definition"); NM[nm].cty=ND[l].b; u32 cc=mkleaf(nm,ND[l].b,CONST,0); CD[NCD++]=(cdef){nm,ND[l].b,r}; setth(cc,r,0); } ON_INF(c,0,0); break;
    case 'D': { u32 k=ref(NTD); eol(); setth(TD[k].l2,TD[k].r2,0); } ON_INF(c,0,0); break;
    case 'A': { t=rty(); a=rtm(); x=rth(); thm f=TH[x]; if(f.h) fail("type definition"); u32 w=termof(f.l,f.r); if(kind(w)!=COMB||ND[w].a!=a||typ(ND[w].b)!=t||ND[a].bl) fail("type definition"); if(*P++!=']') fail("type definition"); u32 n0=rsub(),n1=rsub(),n2=rsub();
        ntvl=0; u32 s=++STAMP; tmtyvars(a,s,++STAMP); for(u32 i=0;i<ntvl;i++) for(u32 j=i+1;j<ntvl;j++) if(cname(TY[tvl[j]].name>>1,TY[tvl[i]].name>>1)<0){ u32 z=tvl[i]; tvl[i]=tvl[j]; tvl[j]=z; }
        for(u32 i=0;i<ntvl;i++) if(rsub()!=TY[tvl[i]].name>>1) fail("type variables"); eol(); if(NM[n0].arity||NM[n1].cty||NM[n2].cty||n1==n2) fail("names of a type definition"); NM[n0].arity=ntvl+1; u32 T=mktype(2*n0,ntvl,tvl);
        NM[n1].cty=mkfun(t,T); NM[n2].cty=mkfun(T,t); u32 A=mkleaf(n1,NM[n1].cty,CONST,0),R=mkleaf(n2,NM[n2].cty,CONST,0); u32 va=mkvar(intern((u8*)"a",1),T),vr=mkvar(intern((u8*)"r",1),t);
        u32 l1=mkcomb(A,mkcomb(R,va)); u32 r2=mkeq(mkcomb(R,mkcomb(A,vr)),vr); u32 l2=mkcomb(a,vr); TD[NTD++]=(tdef){l1,va,l2,r2,n0,n1,n2}; setth(l1,va,0); } ON_INF(c,x,0); break;
    case '/': x=rth(); a=rname(); if(NM[a].thm) fail("name used twice"); NM[a].thm=x+1; LB[NLB++]=(label){x,a}; break;
    case ';': case ',': while(*P>=32&&*P<127) P++; eol(); break;       /* comments */
    default: fail("unknown line"); } }
  if(!NLB) { curline=(const char*)P; fail("no named theorem"); } }
static const u8*readfile(const char*fn,u64*size){ int fd=open(fn,O_RDONLY); struct stat st; if(fd<0||fstat(fd,&st)){ perror(fn); exit(2); } *size=st.st_size; u8*p=mmap(0,st.st_size+1,PROT_READ,MAP_PRIVATE|MAP_POPULATE,fd,0); if(p==MAP_FAILED){ perror(fn); exit(2); } return p; }
/* run f on a stack of 16 GB */
static void onstack(void(*f)(void)){ u8*s=mmap(0,1ull<<34,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE|MAP_STACK,-1,0); if(s==MAP_FAILED){ perror("stack"); exit(2); } u8*top=s+(1ull<<34)-64;
  __asm__ volatile("movq %%rsp,%%rbx; movq %0,%%rsp; call *%1; movq %%rbx,%%rsp"::"r"(top),"r"(f):"rbx","rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11","memory","cc"); }
#endif
