/* Kernel with unique (hash-consed) terms for HOLTrace 1 files without claims.
 *
 * The data layout and the algorithms follow crates/fastcheck/aarch64/v1 of
 * holtrace-opt (https://github.com/hol-light-family/holtrace-opt):
 * Copyright (c) the holtrace-opt authors, BSD 2-Clause, see fast/LICENSE-holtrace-opt.
 * This is a separate implementation in C. It is NOT verified.
 *
 * It is used as a checker of its own (hc.c) and as the front half of the
 * converter (conv.c), which is not trusted by the final checker. */
#ifndef HC_H
#define HC_H
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <nmmintrin.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
#define likely(x) __builtin_expect(!!(x),1)
#define unlikely(x) __builtin_expect(!!(x),0)
#define NOINL __attribute__((noinline))

enum { COMB=0, ABS=1, VAR=3, CONST=5 };
#define F_ABS 8u
#define F_TV 16u
#define KSH 24
#define TYMASK 0xffffffu
typedef struct { u32 a,b,t,set; u64 bl; u32 st,m; } node;
typedef struct { u32 name,meta,a0,a1,eq,st,m,h; } type;   /* name = 2*n + is variable */
#define YF_FUN (1u<<30)
#define YF_TV (1u<<31)
#define YNARGS 0xffffffu
typedef struct { const u8*p; u32 len,hash,arity,cty; u32 thm; u16 pad,bit; u32 vars,pad2; } name;
typedef struct { u32 off,len; u64 bl; } hset;             /* sorted by term number */
typedef struct { u32 l,r,h; } thm;

static node *ND; static type *TY; static name *NM; static hset *HS; static u32 *HEL, *ARGS;
static u32 NN=1, NTY=1, NNM=1, NHS=1, NHEL=0, NARGS=0, STAMP=0, NVARS=0;
static u64 *HT; static u64 HTMASK;                        /* slots: term | hash<<32 */
static u32 *TTAB, *NTAB, *FST; static u32 TTMASK, NTMASK;
static u32 BOOL;
#ifdef STATS
static struct { u64 comb,hit,created,visit,walkabs,aeq,aeqvisit,uni,unimerge,rem,gen,other,othervisit,freev,inst; } S;
#define ST(x) x
#else
#define ST(x)
#endif
#ifndef ON_NEW
#define ON_NEW(n)
#endif
#ifndef ON_COMB
#define ON_COMB(n)
#endif

static const char *curline; static u64 lineno_of(const char*);
static NOINL void fail(const char*why){ fprintf(stderr,"refused: line %llu: %s\n",(unsigned long long)lineno_of(curline),why); exit(1); }

static void *area(u64 bytes,int huge){ void*p=mmap(0,bytes+(2<<20),PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
  if(p==MAP_FAILED){perror("mmap");exit(2);} p=(void*)(((u64)p+(2<<20)-1)&~(u64)((2<<20)-1)); if(huge) madvise(p,bytes,MADV_HUGEPAGE); return p; }

/* ---------------------------------------------------------------- names, types */
static u32 intern(const u8*p,u32 len){
  u32 h=0; for(u32 i=0;i<len;i++) h=_mm_crc32_u8(h,p[i]);
  u32 i=h&NTMASK,k; while((k=NTAB[i])){ if(NM[k].hash==h&&NM[k].len==len&&!memcmp(NM[k].p,p,len)) return k; i=(i+1)&NTMASK; }
  if(NNM>NTMASK/2) fail("too many names");
  k=NNM++; NTAB[i]=k; NM[k]=(name){.p=p,.len=len,.hash=h}; return k; }
static u32 NAME_EQ,NAME_AT,NAME_BOOL,NAME_FUN,NAME_IND,NAME_A;
static inline u32*targs(type*y){ return (y->meta&YNARGS)>2?ARGS+y->a0:&y->a0; }
static u32 mktype(u32 nm,u32 n,const u32*a){
  u32 h=_mm_crc32_u32(0,nm); for(u32 i=0;i<n;i++) h=_mm_crc32_u32(h,a[i]);
  u32 i=h&TTMASK,k; while((k=TTAB[i])){ type*y=TY+k; if(y->h==h&&y->name==nm&&(y->meta&YNARGS)==n&&!memcmp(targs(y),a,4*n)) return k; i=(i+1)&TTMASK; }
  if(NTY>=1u<<23) fail("too many types");
  k=NTY++; TTAB[i]=k; type*y=TY+k; memset(y,0,sizeof*y); y->name=nm; y->h=h; u32 tv=nm&1; for(u32 j=0;j<n;j++) tv|=TY[a[j]].meta>>31;
  y->meta=n|(tv?YF_TV:0)|((nm==2*NAME_FUN&&n==2)?YF_FUN:0);
  if(n>2){ y->a0=NARGS; memcpy(ARGS+NARGS,a,4*n); NARGS+=n; } else { if(n) y->a0=a[0]; if(n>1) y->a1=a[1]; }
  return k; }
static u32 mkfun(u32 a,u32 b){ u32 v[2]={a,b}; return mktype(2*NAME_FUN,2,v); }
/* type variables with stamp s have their value in m */
static u32 tysub(u32 t,u32 s){ type*y=TY+t; if(!(y->meta&YF_TV)) return t; if(y->st==s) return y->m; if(y->name&1) return t;
  u32 n=y->meta&YNARGS; u32 v[n]; for(u32 i=0;i<n;i++) v[i]=tysub(targs(TY+t)[i],s); u32 r=mktype(TY[t].name,n,v); TY[t].st=s; TY[t].m=r; return r; }

/* ---------------------------------------------------------------- terms */
#define typ(n) (ND[n].t&TYMASK)
#define kind(n) ((ND[n].t>>KSH)&7)
static inline u64*place(u32 a,u32 b,u32 h){ u64 m=a>b?a:b; return HT+((4*(m&~1ull)+8*(h&7))&HTMASK); }
static u64 *T2; static u64 T2MASK,T2N;
static NOINL void grow2(void){ u64 nm=2*T2MASK+1; u64*n=area((nm+1)*8,1); for(u64 i=0;i<=T2MASK;i++) if(T2[i]){ u64 j=(T2[i]>>32)&nm; while(n[j]) j=(j+1)&nm; n[j]=T2[i]; } munmap(T2,(T2MASK+1)*8); T2=n; T2MASK=nm; }
static NOINL u32 find2(u64 ab,u32 h,u32 k,u64**slot){ if(T2N>T2MASK/2) grow2(); u64 i=h&T2MASK,e; while((e=T2[i])){ if(e>>32==h){ node*n=ND+(u32)e; if(*(u64*)n==ab&&((n->t>>KSH)&7)==k) return (u32)e; } i=(i+1)&T2MASK; } *slot=T2+i; T2N++; return 0; }
static inline u32 find(u32 a,u32 b,u32 k,u32*hh,u64**slot){ u64 ab=a|(u64)b<<32; u32 h=_mm_crc32_u64(k,ab); *hh=h; u64*q=place(a,b,h);
  for(u32 i=0;i<8;i++){ u64*s=q+(((h>>3)+i)&7); u64 e=*s; if(!e){ *slot=s; return 0; } if(e>>32==h){ node*n=ND+(u32)e; if(*(u64*)n==ab&&((n->t>>KSH)&7)==k) return (u32)e; } }
  return find2(ab,h,k,slot); }
static inline u32 newnode(u32 a,u32 b,u32 t,u64 bl,u32 h,u64*slot){ u32 r=NN++; *slot=r|(u64)h<<32; node*n=ND+r; n->a=a;n->b=b;n->t=t;n->set=0;n->bl=bl;n->st=0;n->m=0; ST(S.created++); ON_NEW(r); return r; }
static u32 mkcomb(u32 f,u32 x){ u32 h; u64*s; ST(S.comb++); u32 r=find(f,x,COMB,&h,&s); if(r){ ST(S.hit++); ON_COMB(r); return r; }
  node*F=ND+f,*X=ND+x; r=newnode(f,x,TY[F->t&TYMASK].a1|((F->t|X->t)&((F_ABS|F_TV)<<KSH)),F->bl|X->bl,h,s); ON_COMB(r); return r; }
static u32 mkleaf(u32 nm,u32 ty,u32 k,u64 bl){ u64 ab=nm|(u64)ty<<32; u32 h=_mm_crc32_u64(k,ab); u64*s; u32 r=find2(ab,h,k,&s); if(r) return r; return newnode(nm,ty,ty|k<<KSH|(TY[ty].meta>>31?F_TV<<KSH:0),bl,h,s); }
#ifndef VARBIT
#define VARBIT(nm) (NVARS++&63)
#endif
static u32 mkvar(u32 nm,u32 ty){ if(!NM[nm].vars){ NM[nm].vars=1; NM[nm].bit=VARBIT(nm); } return mkleaf(nm,ty,VAR,1ull<<NM[nm].bit); }

/* is a variable with bit b other than v free in t (not bound in the list)? */
typedef struct bl { struct bl*next; u32 v; } bl;
static int other(u32 t,u32 v,u64 b,bl*l,u32 st){
  for(;;){ node*n=ND+t; ST(S.othervisit++); if(!(n->bl&b)) return 0; u32 k=(n->t>>KSH)&7;
    if(k==VAR){ if(t==v) return 0; for(;l;l=l->next) if(l->v==t) return 0; return 1; }
    if(FST[t]==st) return 0; FST[t]=st;
    if(k==COMB){ if(other(n->a,v,b,l,st)) return 1; t=n->b; continue; }
    if(ND[n->a].bl!=b){ t=n->b; continue; }
    bl e={l,n->a}; return other(n->b,v,b,&e,++STAMP); } }
static u32 mkabs(u32 v,u32 s,u32 ty){ u32 h; u64*sl; u32 r=find(v,s,ABS,&h,&sl); if(r) return r;
  node*V=ND+v,*B=ND+s; u64 b=B->bl; if(b&V->bl){ ST(S.other++); if(!other(s,v,V->bl,0,++STAMP)) b&=~V->bl; }
  return newnode(v,s,ty|(ABS|F_ABS)<<KSH|((V->t|B->t)&(F_TV<<KSH)),b,h,sl); }
static int free1(u32 t,u32 v,u64 b,u32 st){ for(;;){ ST(S.freev++); if(t==v) return 1; node*n=ND+t; if(!(n->bl&b)) return 0; u32 k=(n->t>>KSH)&7; if(k==VAR||FST[t]==st) return 0; FST[t]=st;
    if(k==COMB){ if(free1(n->a,v,b,st)) return 1; t=n->b; continue; } if(n->a==v) return 0; t=n->b; } }
static int isfree(u32 v,u32 t){ if(!(ND[t].bl&ND[v].bl)) return 0; return free1(t,v,ND[v].bl,++STAMP); }
static NOINL u32 eqconst(u32 ty){ u32 c=mkleaf(NAME_EQ,mkfun(ty,mkfun(ty,BOOL)),CONST,0); TY[ty].eq=c; return c; }
static u32 mkeq(u32 l,u32 r){ u32 ty=typ(l); u32 c=TY[ty].eq; if(!c) c=eqconst(ty); return mkcomb(mkcomb(c,l),r); }
/* split an equation: 1 and its sides, or 0 */
static inline int isconst_eq(u32 c){ return kind(c)==CONST&&ND[c].a==NAME_EQ; }
static inline void norm(u32 t,u32*l,u32*r){ node*n=ND+t; if(((n->t>>KSH)&7)==COMB){ node*f=ND+n->a; if(((f->t>>KSH)&7)==COMB&&isconst_eq(f->a)){ *l=f->b; *r=n->b; return; } } *l=t; *r=0; }
static inline u32 termof(u32 l,u32 r){ return r?mkeq(l,r):l; }

/* the same up to bound names? */
typedef struct b2 { struct b2*next; u32 v,w; } b2;
static int aeq1(u32 s,u32 t,b2*l,u64 diff){
  for(;;){ ST(S.aeqvisit++); node*a=ND+s,*b=ND+t; if(s==t&&!(a->bl&diff)) return 1;
    u32 k=(a->t>>KSH)&7; if(k!=((b->t>>KSH)&7)) return 0;
    if(k==COMB){ if(!aeq1(a->a,b->a,l,diff)) return 0; s=a->b; t=b->b; continue; }
    if(k==ABS){ if(typ(a->a)!=typ(b->a)) return 0; b2 e={l,a->a,b->a}; u64 d=diff; if(a->a!=b->a) d|=ND[a->a].bl|ND[b->a].bl; return aeq1(a->b,b->b,&e,d); }
    if(k==VAR) for(;l;l=l->next){ if(l->v==s) return l->w==t; if(l->w==t) return 0; }
    return s==t; } }
static int aeq(u32 s,u32 t){ if(s==t) return 1; ST(S.aeq++); return aeq1(s,t,0,0); }

/* ---------------------------------------------------------------- substitution */
static u32 *VAL,*VARS; static u32 NP; static u64 BV,BT; static u32 SV;   /* pairs, masks of variables and values, stamp */
static void setpairs(void){ SV=++STAMP; BV=BT=0; for(u32 i=NP;i--;){ node*v=ND+VARS[i]; BV|=v->bl; BT|=ND[VAL[i]].bl; v->st=SV; v->m=VAL[i]; } }
static u32 primed(u32 v){ name*n=NM+ND[v].a; u8*p=malloc(n->len+1); memcpy(p,n->p,n->len); p[n->len]='\''; return mkvar(intern(p,n->len+1),ND[v].b); }
static u32 vs(u32 t);
static u32 absty(u32 t){ return ND[t].t&TYMASK; }
static NOINL u32 vs_abs(u32 t){ ST(S.walkabs++); u32 v=ND[t].a,s=ND[t].b; u32 n0=NP,*val0=VAL,*var0=VARS,sv0=SV; u64 bv0=BV,bt0=BT; u32 res;
  u32 nv[NP+1],nw[NP+1],n=0; for(u32 i=0;i<NP;i++) if(VARS[i]!=v){ nv[n]=VAL[i]; nw[n]=VARS[i]; n++; }
  if(!n){ res=t; goto out; }
  VAL=nv; VARS=nw; NP=n; setpairs(); u32 s1=vs(s); if(s1==s){ res=t; goto out; }
  int cap=0; for(u32 i=0;i<n&&!cap;i++) cap=isfree(v,nv[i])&&isfree(nw[i],s);
  if(cap){ u32 w=v; while(isfree(w,s1)) w=primed(w); nv[n]=w; nw[n]=v; NP=n+1; setpairs(); s1=vs(s); res=mkabs(w,s1,absty(t)); }
  else res=mkabs(v,s1,absty(t));
out: VAL=val0; VARS=var0; NP=n0; SV=sv0; BV=bv0; BT=bt0; for(u32 i=NP;i--;){ node*w=ND+VARS[i]; w->st=SV; w->m=VAL[i]; }
  return res; }
static u32 vs(u32 t){ node*n=ND+t; if(!(n->bl&BV)) return t; if(n->st==SV) return n->m; u32 k=(n->t>>KSH)&7; ST(S.visit++); u32 r;
  if(k==COMB){ u32 f=vs(n->a); u32 x=vs(n->b); r=mkcomb(f,x); }
  else if(k==ABS){ node*v=ND+n->a; if(v->st==SV||(v->bl&BT)) r=vs_abs(t); else { u32 s=vs(n->b); r=s==n->b?t:mkabs(n->a,s,n->t&TYMASK); } }
  else return t;
  ND[t].st=SV; ND[t].m=r; return r; }

/* instances of types: type variables with stamp SY; terms with stamp SI are done */
static u32 SY,SI;
static int clash(u32 t,u32 skip,u32 nm,u32 ty,u64 b,bl*l,u32 st){
  for(;;){ node*n=ND+t; if(!(n->bl&b)) return 0; u32 k=(n->t>>KSH)&7;
    if(k==VAR){ if(t==skip||n->a!=nm) return 0; for(;l;l=l->next) if(l->v==t) return 0; return tysub(n->b,SY)==ty; }
    if(FST[t]==st) return 0; FST[t]=st;
    if(k==COMB){ if(clash(n->a,skip,nm,ty,b,l,st)) return 1; t=n->b; continue; }
    bl e={l,n->a}; return clash(n->b,skip,nm,ty,b,&e,++STAMP); } }
static u32 inst(u32 t){ node*n=ND+t; if(!(n->t&F_TV<<KSH)) return t; if(n->st==SI) return n->m; u32 k=(n->t>>KSH)&7,r; ST(S.inst++);
  if(k==COMB){ u32 f=inst(n->a); u32 x=inst(ND[t].b); r=mkcomb(f,x); }
  else if(k==VAR) r=mkvar(n->a,tysub(n->b,SY));
  else if(k==CONST) r=mkleaf(n->a,tysub(n->b,SY),CONST,0);
  else { u32 v=n->a,s=n->b,w=inst(v);
    if((ND[v].bl&ND[t].bl)&&clash(s,v,ND[w].a,ND[w].b,ND[w].bl,0,++STAMP)){
      do w=primed(w); while(NM[ND[w].a].vars&&clash(s,0,ND[w].a,ND[w].b,ND[w].bl,0,++STAMP));
      u32 z=mkvar(ND[w].a,ND[v].b); u32 a=z,b=v; u32*V0=VAL,*W0=VARS,n0=NP; VAL=&a; VARS=&b; NP=1; setpairs(); s=vs(s); VAL=V0; VARS=W0; NP=n0; }
    u32 s1=inst(s); r=mkabs(w,s1,tysub(ND[t].t&TYMASK,SY)); }
  ND[t].st=SI; ND[t].m=r; return r; }

/* ---------------------------------------------------------------- hypotheses */
static u32 single(u32 t){ if(ND[t].set) return ND[t].set; u32 s=NHS++; HEL[NHEL]=t; HS[s]=(hset){NHEL++,1,ND[t].bl}; return ND[t].set=s; }
/* n sorted terms at HEL+NHEL: a new set */
static u32 commit(u32 n){ if(!n) return 0; if(n==1) return single(HEL[NHEL]); u32 s=NHS++; u64 b=0; for(u32 i=0;i<n;i++) b|=ND[HEL[NHEL+i]].bl; HS[s]=(hset){NHEL,n,b}; NHEL+=n; return s; }
static u32 uni(u32 p,u32 q){ if(p==q||!q) return p; if(!p) return q; ST(S.uni++);
  hset*P=HS+p,*Q=HS+q; u32*a=HEL+P->off,*ae=a+P->len,*b=HEL+Q->off,*be=b+Q->len,*o=HEL+NHEL; int na=0,nb=0;
  while(a<ae&&b<be){ if(*a==*b){ *o++=*a++; b++; } else if(*a<*b){ *o++=*a++; nb=1; } else { *o++=*b++; na=1; } }
  if(a<ae) nb=1; if(b<be) na=1; while(a<ae) *o++=*a++; while(b<be) *o++=*b++;
  if(!na) return p; if(!nb) return q; ST(S.unimerge++); return commit(o-(HEL+NHEL)); }
static u32 removeh(u32 p,u32 t){ if(!p) return 0; if(ND[t].bl&~HS[p].bl) return p; ST(S.rem++); if(ND[t].set==p) return 0; hset*P=HS+p; u32*a=HEL+P->off,n=P->len; int hit=0;
  for(u32 i=0;i<n;i++) if(a[i]==t) hit=1;
  if(!hit){ if(!(ND[t].t&F_ABS<<KSH)) return p; for(u32 i=0;i<n;i++) if((ND[a[i]].t&F_ABS<<KSH)&&aeq(a[i],t)) hit=1; if(!hit) return p; u32 k=0; for(u32 i=0;i<n;i++) if(!aeq(a[i],t)) HEL[NHEL+k++]=a[i]; return commit(k); }
  u32 k=0; for(u32 i=0;i<n;i++) if(a[i]!=t&&!((ND[t].t&ND[a[i]].t&F_ABS<<KSH)&&aeq(a[i],t))) HEL[NHEL+k++]=a[i]; return commit(k); }
static int cmpu(const void*a,const void*b){ u32 x=*(u32*)a,y=*(u32*)b; return x<y?-1:x>y; }
static u32 hmap(u32 p,u32(*f)(u32)){ if(!p) return 0; u32 n=HS[p].len,o=HS[p].off; int ch=0; u32 v[n]; for(u32 i=0;i<n;i++){ v[i]=f(HEL[o+i]); ch|=v[i]!=HEL[o+i]; } if(!ch) return p;
  if(n>1) qsort(v,n,4,cmpu); u32 k=0; for(u32 i=0;i<n;i++) if(!i||v[i]!=v[i-1]) HEL[NHEL+k++]=v[i]; return commit(k); }

static void hc_init(void){
  ND=area(1ull<<35,1); TY=area(1ull<<29,0); NM=area(1ull<<31,0); HS=area(1ull<<33,0); HEL=area(1ull<<34,0); ARGS=area(1ull<<28,0); FST=area(1ull<<32,1);
  HTMASK=(1ull<<32)-1; HT=area(8ull<<32,1); T2MASK=(1<<20)-1; T2=area(8<<20,0); TTMASK=(1<<24)-1; TTAB=area(4ull<<24,0); NTMASK=(1<<26)-1; NTAB=area(4ull<<26,0);
  NAME_EQ=intern((u8*)"=",1); NAME_AT=intern((u8*)"@",1); NAME_BOOL=intern((u8*)"bool",4); NAME_FUN=intern((u8*)"fun",3); NAME_IND=intern((u8*)"ind",3); NAME_A=intern((u8*)"A",1);
  NM[NAME_BOOL].arity=1; NM[NAME_IND].arity=1; NM[NAME_FUN].arity=3; BOOL=mktype(2*NAME_BOOL,0,0); u32 A=mktype(2*NAME_A+1,0,0);
  NM[NAME_EQ].cty=mkfun(A,mkfun(A,BOOL)); NM[NAME_AT].cty=mkfun(mkfun(A,BOOL),A); }
#endif
