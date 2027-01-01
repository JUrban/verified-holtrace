/* From a HOLTrace 1 file without claims to a binary proof of large steps.
 * Not trusted. It runs the kernel on every step it writes, so it knows where
 * the kernel puts things, and a mistake shows here.
 * usage: conv IN OUT [steps per region] */
#include "plan.h"
/* a small model of a cache, to know which lines to ask for */
#define CSETS 1024
#define CWAYS 8
static u32 CTAG[CSETS][CWAYS]; static u64 CUSE[CSETS][CWAYS],CCLK; static int WATCH; static u64 NOP_; static u32*MISS,*MISSB; static u64 NMISS;
static inline void touch(u32 area,u32 line){ if(!WATCH||line<(1u<<22)>>(area==2?4:2)) return; u32 w=area<<30|line; u32 s=(line*2654435761u>>22)&(CSETS-1); int o=0; for(int i=0;i<CWAYS;i++){ if(CTAG[s][i]==w){ CUSE[s][i]=++CCLK; return; } if(CUSE[s][i]<CUSE[s][o]) o=i; } CTAG[s][o]=w; CUSE[s][o]=++CCLK; MISS[NMISS]=w; MISSB[NMISS++]=(NOP_-1)>>3; }
#define KTOUCH(area,line) touch(area,line)
static unsigned long long KOV;
#define KLOOK KOV++
#include "kern.h"
#define PREG 0xffffffffu
static const u8*F; static u64 SZ; static const char*OUT; static u32 REGSTEPS=32768,NEXCL=0;
static u32 *SL,*SR,*DM,DST; static u8*PF; static u32 REG=1;        /* place of a node, region of that place */
static u32 *RV0,*RV1;                                               /* node at a place */
static u32 *THS,*RG; static u8*PT;                                  /* theorem: place, region; persistent? */
static u32 *NMK,*TYK,NKN,NKT; static u32*KNAM,*KTYP;                /* names and types */
static u32 *VARL,NVAR,VPOS;                                        /* variables in order */
static u32 *OS,*ORF; static u64*OB; static u64 NOS,NOR,NOH;        /* output */
static u64 ST_[32],ST_slow,ST_exp,ST_pair,ST_hint[4],ST_promo;
static inline u32*rv(u32 s){ return s<NB?RV0+s:RV1+(s-NB); }
static inline int live(u32 t){ return SR[t]==PREG||SR[t]==REG; }
static inline void setpl(u32 t,u32 s){ SL[t]=s; SR[t]=s<NB?REG:PREG; *rv(s)=t; }
static void hintout(u32 h){ if(!(NOH&31)) OB[NOH>>5]=0; OB[NOH>>5]|=(u64)h<<2*(NOH&31); NOH++; ST_hint[h]++; }
static u64 OPS; static u32 SIMC[2];
static void begin(u32 op,u32 x){ OPS=NOS; OS[NOS++]=op|x<<5; ST_[op]++; NOP_++; }
static u32 CURSTEP;
static void run(void){ if(BN) BB=KB[-1]>>2*(32-BN); KP=OS+OPS; u32 w=*KP++; WATCH=1; kstep(w); WATCH=0; if(KP!=OS+NOS||KR!=ORF+NOR||(u64)(KB-OB)!=(NOH+31)>>5){ fprintf(stderr,"step %u: op %u out of step\n",CURSTEP,w&31); exit(1); } }
static u64 COMBS,COMBE=~0ull;                                       /* the last batch of applications */
/* Is it better to leave the filter bit of v in \v. s? Kinds of steps whose terms are seldom
 * looked at again (the rule for abstractions, slow lemmas, type instances): always; else if it takes KMAX nodes */
static int CX; static u32 KMAX=2000; static u64 ST_keep,ST_clr;
static u32 keep(u32 v,u32 s){ u64 b=KN[v].bl; if(!(b&KN[s].bl)) return 0; u64 k=KOV; kother(s,b,v,0); k=KOV-k; int r=CX=='F'||CX=='s'||CX=='T'||k>=KMAX; if(r) ST_keep+=k; else ST_clr+=k; return (u32)r<<31; }
static u32 need(u32 t){ if(live(t)) return SL[t]; u32 k=kind(t); ST_exp++;
  if(k==COMB||k==ABS){ u32 a=ND[t].a,b=ND[t].b,x=need(a),y=need(b); if(!PF[t]&&SR[t]&&x>=NB&&y>=NB){ PF[t]=1; ST_promo++; } u32 ar=PF[t]; if(k==COMB){ if(NOS==COMBE&&OS[COMBS]>>5<1000000) OS[COMBS]+=32; else { COMBS=NOS; OS[NOS++]=O_COMB; NOP_++; } ST_[O_COMB]++; OS[NOS++]=x; OS[NOS++]=y|ar<<31; COMBE=NOS; setpl(t,NC[ar]); WATCH=1; kapp(x,y|ar<<31); WATCH=0; return SL[t]; }
    begin(O_ABS,x); OS[NOS++]=y|ar<<31; OS[NOS++]=TYK[typ(t)]|keep(x,y); setpl(t,NC[ar]); run(); return SL[t]; }
  if(k!=CONST){ fprintf(stderr,"variable not declared\n"); exit(1); } if(SR[t]) PF[t]=1; u32 ar=PF[t]; begin(O_CONST,NMK[ND[t].a]); OS[NOS++]=TYK[ND[t].b]|ar<<31; setpl(t,NC[ar]); run(); return SL[t]; }
/* ---- types, names, variables */
static int cmpname(const void*a,const void*b){ return cname(*(u32*)a,*(u32*)b); }
static u32 *TLV; static int cmpty(const void*a,const void*b){ u32 s=*(u32*)a,t=*(u32*)b; u32 x=2*NMK[TY[s].name>>1]+(TY[s].name&1),y=2*NMK[TY[t].name>>1]+(TY[t].name&1); if(x!=y) return x<y?-1:1; u32 n=TY[s].meta&YNARGS; for(u32 i=0;i<n;i++){ u32 p=TYK[targs(TY+s)[i]],q=TYK[targs(TY+t)[i]]; if(p!=q) return p<q?-1:1; } return 0; }
static int cmpvar(const void*a,const void*b){ u32 s=*(u32*)a,t=*(u32*)b; u32 x=TYK[ND[s].b],y=TYK[ND[t].b]; if(TLV[x]!=TLV[y]) return TLV[x]<TLV[y]?-1:1; if(x!=y) return x<y?-1:1; x=NMK[ND[s].a]; y=NMK[ND[t].a]; return x<y?-1:x>y; }
static u32 *HDV; static u8*VBIT; static u32*ABSN; static int cmpabs(const void*a,const void*b){ u32 x=ABSN[*(u32*)a],y=ABSN[*(u32*)b]; return x>y?-1:x<y; }
static u32 HD[16]; static u32*HN,*HT_; static u64 NHT; static u8*HS_; static u64 NHSB;
static void tables(void){
  NMK=area(4ull*NNM+64,0); TYK=area(4ull*NTY+64,0); KNAM=area(4ull*NNM+256,0); KTYP=area(4ull*NTY+64,0); u8*us=area(NNM+1,0); u32*lv=area(4ull*NNM+64,0);
  for(u32 i=1;i<NTY;i++) us[TY[i].name>>1]=1; for(u32 i=1;i<NN;i++) if(kind(i)==VAR||kind(i)==CONST) us[ND[i].a]=1; for(u32 i=0;i<NTD;i++){ us[TD[i].abs]=us[TD[i].rep]=us[TD[i].tyop]=1; lv[TD[i].tyop]=i+1; }
  u32 fix[NFIX]={NAME_BOOL,NAME_EQ,NAME_FUN,NAME_IND,NAME_AT,NAME_A}; for(u32 i=0;i<NFIX;i++){ KNAM[i]=fix[i]; us[fix[i]]=0; } NKN=NFIX; for(u32 i=1;i<NNM;i++) if(us[i]) KNAM[NKN++]=i; qsort(KNAM+NFIX,NKN-NFIX,4,cmpname); for(u32 i=0;i<NKN;i++) NMK[KNAM[i]]=i;
  HN=area(12ull*NKN+64,0); HS_=area(1<<26,0); for(u32 i=0;i<NKN;i++){ name*n=NM+KNAM[i]; HN[3*i]=n->len; HN[3*i+1]=n->arity; HN[3*i+2]=lv[KNAM[i]]; memcpy(HS_+NHSB,n->p,n->len); NHSB+=n->len; }
  /* types: after the last of their arguments, in order of operator and arguments */
  u32*cnt=area(4ull*NTY+64,0),*ph=area(4ull*NTY+64,0),*pn=area(8ull*(NARGS+2ull*NTY)+64,0); u32 np=1; u32*rh=area(4ull*NTY+64,0),*rn_=area(4ull*NTY+64,0),*g=area(4ull*NTY+64,0);
  u32 ng=0; for(u32 i=1;i<NTY;i++){ u32 n=TY[i].meta&YNARGS; u32*a=targs(TY+i); if(!n) g[ng++]=i; for(u32 j=0;j<n;j++){ int dup=0; for(u32 k=0;k<j;k++) dup|=a[k]==a[j]; if(dup) continue; cnt[i]++; pn[2*np]=i; pn[2*np+1]=ph[a[j]]; ph[a[j]]=np++; } }
  TLV=area(4ull*NTY+64,0); for(u32 k=0;;k++){ if(k){ if(k>NKT) break; ng=0; for(u32 e=rh[KTYP[k-1]];e;e=rn_[e]) g[ng++]=e; } qsort(g,ng,4,cmpty); for(u32 j=0;j<ng;j++){ u32 t=g[j]; TYK[t]=NKT; KTYP[NKT]=t; u32 l=TY[t].name&1?0:lv[TY[t].name>>1]; for(u32 i=0;i<(TY[t].meta&YNARGS);i++){ u32 m=TLV[TYK[targs(TY+t)[i]]]; if(m>l) l=m; } TLV[NKT++]=l; for(u32 e=ph[t];e;e=pn[2*e+1]){ u32 p=pn[2*e]; if(!--cnt[p]){ rn_[p]=rh[t]; rh[t]=p; } } } }
  if(NKT!=NTY-1) fail("order of types"); HT_=area(16ull*NTY+4ull*NARGS+64,0); for(u32 i=0;i<NKT;i++){ type*y=TY+KTYP[i]; HT_[NHT++]=2*NMK[y->name>>1]+(y->name&1); for(u32 j=0;j<(y->meta&YNARGS);j++) HT_[NHT++]=TYK[targs(y)[j]]; }
  /* variables, and a bit for each: the ones bound most often get their own */
  VARL=area(4ull<<24,0); ABSN=area(4ull*NN+64,0); VBIT=area(NN+64ull,0); for(u32 i=1;i<NN;i++){ if(kind(i)==VAR) VARL[NVAR++]=i; else if(kind(i)==ABS) ABSN[ND[i].a]++; }
  qsort(VARL,NVAR,4,cmpabs); for(u32 i=0;i<NVAR;i++) VBIT[VARL[i]]=i<NEXCL?i:NEXCL+(i-NEXCL)%(64-NEXCL); qsort(VARL,NVAR,4,cmpvar); HDV=area(12ull*NVAR+64,0); for(u32 i=0;i<NVAR;i++){ u32 v=VARL[i]; HDV[3*i]=NMK[ND[v].a]; HDV[3*i+1]=TYK[ND[v].b]; HDV[3*i+2]=VBIT[v]; }
  kinit(NKN,NKT,NVAR); knames(HN,HS_,NHSB,NKN); u32 eqt=TYK[NM[NAME_EQ].cty],set=TYK[NM[NAME_AT].cty]; ktypes(HT_,NHT,NKT,eqt,set); KVARS=HDV; KVEND=HDV+3ull*NVAR;
  HD[2]=NKN; HD[3]=NKT; HD[4]=NVAR; HD[8]=NHSB; HD[9]=NHT; HD[10]=eqt; HD[11]=set; memcpy(HD,&(u64){KMAGIC},8); }
static void newvars(u32 lvl){ u32 n=0; while(VPOS+n<NVAR&&TLV[TYK[ND[VARL[VPOS+n]].b]]<=lvl) n++; if(!n) return; for(u32 i=0;i<n;i++) setpl(VARL[VPOS+i],NC[1]+i); begin(O_VARS,n); run(); VPOS+=n; }
/* ---- what must outlive its region */
static void mark(u32 t){ while(!PF[t]){ PF[t]=1; u32 k=kind(t); if(k!=COMB&&k!=ABS) return; mark(ND[t].a); t=ND[t].b; } }
static u32*LAST; static void use(u32 x,u32 i){ if(LAST[x]<i) LAST[x]=i; }
static void lifetimes(void){ LAST=area(4ull*NTH+64,0); RG=area(4ull*NTH+64,0); PT=area(NTH+64ull,0); u32 n=0;
  for(u32 i=0;i<NTH;i++){ inf*s=I+i; if(s->dead) continue; RG[i]=1+n++/REGSTEPS; if(s->tag=='P'){ LE[i]=(lem){s->p,0,0,0,0,s->q}; s->tag='L'; } if(s->tag=='L'){ use(LE[i].L,i); if(LE[i].mp!=NONE) use(LE[i].mp,i); for(u32 e=LE[i].first;e;e=PR[e].next) use(PR[e].y,i); } else { if(isone(s->tag)||istwo(s->tag)) use(s->p,i); if(istwo(s->tag)) use(s->q,i); } }
  use(LB[NLB-1].th,NTH-1); u32 np=0; for(u32 i=0;i<NTH;i++){ inf*s=I+i; if(s->dead) continue; int c=s->tag=='C'||s->tag=='X'; if(c||(LAST[i]&&RG[LAST[i]]!=RG[i])){ PT[i]=1; np++; mark(s->t.l); if(s->t.r) mark(s->t.r); for(u32 k=0;k<HS[s->t.h].len;k++) mark(HEL[HS[s->t.h].off+k]); } if(s->tag=='X') mark(s->arg); if(s->tag=='A') mark(TD[0].l1?s->arg:0); }
  fprintf(stderr,"%u steps, %u theorems outlive their region\n",n,np); }
/* ---- one use of a lemma */
static u32 SBT; static inline k64 kbit(u32 v){ return KN[SL[v]].bl; }
static u32 *SB,*SV_,SBS; static u32 BVK[1<<16],NBV; static u32 EXP[1<<16],EXT[1<<16],NEXP; static k64 bv,av; static u32 PAS[1<<14],NPAS; static void pas(u32 v){ av|=KN[v].bl; if(NPAS<1<<14) PAS[NPAS++]=v; }
static int slow,dry; static u64 WHY[4]; static k64 WHYB;
#define BOUND(p) (SB[KN[p].b]==SBS)
static void bindv(u32 p,u32 t){ SB[KN[p].b]=SBS; SV_[KN[p].b]=t; if(NBV>=1<<16) fail("variables"); BVK[NBV++]=p; }
/* TV: the value a variable must get. A premise may offer one with other bound names: then the pair is written out. */
static u32 *TV,*TVS; static void setv(u32 p,u32 t){ u32 n=KN[p].b,w=TVS[n]==SBT?TV[n]:*rv(p); if(t!=w){ if(!aeq(t,w)||!dry){ if(!dry) fail("pair missing"); slow=1; return; } EXP[NEXP]=p; EXT[NEXP++]=w; } bindv(p,w); }
/* the kernel may see the other one first, so the pair is needed here too */
static void chkv(u32 p,u32 t){ u32 w=SV_[KN[p].b]; if(w==t) return; if(!aeq(w,t)){ slow=1; return; } if(!dry) return; for(u32 k=0;k<NEXP;k++) if(EXP[k]==p) return; EXP[NEXP]=p; EXT[NEXP++]=w; }
static void simg(u32 p,u32 t,b2*e,k64 d){ for(;;){ if(slow) return; knode*a=KN+p; u32 k=kind(t);
  if(PK(a)==KVAR){ for(b2*f=e;f;f=f->next) if(f->v==p||f->w==t){ if(!(f->v==p&&f->w==t)) slow=1; return; } if(a->bl&bv){ for(b2*f=e;f;f=f->next) if(isfree(f->w,t)){ slow=1; return; } if(BOUND(p)) chkv(p,t); else setv(p,t); } else if(*rv(p)!=t) slow=1; return; }
  if(*rv(p)==t&&!(a->bl&(bv|d))) return;
  if(PK(a)==KCOMB){ if(k!=COMB){ slow=1; return; } simg(PA(a),ND[t].a,e,d); p=a->b; t=ND[t].b; continue; }
  if(PK(a)==KABS){ if(k!=ABS||typ(ND[t].a)!=typ(*rv(PA(a)))){ slow=1; return; } b2 f={e,PA(a),ND[t].a}; if(*rv(PA(a))!=ND[t].a) d|=KN[PA(a)].bl|kbit(ND[t].a); simg(a->b,ND[t].b,&f,d); return; }
  if(*rv(p)!=t) slow=1; return; } }
static void simw(u32 p,u32 t){ for(;;){ if(slow) return; knode*a=KN+p; if(!(a->bl&bv)){ if(*rv(p)!=t&&!aeq(*rv(p),t)) slow=1; return; }
  if(PK(a)==KVAR){ if(BOUND(p)) chkv(p,t); else setv(p,t); return; } u32 k=kind(t);
  if(PK(a)==KCOMB){ if(k!=COMB){ slow=1; return; } simw(PA(a),ND[t].a); p=a->b; t=ND[t].b; continue; }
  if(k!=ABS){ slow=1; return; } if(*rv(PA(a))!=ND[t].a){ simg(p,t,0,0); return; } pas(PA(a)); p=a->b; t=ND[t].b; } }
static void simb(u32 p,u32 t){ if(slow) return; knode*a=KN+p; if(!(a->bl&bv)){ if(*rv(p)!=t) slow=1; return; }
  if(PK(a)==KVAR){ if(BOUND(p)){ if(SV_[a->b]!=t) slow=1; return; } if(*rv(p)!=t){ if(!dry) fail("pair missing"); EXP[NEXP]=p; EXT[NEXP++]=t; } bindv(p,t); return; }
  if(live(t)||(dry&&DM[t]==DST)){ if(!dry){ hintout(2); ORF[NOR++]=SL[t]; } simw(p,t); return; }
  u32 ar=PF[t]; if(dry) DM[t]=DST; else hintout(ar); u32 k=kind(t); if((PK(a)==KCOMB)!=(k==COMB)||(k!=COMB&&k!=ABS)){ slow=1; return; }
  if(k==COMB) simb(PA(a),ND[t].a); else { if(*rv(PA(a))!=ND[t].a){ slow=1; return; } pas(PA(a)); } simb(a->b,ND[t].b); if(!dry) setpl(t,SIMC[ar]++); }
/* as split() of the kernel; t: the instance */
static int simsplit(u32 p,u32 t,k32*l,k32*r){ knode*a=KN+p,*f=KN+PA(a); if(PK(a)!=KCOMB||PK(f)!=KCOMB) return 0; *l=f->b; *r=a->b; k32 h=PA(f); if(iseqc(h)) return 1; knode*q=KN+h; u32 e=ND[ND[t].a].a; if(PK(q)!=KVAR||!(q->bl&bv)||!isconst_eq(e)) return 0;
  if(BOUND(h)) return SV_[q->b]==e; if(!dry) fail("pair missing"); EXP[NEXP]=h; EXT[NEXP++]=e; bindv(h,e); return 1; }
static void simc(u32 p,u32 y){ thm*Y=&I[y].t; if(!Y->r){ simw(p,Y->l); return; } if(NK(p)==KVAR){ if(!(KN[p].bl&bv)){ slow=1; return; } u32 t=termof(Y->l,Y->r); if(BOUND(p)){ if(SV_[KN[p].b]!=t) slow=1; return; } if(!dry) fail("pair missing"); EXP[NEXP]=p; EXT[NEXP++]=t; bindv(p,t); return; }
  k32 l,r; if(!simsplit(p,termof(Y->l,Y->r),&l,&r)){ slow=1; return; } simw(l,Y->l); simw(r,Y->r); }
/* bits of a term that this step will make: at least those the kernel will compute */
static k64 blsoon(u32 t){ if(live(t)) return KN[SL[t]].bl; u32 k=kind(t); if(k!=COMB&&k!=ABS) return 0; return blsoon(ND[t].a)|blsoon(ND[t].b); }
static void lemma(u32 i){ inf*s=I+i; lem*l=LE+i; kthm*K=KT+THS[l->L]; static u32 vv[1<<16],ww[1<<16]; u32 np=0; for(u32 k=0;k<l->np;k++){ u32 w=POOL[l->po+2*k],v=POOL[l->po+2*k+1]; if(w==v) continue; ww[np]=w; vv[np++]=v; }
  VAL=vv; VARS=ww; NP=np; setpairs(); k32 hn,one; const k32*he=elems(K->h,&hn,&one); u32 hs[hn+1],as[hn+1],ee[hn+1]; for(u32 j=0;j<hn;j++){ ee[j]=he[j]; hs[j]=vs(*rv(he[j])); as[j]=NONE; }
  for(u32 e=l->first;e;e=PR[e].next){ int hit=0; for(u32 j=0;j<hn;j++) if(as[j]==NONE&&(hs[j]==PR[e].form||aeq(hs[j],PR[e].form))){ as[j]=PR[e].y; hit=1; } if(!hit) fail("premise without a hypothesis"); }
  bv=0; SBT++; for(u32 k=np;k--;){ knode*q=KN+SL[ww[k]]; bv|=q->bl; TVS[q->b]=SBT; TV[q->b]=vv[k]; }
  u32 ar=PT[i],mp=l->mp; k64 BVS=bv; u32 tl=s->t.l,tr=s->t.r; k32 pl=K->l,pr=K->r,ql=K->l; u32 inst0=mp!=NONE&&!K->r?vs(*rv(K->l)):0; if(mp!=NONE){ k32 q=K->r; if(!q){ knode*a=KN+ql,*f=KN+PA(a); q=a->b; ql=PK(a)==KCOMB&&PK(f)==KCOMB?f->b:0; } pl=q; pr=0; iseq(q,&pl,&pr); } u32 tl0=tl,tr0=tr; if(!pr&&tr){ tl=termof(tl,tr); tr=0; }
  slow=0; NEXP=0;
  for(dry=1;dry>=0;dry--){ SBS++; DST++; NBV=0; av=0; NPAS=0; if(!dry){ for(u32 k=0;k<NEXP;k++) need(EXT[k]); for(u32 k=0;k<NEXP;k++) bindv(EXP[k],EXT[k]); SIMC[0]=NC[0]; SIMC[1]=NC[1]; }
    u64 r0=NOR,h0=NOH; u32 ne=NEXP; (void)ne; (void)r0; (void)h0;
    for(u32 j=0;j<hn;j++) if(as[j]!=NONE) simc(ee[j],as[j]); if(mp!=NONE){ if(inst0){ k32 x,y; if(!simsplit(K->l,inst0,&x,&y)) slow=1; } if(!slow) simc(ql,mp); } simb(pl,tl); if(pr) simb(pr,tr); for(u32 j=0;j<hn;j++) if(as[j]==NONE) simb(ee[j],hs[j]);
    if(slow){ if(!dry) fail("slow after all"); break; }
    if(dry){ /* nothing may be captured */ for(u32 k=0;k<NEXP;k++) need(EXT[k]); k64 bt=0; for(u32 k=0;k<NBV;k++){ u32 t=SV_[KN[BVK[k]].b]; if(live(t)) bt|=KN[SL[t]].bl; else bt|=blsoon(t); } if(av&(bv|bt)) for(u32 m=0;m<NPAS&&!slow;m++){ u32 v=PAS[m],h=*rv(v); if(!(KN[v].bl&(bv|bt))) continue; if(BOUND(v)&&SV_[KN[v].b]!=h){ slow=2; WHYB=KN[v].bl; } for(u32 k=0;k<NBV&&!slow;k++) if(BVK[k]!=v&&isfree(h,SV_[KN[BVK[k]].b])){ slow=3; WHYB=KN[v].bl; } } if(slow) break; if(NPAS>=1<<14){ slow=3; break; } } }
  if(slow){ CX='s'; ST_slow++; WHY[slow]++; if(slow>1&&WHYB>>NEXCL) WHY[0]++; if(inst0){ need(inst0); tl=termof(tl0,tr0); tr=pr=0; } for(u32 k=0;k<np;k++) need(vv[k]); for(u32 j=0;j<hn;j++) if(as[j]!=NONE&&I[as[j]].t.r) need(termof(I[as[j]].t.l,I[as[j]].t.r)); if(mp!=NONE&&(inst0||I[mp].t.r)) need(termof(I[mp].t.l,I[mp].t.r)); u32 a=need(tl),b=tr?need(tr):0; for(u32 j=0;j<hn;j++) if(as[j]==NONE) need(hs[j]); begin(O_LEMS,THS[l->L]); OS[NOS++]=np|ar<<31|(mp!=NONE)<<29; for(u32 k=0;k<np;k++){ OS[NOS++]=SL[ww[k]]; OS[NOS++]=SL[vv[k]]; }
    for(u32 j=0;j<hn;j++){ if(as[j]==NONE) OS[NOS++]=SL[hs[j]]|PERS; else { OS[NOS++]=THS[as[j]]; thm*Y=&I[as[j]].t; if(Y->r) OS[NOS++]=SL[termof(Y->l,Y->r)]; } } if(mp!=NONE&&inst0){ OS[NOS++]=THS[mp]; OS[NOS++]=SL[inst0]; OS[NOS++]=need(termof(I[mp].t.l,I[mp].t.r)); } else if(mp!=NONE){ OS[NOS++]=THS[mp]; if(I[mp].t.r) OS[NOS++]=SL[termof(I[mp].t.l,I[mp].t.r)]; } if(!inst0){ OS[NOS++]=a; if(pr) OS[NOS++]=b; } }
  else { begin(O_LEM,THS[l->L]); u32 hc=hn==0?0:hn>1?3:as[0]==NONE?1:2; OS[NOS++]=NEXP|ar<<31|((mp!=NONE)|(bv!=0)<<1|hc<<2)<<16; if(bv){ memcpy(OS+NOS,&BVS,8); NOS+=2; } for(u32 k=0;k<NEXP;k++){ OS[NOS++]=EXP[k]; OS[NOS++]=SL[EXT[k]]; ST_pair++; } if(hc>1) for(u32 j=0;j<hn;j++) OS[NOS++]=as[j]==NONE?~0u:THS[as[j]]; if(mp!=NONE) OS[NOS++]=THS[mp]; }
  THS[i]=TC[ar]; run(); }
static void child(u32 t){ if(live(t)){ hintout(2); ORF[NOR++]=SL[t]; } else { u32 ar=PF[t]; hintout(ar); setpl(t,SIMC[ar]++); } }
/* what do plain instances feed? */
static void feeds(void){ u32*uc=area(4ull*NTH+64,0); u8*how=area(NTH+64ull,0); for(u32 i=0;i<NTH;i++){ inf*s=I+i; if(s->dead) continue; if(s->tag=='L'){ uc[LE[i].L]++; how[LE[i].L]='l'; if(LE[i].mp!=NONE) uc[LE[i].mp]++,how[LE[i].mp]='m'; for(u32 e=LE[i].first;e;e=PR[e].next) uc[PR[e].y]++,how[PR[e].y]='p'; } else { if(isone(s->tag)||istwo(s->tag)) uc[s->p]++,how[s->p]=s->tag; if(istwo(s->tag)) uc[s->q]++,how[s->q]=s->tag+32; } }
  u64 one[256]={0},many=0,z=0; for(u32 i=0;i<NTH;i++){ inf*s=I+i; if(s->dead||s->tag!='L'||LE[i].first||LE[i].mp!=NONE) continue; if(!uc[i]) z++; else if(uc[i]>1) many++; else one[how[i]]++; } fprintf(stderr,"plain instances: used more than once %llu, once by",(unsigned long long)many); for(int i=0;i<256;i++) if(one[i]) fprintf(stderr," %c %llu",i,(unsigned long long)one[i]); fprintf(stderr,"\n"); }
static void debugcheck(u32 i){ inf*s=I+i; kthm*k=KT+THS[i]; if(*rv(k->l)!=s->t.l||(k->r?*rv(k->r):0)!=s->t.r){ fprintf(stderr,"step %u %c: wrong conclusion\n",i,s->tag); exit(1); } k32 n,one; const k32*e=elems(k->h,&n,&one); int ok=n==HS[s->t.h].len; for(u32 j=0;j<n;j++){ int in=0; for(u32 m=0;m<HS[s->t.h].len;m++) in|=HEL[HS[s->t.h].off+m]==*rv(e[j]); ok&=in; } if(!ok){ fprintf(stderr,"step %u %c: other hypotheses\n",i,s->tag); exit(1); } }

static void hp(u32 t){ node*n=ND+t; u32 k=kind(t); if(k==COMB){ fprintf(stderr,"("); hp(n->a); fprintf(stderr," "); hp(n->b); fprintf(stderr,")"); } else if(k==ABS){ fprintf(stderr,"(\\%.*s. ",(int)NM[ND[n->a].a].len,NM[ND[n->a].a].p); hp(n->b); fprintf(stderr,")"); } else fprintf(stderr,"%.*s",(int)NM[n->a].len,NM[n->a].p); }
static void showstep(u32 i){ inf*s=I+i; if(s->tag!='L') return; lem*l=LE+i; fprintf(stderr,"lemma: "); hp(termof(I[l->L].t.l,I[l->L].t.r)); for(u32 k=0;k<l->np;k++){ fprintf(stderr,"\n  pair "); hp(POOL[l->po+2*k]); fprintf(stderr," := "); hp(POOL[l->po+2*k+1]); } if(l->mp!=NONE){ fprintf(stderr,"\n  mp "); hp(termof(I[l->mp].t.l,I[l->mp].t.r)); } fprintf(stderr,"\n  result "); hp(termof(s->t.l,s->t.r)); fprintf(stderr,"\n"); }
static int done; static void where(void){ if(!done) fprintf(stderr,"at step %u %c, slow %d, bad %u, AV&(BV|BT) %llx, pairs %u\n",CURSTEP,I[CURSTEP].tag,slow,bad,(unsigned long long)(AV&(BV|BT)),NEXP), showstep(CURSTEP); }
static void go(void){ atexit(where); hc_init(); plan_alloc(); hc_run(F,SZ); plan(); fprintf(stderr,"%u inferences read, target %.*s\n",NTH,(int)NM[LB[NLB-1].name].len,NM[LB[NLB-1].name].p);
  u64 cap=NN+(64ull<<20); SL=area(4*cap,0); SR=area(4*cap,0); DM=area(4*cap,0); PF=area(cap,0); RV0=area(4ull*NB,0); RV1=area(4ull*MAXI,0); THS=area(4ull*NTH+64,0); OS=area(4ull<<30,0); ORF=area(4ull<<28,0); OB=area(1ull<<30,0); MISS=area(1ull<<30,0); MISSB=area(1ull<<30,0);
  for(u32 i=0,k=0;i<NTH;i++) if(I[i].tag=='A') I[i].arg=ND[TD[k++].l2].a;
  tables(); SB=area(4ull*NVAR+128,0); SV_=area(4ull*NVAR+128,0); TV=area(4ull*NVAR+128,0); TVS=area(4ull*NVAR+128,0); lifetimes(); KB=OB; KR=ORF; KPEND=(k32*)~0ull; KREND=(k32*)~0ull; KBEND=(k64*)~0ull; KST=1; newvars(0); u32 ntd=0,ndd=0; (void)ndd;
  feeds();
  for(u32 i=0;i<NTH;i++){ inf*s=I+i; if(s->dead) continue; CURSTEP=i; if(RG[i]!=REG){ REG=RG[i]; begin(O_RESET,0); run(); } u32 ar=PT[i],arb=ar<<31;
    CX=s->tag; switch(s->tag){
    case 'L': lemma(i); break;
    case 'R': case 'U': case 'B': case 'X': { u32 x=need(s->arg); begin(s->tag=='R'?O_REFL:s->tag=='U'?O_ASM:s->tag=='B'?O_BETA:O_AX,x); OS[NOS++]=arb; THS[i]=TC[ar]; run(); break; }
    case 'E': { thm*a=&I[s->p].t,*b=&I[s->q].t; SIMC[0]=NC[0]; SIMC[1]=NC[1]; child(s->t.l); if(!(a->l==a->r&&b->l==b->r)) child(s->t.r); begin(O_EQ,THS[s->p]); OS[NOS++]=THS[s->q]|arb; THS[i]=TC[ar]; run(); break; }
    case 'F': { thm*a=&I[s->p].t; u32 v=need(s->arg); SIMC[0]=NC[0]; SIMC[1]=NC[1]; child(s->t.l); if(a->l!=a->r) child(s->t.r); begin(O_FUN,THS[s->p]); OS[NOS++]=v|arb; OS[NOS++]=TYK[typ(s->t.l)]|keep(v,KT[THS[s->p]].l)|keep(v,KT[THS[s->p]].r); THS[i]=TC[ar]; run(); break; }
    case 'V': begin(O_TRANS,THS[s->p]); OS[NOS++]=THS[s->q]|arb; THS[i]=TC[ar]; run(); break;
    case 'Z': { u32 p=need(s->t.l),q=need(s->t.r); u32 al=0; for(int w=0;w<2;w++){ hset*h=HS+I[w?s->q:s->p].t.h; u32 t=w?s->t.l:s->t.r; for(u32 k=0;k<h->len;k++){ u32 e=HEL[h->off+k]; if(e!=t&&aeq(e,t)) al=1; } } begin(O_DED,THS[s->p]); OS[NOS++]=THS[s->q]|arb; OS[NOS++]=p; OS[NOS++]=q|al<<31; THS[i]=TC[ar]; run(); break; }
    case 'T': { SY=++STAMP; u32 np=0; for(u32 k=0;k<s->np;k++){ type*y=TY+POOL[s->po+2*k]; if(y->st!=SY){ y->st=SY; y->m=POOL[s->po+2*k+1]; } } SI=++STAMP; kthm*K=KT+THS[s->p]; k32 hn,one; const k32*he=elems(K->h,&hn,&one); u32 hs[hn+1]; for(u32 j=0;j<hn;j++) hs[j]=inst(*rv(he[j])); u32 tl=s->t.l,tr=s->t.r; if(!K->r&&tr){ tl=termof(tl,tr); tr=0; }
        need(tl); if(tr) need(tr); for(u32 j=0;j<hn;j++) need(hs[j]); begin(O_TINST,THS[s->p]); u64 at=NOS++; for(u32 k=0;k<s->np;k++){ u32 v=POOL[s->po+2*k],t=POOL[s->po+2*k+1]; int dup=0; for(u32 m=0;m<k;m++) dup|=POOL[s->po+2*m]==v; if(v==t||dup) continue; OS[NOS++]=TYK[v]; OS[NOS++]=TYK[t]; np++; } OS[at]=np|arb; for(u32 j=0;j<hn;j++) OS[NOS++]=SL[hs[j]]; OS[NOS++]=SL[tl]; if(tr) OS[NOS++]=SL[tr]; THS[i]=TC[ar]; run(); break; }
    case 'C': { u32 r=need(s->t.r); begin(O_DEF,NMK[ND[s->t.l].a]); OS[NOS++]=r; setpl(s->t.l,NC[1]); THS[i]=TC[1]; run(); break; }
    case 'A': { tdef*D=TD+ntd; begin(O_TDEF,THS[s->p]); u32 T=typ(D->r1),t=typ(ND[D->l2].b); OS[NOS++]=NMK[D->tyop]; OS[NOS++]=NMK[D->abs]; OS[NOS++]=NMK[D->rep]; OS[NOS++]=TYK[T]; OS[NOS++]=TYK[mkfun(t,T)]; OS[NOS++]=TYK[mkfun(T,t)]; run(); newvars(++ntd); u32 l=need(s->t.l),r=need(s->t.r); begin(O_TDEF2,ntd-1); OS[NOS++]=arb; OS[NOS++]=l; OS[NOS++]=r; THS[i]=TC[ar]; run(); break; }
    case 'D': { u32 k=0; while(TD[k].l2!=s->t.l||TD[k].r2!=s->t.r) k++; u32 l=need(s->t.l),r=need(s->t.r); begin(O_TDEF2,k); OS[NOS++]=1|arb; OS[NOS++]=l; OS[NOS++]=r; THS[i]=TC[ar]; run(); break; }
    default: fail("step"); }
    debugcheck(i); }
  begin(O_END,THS[LB[NLB-1].th]); KPEND=OS+NOS; run();
  static const char*on[]={"comb","abs","const","lemma","lemma-slow","mkcomb","abs-rule","trans","deduct","refl","assume","beta","insttype","axiom","def","typedef","typedef2","reset","vars","end"}; for(int i=0;i<20;i++) fprintf(stderr,"%s %llu  ",on[i],(unsigned long long)ST_[i]);
  fprintf(stderr,"\nfilter bits: %llu nodes looked at, %llu saved",(unsigned long long)ST_clr,(unsigned long long)ST_keep);
  fprintf(stderr,"\npairs %llu, hints: nursery %llu persistent %llu existing %llu; promoted %llu\npersistent: %u nodes (%u variables) %u theorems %u set words\n",(unsigned long long)ST_pair,(unsigned long long)ST_hint[0],(unsigned long long)ST_hint[1],(unsigned long long)ST_hint[2],(unsigned long long)ST_promo,NC[1]-NB,NVAR,TC[1]-TB,HC[1]-HB);
  fprintf(stderr,"slow lemmas: other bound names %llu, binder in the domain %llu, binder in a value %llu; with a shared bit %llu\n",(unsigned long long)WHY[1],(unsigned long long)WHY[2],(unsigned long long)WHY[3],(unsigned long long)WHY[0]);
  /* the list before block b is for block b+1 */
  u32*PFL=area(1ull<<30,0); u64 npf=0,m=0; while(m<NMISS&&MISSB[m]==0) m++; for(u64 b=0;b<(NOP_+7)>>3;b++){ u64 at=npf++; while(m<NMISS&&MISSB[m]<=b+1) PFL[npf++]=MISS[m++]; PFL[at]=npf-at-1; } while(npf<16) PFL[npf++]=0; HD[12]=npf; fprintf(stderr,"%llu lines to prefetch\n",(unsigned long long)NMISS);
  HD[5]=NOS; HD[6]=NOR; HD[7]=(NOH+31)>>5; FILE*o=fopen(OUT,"wb"); if(!o){ perror(OUT); exit(1); } fwrite(HD,64,1,o); fwrite(HN,8,(3ull*NKN+1)>>1,o); fwrite(HT_,8,(NHT+1)>>1,o); fwrite(HDV,8,(3ull*NVAR+1)>>1,o); fwrite(HS_,8,(NHSB+7)>>3,o); fwrite(OS,8,(NOS+1)>>1,o); fwrite(ORF,8,(NOR+1)>>1,o); fwrite(OB,8,HD[7],o); fwrite(PFL,8,(npf+1)>>1,o); u64 sz=ftell(o); if(fclose(o)){ perror(OUT); exit(1); }
  fprintf(stderr,"%llu bytes: steps %llu references %llu hints %llu tables %llu\n",(unsigned long long)sz,4ull*NOS,4ull*NOR,8ull*HD[7],(unsigned long long)sz-4ull*NOS-4ull*NOR-8ull*HD[7]); fflush(stderr); _exit(0); }
int main(int argc,char**argv){ if(argc<3) return 2; F=readfile(argv[1],&SZ); OUT=argv[2]; if(argc>3) REGSTEPS=atoi(argv[3]); if(argc>4) NEXCL=atoi(argv[4]); if(argc>5) KMAX=atoi(argv[5]); onstack(go); }
