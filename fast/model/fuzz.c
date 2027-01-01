/* random steps against the kernel itself; every theorem it stores is evaluated in finite models,
 * every node and set is checked against the invariants */
#include <stdio.h>
#include <stdlib.h>
#include <setjmp.h>
#include <stdint.h>
#include <string.h>
#include <fcntl.h>
#include <sys/stat.h>
#include <sys/mman.h>
#include <x86intrin.h>
static jmp_buf JB; static const char *MSG="";
#define exit(c) longjmp(JB,1)
#define fprintf(f,fmt,s) (MSG=(s))
#include "../kern.h"
#undef exit
#undef fprintf
static uint64_t rs; static uint32_t rnd(uint32_t n){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>11)%n;}
static k32 w[4096],rf[4096]; static k64 hb[64]; static int nw,nr,nh;
static k32 V[64],NV,BN0[2],BT0[2],BH0[2]; static k64 cnt[40],okc[40]; static char failat[40][40];
static k32 rthm_(void){ k32 n0=TC[0],n1=TC[1]-TB; if(!(n0+n1)) return 0; return n0&&rnd(2)||!n1?rnd(n0):TB+rnd(n1); }
static void hintp(k32 h){ if(!(nh&31)) hb[nh>>5]=0; hb[nh>>5]|=(k64)h<<(2*(nh&31)); nh++; }
static void chknode(k32 i); static void chkthm(k32 i); static k64 MUT,MOK; static int RAW;
static k32 rword(void){ switch(rnd(8)){ case 0: case 1: return 0; case 2: return rnd(NC[0]); case 3: return NB+rnd(NC[1]-NB); case 4: return 1u<<31|rnd(NC[0]); case 5: return 1u<<31|(NB+rnd(NC[1]-NB)); case 6: return ~0u; default: return rnd(64); } }
static int run(void){ /* one step from w; 1 if accepted */ int mu=0;
  if(NC[1]>NB+20&&!RAW&&!rnd(8)){ mu=1; MUT++; int k=1+!rnd(4); while(k--){ int c=rnd(10); if(c==0) w[0]=(w[0]&31)|((w[0]&31)==O_COMB?0:rthm_()<<5); else if(c==1&&nr) rf[rnd(nr)]=rword(); else if(c==2&&nh) hb[0]^=1ull<<rnd(2*(nh<32?nh:32)); else if(nw>1) w[1+rnd(nw-1)]=rword(); } }
  k32 sn[6]={NC[0],NC[1],TC[0],TC[1],HC[0],HC[1]}; k32 op=w[0]&31; cnt[op]++;
  w[nw]=w[nw+1]=w[nw+2]=w[nw+3]=0;
  KP=w;KPEND=w+nw;KR=rf;KREND=rf+nr;KB=hb;KBEND=hb+((nh+31)>>5);BN=0;
  if(setjmp(JB)){NC[0]=sn[0];NC[1]=sn[1];TC[0]=sn[2];TC[1]=sn[3];HC[0]=sn[4];HC[1]=sn[5];TI=0;return 0;}
  k32 x=*KP++; kstep(x); NEED(KP<=KPEND&&KR<=KREND&&KB<=KBEND,"end of a section"); okc[op]++; if(mu){ MOK++; for(k32 a=0;a<2;a++){ if(op!=O_RESET){ for(k32 i=sn[a];i<NC[a];i++) chknode(i); for(k32 i=sn[2+a];i<TC[a];i++) chkthm(i);} } } return 1; }
static k32 SZA=3; static k64 val[64];
static k64 dom(k32 t){ ktype*y=KY+t; if(y->op&1) return SZA; if(y->op==4){k64 a=dom(y->a0),b=dom(y->a1),r=1; while(a--){ if(r>(1ull<<62)/b) return ~0ull; r*=b;} return r;} return 2; }
static k64 eqc(k64 n){ k64 r=0; if(n>4) return 0xE0000000ull+n; for(k64 a=n;a--;) r=(r<<n)|(1ull<<a); return r; }
static k64 ev(k32 t){ knode*n=KN+t; switch(PK(n)){ case KNONE: return 1; case KVAR: return val[n->b]; case KCONST: return eqc(dom(KY[KNT[t]].a0));
  case KCOMB:{ k64 a=ev(n->b); k32 f=PA(n); if(PK(KN+f)==KCONST) return 1ull<<a; k64 c=ev(f),b=dom(KNT[t]); while(a--) c/=b; return c%b; }
  default:{ k32 v=KN[PA(n)].b; k64 o=val[v],d=dom(KNT[PA(n)]),b=dom(KNT[n->b]),r=0; for(k64 i=d;i--;){val[v]=i; r=r*b+ev(n->b);} val[v]=o; return r; } } }
static k64 fv(k32 t){ knode*n=KN+t; if(PK(n)==KVAR) return 1ull<<n->b; if(PK(n)==KCOMB) return fv(PA(n))|fv(n->b); if(PK(n)==KABS) return fv(n->b)&~(1ull<<KN[PA(n)].b); return 0; }
static k32 size(k32 t){ knode*n=KN+t; if(PK(n)==KCOMB) return 1+size(PA(n))+size(n->b); if(PK(n)==KABS) return 1+size(n->b); return 1; }
static k64 bitsof(k64 m){ k64 b=0; for(int i=0;i<(int)NV;i++) if(m>>i&1) b|=KN[V[i]].bl; return b; }
static void pn(k32 t){ knode*n=KN+t; if(PK(n)==KVAR) printf("%.*s%u",(int)KM[PA(n)].len,KM[PA(n)].p,KNT[t]); else if(PK(n)==KCONST) printf("="); else if(PK(n)==KCOMB){printf("(");pn(PA(n));printf(" ");pn(n->b);printf(")");} else if(PK(n)==KABS){printf("(\\");pn(PA(n));printf(". ");pn(n->b);printf(")");} else printf("NODE0"); }
static void pt(k32 i){ kthm*t=KT+i; k32 n,one; const k32*e=elems(t->h,&n,&one); for(k32 j=0;j<n;j++){pn(e[j]);printf(" , ");} printf("|- "); pn(t->l); if(t->r){printf(" == ");pn(t->r);} printf("\n"); }
static void die(const char*s,k32 i){ printf("VIOLATION %s (item %u) step kind %u flags %x\n",s,i,w[0]&31,w[1]); printf("words"); for(int j=0;j<nw;j++) printf(" %x",w[j]); printf("\nBV %llx BT %llx AV %llx\n",(unsigned long long)BV,(unsigned long long)BT,(unsigned long long)AV);
  if((w[0]&31)==O_LEM||(w[0]&31)==O_LEMS||(w[0]&31)==O_TINST){printf("lemma: ");pt(w[0]>>5);} if(okt(i)){printf("result: ");pt(i);} fflush(stdout); _Exit(3); }
static void chknode(k32 i){ knode*n=KN+i; if(bitsof(fv(i))&~n->bl) {pn(i);die("filter bit missing",i);} if(i>=NB&&PK(n)>=KCOMB&&(PA(n)<NB||n->b<NB)) die("persistent node",i);
  if(PK(n)==KCOMB&&!isfun(KNT[PA(n)],KNT[n->b],KNT[i])) die("type of comb",i); if(PK(n)==KABS&&!isfun(KNT[i],KNT[PA(n)],KNT[n->b])) die("type of abs",i); }
static void chkthm(k32 i){ kthm*t=KT+i; k32 n,one; const k32*e=elems(t->h,&n,&one); k64 b=0,m=fv(t->l)|(t->r?fv(t->r):0);
  if(i>=TB){ if(t->l<NB||(t->r&&t->r<NB)||(t->h&&!(t->h&ONE)&&t->h<HB)) die("persistent theorem",i); }
  for(k32 j=0;j<n;j++){ k64 f=fv(e[j]); m|=f; b|=bitsof(f); if(KNT[e[j]]) die("hypothesis type",i); if(i>=TB&&e[j]<NB) die("persistent hyp",i); for(k32 k=0;k<j;k++) if(e[j]==e[k]) die("set with doubles",i); }
  if(b&~setbl(t->h)) die("bits of a set",i); if(t->r?KNT[t->l]!=KNT[t->r]:KNT[t->l]!=0) die("type",i);
  if(size(t->l)+(t->r?size(t->r):0)>250) return;
  for(int k=0;k<40;k++){ SZA=1+rnd(3); for(k32 v=0;v<NV;v++) if(m>>v&1){ k64 d=dom(KNT[V[v]]); val[v]=rnd(d>1u<<30?1u<<30:d); }
    int h=1; for(k32 j=0;j<n&&h;j++) h=size(e[j])>250?0:ev(e[j])==1; if(!h) continue; if(t->r?ev(t->l)!=ev(t->r):ev(t->l)!=1) die("FALSE THEOREM",i); } }
/* ---- making things; through the kernel */
#define S(...) do{ k32 a_[]={__VA_ARGS__}; memcpy(w,a_,sizeof a_); nw=sizeof a_/4; nr=nh=0; }while(0)
static k32 area(int ok){ return ok&&!rnd(3); }
static k32 last(k32*C,k32 a){ return C[a]-1; }
static k32 look(k32 a,k32 b){ if(rnd(4)){ for(k32 i=NC[0];i-->1;) if(KN[i].a==a&&KN[i].b==b) return i; for(k32 i=NC[1];i-->BN0[1];) if(KN[i].a==a&&KN[i].b==b) return i; } return 0; }
static k32 mcomb(k32 f,k32 x){ k32 r=look(f|KCOMB<<29,x); if(r) return r; k32 a=area(f>=NB&&x>=NB); S(O_COMB,f,x|a<<31); if(!run()) return 0; chknode(last(NC,a)); return last(NC,a); }
static k32 tfun(k32 a,k32 b){ for(k32 i=0;i<KNTY;i++) if(isfun(i,a,b)) return i; return ~0u; }
static k32 mabs(k32 v,k32 b){ k32 r=look(v|(k32)KABS<<29,b); if(r) return r; k32 ty=tfun(KNT[v],KNT[b]); if(ty==~0u) return 0; k32 a=area(b>=NB); S(O_ABS|v<<5,b|a<<31,ty|(k32)(!rnd(3))<<31); if(!run()) return 0; chknode(last(NC,a)); return last(NC,a); }
static k32 mconst(k32 ty){ for(k32 i=NC[1];i-->NB;) if(PK(KN+i)==KCONST&&KNT[i]==ty&&rnd(5)) return i; k32 a=rnd(2); S(O_CONST|1<<5,ty|a<<31); return run()?last(NC,a):0; }
static int iseqty(k32 t){ ktype*y=KY+t; return y->op==4&&isfun(y->a1,y->a0,0); }
static k32 rvar(k32 ty){ k32 c[64],n=0; for(k32 i=0;i<NV;i++) if(KNT[V[i]]==ty) c[n++]=V[i]; return n?c[rnd(n)]:0; }
static k32 gen(k32 ty,int d){ for(int tr=0;tr<12;tr++){ k32 c=rnd(10); k32 t;
    if(d<=0||c<2){ if((t=rvar(ty))) return t; if(iseqty(ty)&&(t=mconst(ty))) return t; if(d<-3) return 0; }
    if(c<3&&iseqty(ty)) return mconst(ty);
    if(c<6&&KY[ty].op==4){ k32 v=rvar(KY[ty].a0); if(v){ k32 b=gen(KY[ty].a1,d-1); if(b&&(t=mabs(v,b))) return t; } continue; }
    if(!ty&&c<8){ k32 et[4],n=0; for(k32 i=0;i<KNTY;i++) if(iseqty(i)&&n<4) et[n++]=i; k32 e=et[rnd(n)]; k32 l=gen(KY[e].a0,d-1),r=gen(KY[e].a0,d-1),q=mconst(e); if(l&&r&&q&&(t=mcomb(q,l))&&(t=mcomb(t,r))) return t; continue; }
    k32 fs[64],n=0; for(k32 i=0;i<KNTY&&n<64;i++) if(KY[i].op==4&&KY[i].a1==ty) fs[n++]=i; if(!n) continue; k32 f=fs[rnd(n)]; k32 x=gen(f?KY[f].a0:0,d-1),g=gen(f,d-1); if(x&&g&&(t=mcomb(g,x))) return t; }
  return 0; }
/* instance: sub[] over variables; how: 0 right (renames when needed), 1 names as they are, 2 renames at random, sometimes wrongly */
#define F0 0xFFFFFFFFu
#define FF(x) ({k32 r_=(x); r_?r_:F0;})
static k32 sub[64]; static k32 inst(k32 t,int how){ knode*n=KN+t; if(PK(n)==KVAR) return sub[n->b]; if(PK(n)<KCOMB) return t;
  if(PK(n)==KCOMB){ k32 a=inst(PA(n),how); if(a==F0) return F0; k32 b=inst(KN[t].b,how); return b!=F0?FF(mcomb(a,b)):F0; }
  k32 v=PA(n),vi=KN[v].b,o=sub[vi],u=v; k64 m=0,f=fv(t); for(k32 i=0;i<NV;i++) if(f>>i&1) m|=fv(sub[i]);
  if(how==0){ for(int k=0;(k<20)&&(u==0||(m>>KN[u].b&1)||(!k&&!rnd(4)));k++) u=rvar(KNT[v]); if(!u||(m>>KN[u].b&1)) return F0; } else if(how==2&&rnd(2)) u=rvar(KNT[v]);
  sub[vi]=u; k32 b=inst(n->b,how); sub[vi]=o; return b!=F0?FF(mabs(u,b)):F0; }
static k32 rthm(void){ k32 n0=TC[0],n1=TC[1]-TB; if(!(n0+n1)) return ~0u; if(n0&&(rnd(3)||!n1)) return rnd(4)?n0-1-rnd(n0<12?n0:12):rnd(n0); return TB+(rnd(2)?n1-1-rnd(n1<8?n1:8):rnd(n1)); }
static k64 SHP[2][32];
static k32 tterm(k32 i){ kthm*t=KT+i; k32 l=t->l,r=t->r; if(!r) return l; k32 e=tfun(KNT[l],tfun(KNT[l],0)); if(e==~0u) return 0; k32 q=mconst(e),x; return q&&(x=mcomb(q,l))?mcomb(x,r):0; }
static k32 done(k32 ar){ k32 i=last(TC,ar); if(!okt(i)) return ~0u; chkthm(i); return i; }
static k32 asmof(k32 t){ if(t==F0||KNT[t]) return ~0u; k32 a=area(t>=NB); S(O_ASM|t<<5,a<<31); return run()?done(a):~0u; }
static k32 prove(k32 t){ /* some theorem with conclusion t */ k32 l,r; if(t==F0) return ~0u; if(!rnd(12)) return rthm(); if(!rnd(3)) for(k32 k=TC[0];k-->0;){ kthm*y=KT+k; if(y->l==t&&!y->r) return k; }
  if(rnd(2)&&iseq(t,&l,&r)&&l==r){ S(O_REFL|l<<5,0); if(run()) return done(0);} return asmof(t); }
static void plan(k32 p,k32 t){ knode*a=KN+p,*b=KN+t; if(!(a->bl&BV)||PK(a)==KVAR) return; if(PK(a)!=PK(b)||!rnd(3)){ hintp(2+rnd(2)); rf[nr++]=t; return; }
  hintp(!rnd(8)); if(PK(a)==KCOMB) plan(PA(a),PA(b)); plan(a->b,b->b); }
static void hyps(k32 h,k32*e,k32*n){ k32 one; const k32*q=elems(h,n,&one); if(*n>20) *n=0; for(k32 i=0;i<*n;i++) e[i]=q[i]; }
static void lem(void){ k32 x=rthm(); if(x==~0u) return; kthm L=KT[x]; if(size(L.l)+(L.r?size(L.r):0)>120) return; k32 e[20],n; hyps(L.h,e,&n); if(L.h&&!n) return;
  k64 m=fv(L.l)|(L.r?fv(L.r):0); for(k32 i=0;i<n;i++) m|=fv(e[i]); k32 pv[64],np=0; k64 mask=0; for(k32 i=0;i<NV;i++) sub[i]=V[i];
  int inst_=rnd(5)>0; if(inst_) for(k32 i=0;i<NV;i++) if((m>>i&1)?rnd(2):!rnd(12)){ k32 t=rnd(3)?rvar(KNT[V[i]]):gen(KNT[V[i]],2); if(!KNT[V[i]]&&!rnd(12)) t=0; else if(!t||size(t)>12) continue; sub[i]=t; mask|=KN[V[i]].bl; if(rnd(4)) pv[np++]=i; }
  if(inst_&&!rnd(3)) mask|=KN[V[rnd(NV)]].bl;
  k32 gv=0; if(!L.r&&PK(KN+L.l)==KCOMB&&PK(KN+PA(KN+L.l))==KCOMB&&PK(KN+PA(KN+PA(KN+L.l)))==KVAR&&inst_&&np<60&&rnd(5)){ k32 g=PA(KN+PA(KN+L.l)); if(iseqty(KNT[g])&&KNT[KN[L.l].b]==0){ gv=g; k32 i=KN[g].b,q=mconst(KNT[g]); if(!q) return; sub[i]=q; k32 j=0; while(j<np&&pv[j]!=i) j++; if(j==np) pv[np++]=i; mask|=KN[g].bl; } }
  int how=rnd(3); int slow=!rnd(3); k32 prem[20],stay[20],pc[20]; k32 l=L.l,r=L.r,mp=0,my=~0u,mt=0;
  for(k32 i=0;i<n;i++){ stay[i]=rnd(2); k32 t=inst(e[i],stay[i]?how:rnd(3)); if(t==F0) return; pc[i]=t; if(!stay[i]){ prem[i]=prove(t); if(prem[i]==~0u) return; } }
  k32 eq0=0; if(gv){ r=KN[l].b; l=KN[PA(KN+l)].b; } if((r||iseq(l,&l,&r))&&KNT[l]==0&&rnd(2)){ mp=1; eq0=L.r==0; mt=inst(l,rnd(3)); if(mt==F0) return; my=prove(mt); if(my==~0u) return; l=r; r=0; } else {l=L.l;r=L.r;} if(mp&&eq0) okc[30]++;
  k32 l2=l,r2=r; if(mp) iseq(l,&l2,&r2); k32 ar=!rnd(4); k32 q[20];
  if(!slow){ k32 nl=inst(l2,how),nr2=r2?inst(r2,how):0; if(nl==F0||nr2==F0) return; for(k32 i=0;i<n;i++) q[i]=pc[i];
    int hc=!n?0:n>1||!rnd(4)?3:stay[0]?1:2; nw=nr=nh=0; k64 bv=mask; BV=bv; for(k32 i=0;i<np;i++) BV|=KN[V[pv[i]]].bl;
    plan(l2,nl); if(r2) plan(r2,nr2); for(k32 i=0;i<n;i++) if(stay[i]) plan(e[i],q[i]); for(int i=0;i<8;i++) hintp(0);
    w[nw++]=O_LEM|x<<5; w[nw++]=np|(mp|(k32)inst_<<1|hc<<2)<<16|ar<<31; if(inst_){w[nw++]=mask;w[nw++]=mask>>32;for(k32 i=0;i<np;i++){w[nw++]=V[pv[i]];w[nw++]=sub[pv[i]];}}
    if(hc>1) for(k32 i=0;i<n;i++) w[nw++]=stay[i]?~0u:prem[i]; if(mp) w[nw++]=my; if(run()){ done(ar); SHP[eq0&&mp][w[1]>>16&31]++; }
  } else { k32 nl=inst(l2,how),nr2=r2?inst(r2,how):0; if(nl==F0||nr2==F0) return; k32 pt_[20]; for(k32 i=0;i<n;i++) if(!stay[i]&&KT[prem[i]].r){ pt_[i]=tterm(prem[i]); if(!pt_[i]) return; }
    k32 mtt=0,wh=0; if(mp&&KT[my].r){ mtt=tterm(my); if(!mtt) return; } if(eq0&&mp){ wh=inst(L.l,how); if(wh==F0) return; if(!mtt) mtt=KT[my].l; }
    nw=nr=nh=0; w[nw++]=O_LEMS|x<<5; w[nw++]=np|mp<<29|ar<<31; for(k32 i=0;i<np;i++){w[nw++]=V[pv[i]];w[nw++]=sub[pv[i]];}
    for(k32 i=0;i<n;i++) if(stay[i]) w[nw++]=pc[i]|1u<<31; else { w[nw++]=prem[i]; if(KT[prem[i]].r) w[nw++]=pt_[i]; }
    if(mp){ w[nw++]=my; if(eq0){ w[nw++]=wh; w[nw++]=mtt; } else if(mtt) w[nw++]=mtt; } if(!(eq0&&mp)){ w[nw++]=nl; if(r2) w[nw++]=nr2; } if(run()){ done(ar); SHP[eq0&&mp][16+mp]++; } } }
static k32 dummy_,TA,TTO,thow; static k32 tyi(k32 t){ if(t==TA) return TTO; ktype*y=KY+t; if(y->op!=4) return t; k32 a=tyi(y->a0),b=tyi(y->a1); return a==~0u||b==~0u?~0u:tfun(a,b); }
static k32 ven[64]; static k32 tin(k32 t){ knode*n=KN+t; k32 ty; if(PK(n)==KVAR){ if(ven[n->b]) return ven[n->b]; ty=tyi(KNT[t]); if(ty==~0u) return F0; for(k32 i=0;i<NV;i++) if(KNT[V[i]]==ty&&PA(KN+V[i])==PA(n)) return V[i]; return F0; }
  if(PK(n)==KCONST){ ty=tyi(KNT[t]); return ty==~0u||!iseqty(ty)?F0:ty==KNT[t]&&rnd(4)?t:mconst(ty); } if(PK(n)<KCOMB) return t; if(PK(n)==KCOMB){ k32 a=tin(PA(n)); if(a==F0) return F0; k32 b=tin(KN[t].b); return b!=F0?FF(mcomb(a,b)):F0; }
  k32 v=PA(n),o=ven[KN[v].b]; ven[KN[v].b]=0; k32 u=tin(v); if(u==F0){ven[KN[v].b]=o;return F0;} if(thow&&rnd(2)) u=rvar(KNT[u]); ven[KN[v].b]=u; k32 b=tin(n->b); ven[KN[v].b]=o; return b!=F0?FF(mabs(u,b)):F0; }
static void tinst(void){ k32 x=rthm(); if(x==~0u) return; kthm L=KT[x]; if(size(L.l)+(L.r?size(L.r):0)>120) return; k32 e[20],n,q[20]; hyps(L.h,e,&n); if(L.h&&!n) return; for(TA=0;TA<KNTY&&!(KY[TA].op&1);TA++); TTO=rnd(3)?0:tfun(0,0); if(!rnd(8)) TTO=TA;
  thow=rnd(2); for(k32 i=0;i<n;i++) if((q[i]=tin(e[i]))==F0) return; k32 l=tin(L.l); k32 o_=TTO; if(!rnd(8)) TTO=rnd(2)?0:tfun(0,0); k32 r=L.r?tin(L.r):0; if(rnd(2)) TTO=o_; if(l==F0||r==F0) return; nw=nr=nh=0; k32 ar=!rnd(4); w[nw++]=O_TINST|x<<5; if(rnd(10)){ w[nw++]=1|ar<<31; w[nw++]=TA; w[nw++]=rnd(6)?TTO:rnd(2)?0:rnd(KNTY); } else w[nw++]=ar<<31; for(k32 i=0;i<n;i++) w[nw++]=q[i]; w[nw++]=l; if(L.r) w[nw++]=r; if(run()) done(ar); }
static void step(void){ k32 c=rnd(20),t,a,b; if(c<2){ t=gen(rnd(2)?0:KNT[V[rnd(NV)]],3); if(!t||size(t)>40) return; a=area(t>=NB); S(O_REFL|t<<5,a<<31); if(run()) done(a); }
  else if(c<4){ t=gen(0,3); if(t&&size(t)<40) asmof(t); if(!rnd(4)){ k32 g=rvar(KNT[mconst(tfun(0,tfun(0,0)))]),a1=gen(0,1),b1=gen(0,1),z; if(g&&a1&&b1&&(z=mcomb(g,a1))&&(z=mcomb(z,b1))&&size(z)<30) asmof(z); } if(!rnd(20)){ asmof(0); S(O_REFL,0); if(run()) done(0);} }
  else if(c<5){ k32 v=V[rnd(9)]; t=gen(rnd(2)?0:KNT[V[rnd(NV)]],2); if(!t||!(t=mabs(v,t))||!(t=mcomb(t,v))) return; a=area(t>=NB); S(O_BETA|t<<5,a<<31); if(run()) done(a); }
  else if(c<7){ a=rthm(); b=rthm(); if(a==~0u||!KT[a].r) return; for(int i=0;i<30&&(b==~0u||!KT[b].r||!(KY[KNT[KT[a].l]].op==4&&KY[KNT[KT[a].l]].a0==KNT[KT[b].l]));i++) b=rthm(); if(size(KT[a].l)+size(KT[a].r)>80||size(KT[b].l)+size(KT[b].r)>80) return; k32 ar=!rnd(4); S(O_EQ|a<<5,b|ar<<31); hintp(ar);hintp(ar); if(run()) done(ar); }
  else if(c<9){ a=rthm(); if(a==~0u||!KT[a].r) return; k32 v=V[rnd(NV)],ty=tfun(KNT[v],KNT[KT[a].l]); if(ty==~0u) return; k32 ar=!rnd(4); S(O_FUN|a<<5,v|ar<<31,ty|(k32)rnd(2)<<31); hintp(ar);hintp(ar); if(run()) done(ar); }
  else if(c<11){ a=rthm(); if(a==~0u||!KT[a].r) return; for(int i=0;i<60;i++){ b=rthm(); if(KT[b].r&&KNT[KT[b].l]==KNT[KT[a].r]&&(KT[b].l==KT[a].r||i>40)) break; } k32 ar=!rnd(4); S(O_TRANS|a<<5,b|ar<<31); if(run()) done(ar); }
  else if(c<14){ a=rthm(); b=rthm(); if(a==~0u) return; k32 p=tterm(a),q=b==F0?0:tterm(b); if(b==F0||!p&&(KT[a].l||KT[a].r)||!q&&(KT[b].l||KT[b].r)||size(p)+size(q)>100) return; k32 ar=!rnd(4); S(O_DED|a<<5,b|ar<<31,p,q|(k32)rnd(2)<<31); if(run()) done(ar); }
  else if(c<18) lem(); else tinst(); }
int main(int argc,char**argv){ int fd=open(argv[1],O_RDONLY); struct stat st; fstat(fd,&st); k8*f=mmap(0,st.st_size,PROT_READ,MAP_PRIVATE,fd,0); rs=strtoull(argv[2],0,0)*0x9E3779B97F4A7C15ull+1; k64 N=strtoull(argv[3],0,0);
  if(setjmp(JB)){printf("load: %s\n",MSG);return 1;} kload(f,st.st_size); k32 x=*KP++; kstep(x); NV=KNV; for(k32 i=0;i<NV;i++) V[i]=NB+i; BN0[1]=NC[1]; k32 i1=NC[1];
  for(k64 i=0;i<N;i++){ step(); if(!rnd(150)||NC[0]>4000){ S(O_RESET); RAW=1; run(); RAW=0; } if(NC[1]>i1+3000||TC[1]>TB+2000){ S(O_RESET); RAW=1; run(); RAW=0; NC[1]=i1; TC[1]=TB; HC[1]=HB; } if(!(i%5000)) {/* nodes at random */ for(k32 j=NC[1];j-->i1;) chknode(j);} if(HC[1]>HB+1000000||KST>4000000000u) break; }
  for(int i=0;i<20;i++) if(cnt[i]) printf("%d:%llu/%llu ",i,(unsigned long long)okc[i],(unsigned long long)cnt[i]); printf("\n"); for(int j=0;j<2;j++){ printf("shapes:"); for(int i=0;i<18;i++) printf(" %llu",(unsigned long long)SHP[j][i]); printf("\n"); } printf("mutated %llu accepted %llu\n",(unsigned long long)MUT,(unsigned long long)MOK); return 0; }
