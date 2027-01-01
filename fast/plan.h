/* From a HOLTrace 1 file to a list of larger steps. Not trusted.
 *
 * I[i] are the inferences of the file with their results (terms of hc.h).
 * After plan(), step i is dead, an ordinary step, or a use of a lemma (tag L):
 *   take theorem L, instantiate it with the pairs, discharge hypotheses with
 *   the premises, and if mp is set use its conclusion a = b on a theorem a. */
#ifndef PLAN_H
#define PLAN_H
#include <stdint.h>
#define ON_INF(c,x,y) record(c,x,y,a)
static void record(uint8_t c,uint32_t x,uint32_t y,uint32_t a);
#include "hcrun.h"
#define NONE 0xffffffffu
typedef struct { u8 tag,dead,z1,z2; u32 p,q,arg,po,np; thm t; } inf;
static inf*I; static u32*POOL; static u64 NPOOL;
typedef struct { u32 form,y,next; } prem; static prem*PR; static u32 NPR=1;
typedef struct { u32 L,po,np,first,last,mp; } lem; static lem*LE;   /* by step */
static u32*USES;
static void record(u8 c,u32 x,u32 y,u32 a){ inf*i=I+NTH-1; u32 none=c=='S'||c=='T'||c=='E'||c=='V'||c=='P'||c=='Z'; *i=(inf){.tag=c,.p=x,.q=y,.arg=none?0:a,.po=NPOOL,.t=TH[NTH-1]};
  if(c=='S'){ i->np=NP; for(u32 k=0;k<NP;k++){ POOL[NPOOL++]=VARS[k]; POOL[NPOOL++]=VAL[k]; } }
  if(c=='T'){ i->np=NTP; for(u32 k=0;k<NTP;k++){ POOL[NPOOL++]=TPA[k]; POOL[NPOOL++]=TPB[k]; } } }
static int isone(u8 c){ return c=='F'||c=='S'||c=='T'||c=='A'; }
static int istwo(u8 c){ return c=='E'||c=='V'||c=='P'||c=='Z'; }
/* DEDUCT removes hypotheses that are the same up to bound names, so look for those too */
static int inset(u32 h,u32 t){ if(ND[t].bl&~HS[h].bl) return 0; u32*e=HEL+HS[h].off,n=HS[h].len; for(u32 k=0;k<n;k++) if(e[k]==t) return 1;
  if(ND[t].t&F_ABS<<KSH) for(u32 k=0;k<n;k++) if((ND[e[k]].t&F_ABS<<KSH)&&aeq(e[k],t)) return 1; return 0; }
static struct { u64 cut,alias,merge,mp,split,cutaeq; } PS;
static void plan(void){
  USES=area(4ull*NTH+64,0); LE=area(sizeof(lem)*(u64)NTH+64,0); PR=area(sizeof(prem)*(u64)NTH*2+64,0);
  for(u32 i=0;i<NTH;i++){ if(isone(I[i].tag)||istwo(I[i].tag)) USES[I[i].p]++; if(istwo(I[i].tag)) USES[I[i].q]++; }
  USES[LB[NLB-1].th]+=2;                                /* only the last name matters */
  for(u32 i=0;i<NTH;i++) if(I[i].tag=='P'){ u32 x=I[i].p,y=I[i].q; if(I[x].tag=='Z'&&USES[x]==1){ u32 a=I[x].p,b=I[x].q; thm*A=&I[a].t,*Y=&I[y].t;
      if(A->l==Y->l&&A->r==Y->r){ PS.cut++; I[i].tag='K'; I[i].q=b; I[i].p=y; I[i].arg=I[x].t.l; I[x].dead=1; USES[x]=0; USES[a]--; } else PS.cutaeq++; } }
  /* unused after that */
  for(u32 i=NTH;i--;) if(!USES[i]&&!I[i].dead){ I[i].dead=1; u8 c=I[i].tag; if(c=='C'||c=='X'||c=='A'||c=='D'){ I[i].dead=0; continue; } if(isone(c)||istwo(c)||c=='K') USES[I[i].p]--; if(istwo(c)||c=='K') USES[I[i].q]--; }
  for(u32 i=0;i<NTH;i++){ inf*s=I+i; if(s->dead) continue;
    if(s->tag=='S'){ LE[i]=(lem){s->p,s->po,s->np,0,0,NONE}; s->tag='L'; }
    else if(s->tag=='K'){ u32 y=s->p,b=s->q,f=s->arg; if(!inset(I[b].t.h,f)){ PS.alias++; }
      int ok=USES[b]==1&&I[b].tag=='L'; if(ok){ for(u32 e=LE[b].first;e;e=PR[e].next) if(inset(I[PR[e].y].t.h,f)) ok=0; if(LE[b].mp!=NONE&&inset(I[LE[b].mp].t.h,f)) ok=0; if(!ok) PS.split++; }
      lem n; if(ok){ n=LE[b]; I[b].dead=1; PS.merge++; } else n=(lem){b,0,0,0,0,NONE};
      u32 e=NPR++; PR[e]=(prem){f,y,0}; if(n.last) PR[n.last].next=e; else n.first=e; n.last=e; LE[i]=n; s->tag='L'; }
    else if(s->tag=='P'){ u32 x=s->p; if(USES[x]==1&&I[x].tag=='L'&&LE[x].mp==NONE){ lem n=LE[x]; n.mp=s->q; I[x].dead=1; LE[i]=n; s->tag='L'; PS.mp++; } } } }
static void plan_alloc(void){ I=area(sizeof(inf)*(1ull<<26),0); POOL=area(4ull<<30,0); }
#endif
