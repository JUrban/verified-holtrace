/* Checker for HOLTrace 1 files without claims, design of holtrace-fastcheck in C.
 * NOT verified.  cc -O3 -march=native -o hc hc.c     usage: hc FILE */
#ifdef LOG
#define STATS
#include <stdint.h>
#include <stdio.h>
static FILE*LOGF; typedef struct { uint8_t tag; uint8_t nh; uint16_t np; uint32_t p,q,comb,hit,created,visit,aeqv; } rec;
static void logrec(uint8_t,uint32_t,uint32_t);
#define ON_INF(t,p,q) logrec(t,p,q)
#endif
#include "hcrun.h"
#ifdef LOG
static void logrec(u8 t,u32 p,u32 q){ static u64 c,h,n,v,a; rec r={t,HS[TH[NTH-1].h].len>255?255:HS[TH[NTH-1].h].len,t=='S'?NP:0,p,q,S.comb-c,S.hit-h,S.created-n,S.visit-v,S.aeqvisit-a}; c=S.comb;h=S.hit;n=S.created;v=S.visit;a=S.aeqvisit; fwrite(&r,sizeof r,1,LOGF); }
#endif
static const u8*F; static u64 SZ;
static void go(void){ hc_init(); hc_run(F,SZ); }
int main(int argc,char**argv){ if(argc<2) return 2; F=readfile(argv[1],&SZ);
#ifdef LOG
  LOGF=fopen(argv[2],"wb");
#endif
  onstack(go);
  printf("valid: %u theorems, %u inferences, %u axioms, %u definitions, %u types; %u nodes %u types %u sets %u elements\n",NLB,NTH,NAX,NCD,NTD,NN,NTY,NHS,NHEL);
#ifdef STATS
  u64*s=(u64*)&S; const char*nm[]={"comb","hit","created","visit","walkabs","aeq","aeqvisit","uni","unimerge","rem","gen","other","othervisit","freev","inst"}; for(u32 i=0;i<sizeof S/8;i++) printf("%-10s %12llu %7.2f\n",nm[i],(unsigned long long)s[i],(double)s[i]/NTH);
#endif
#ifdef LOG
  fclose(LOGF);
#endif
  fflush(stdout); _exit(0); }
