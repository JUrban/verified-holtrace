/* How much work would the larger steps be? */
#include "plan.h"
static const u8*F; static u64 SZ;
#include <signal.h>
static u32 CUR,WH; static u32 W[1<<20]; static u32 NW; static u32*NHE; static u64 NNHE; static void onalarm(int x){ fprintf(stderr,"step %u %c where %u aeqvisit %llu np %u NW %u NNHE %llu true %u L %u\n",CUR,I[CUR].tag,WH,(unsigned long long)S.aeqvisit,NP,NW,(unsigned long long)NNHE,HS[I[CUR].t.h].len,I[CUR].tag==76?LE[CUR].L:0); alarm(5); }
static u8*EX; typedef struct { u32 n,off; } hy; static hy*NH; 
static u64 C_steps[256],C_exp,C_expl_pairs,C_match,C_mvis,C_bvis,C_new,C_old,C_oldvis,C_hyp,C_keep,C_prem,C_drop,C_bind,C_memo,C_npreds[20],C_nhyps[20],C_open,C_closed,C_leafcmp,C_merge,C_subset;
static void need(u32 t){ if(EX[t]) return; EX[t]=1; u32 k=kind(t); if(k==COMB||k==ABS){ need(ND[t].a); need(ND[t].b); } C_exp++; }
static u32 *BND,*M1,*M2,*M3; static u32 BST; static u64 MV;
#define ONCE(M) if(M[p]==BST) return; M[p]=BST
static void match(u32 p){ for(;;){ C_mvis++; ONCE(M1); node*n=ND+p; if(!(n->bl&MV)){ C_leafcmp++; return; } u32 k=(n->t>>KSH)&7; if(k==VAR){ if(BND[p]!=BST){ BND[p]=BST; C_bind++; } return; } if(k==COMB){ match(n->a); p=n->b; continue; } p=n->b; } }
static void oldwalk(u32 p){ for(;;){ C_oldvis++; ONCE(M2); node*n=ND+p; if(!(n->bl&MV)) return; u32 k=(n->t>>KSH)&7; if(k==VAR) return; if(k==COMB) oldwalk(n->a); p=n->b; } }
static void build(u32 p,u32 t){ for(;;){ C_bvis++; ONCE(M3); node*n=ND+p; if(!(n->bl&MV)) return; u32 k=(n->t>>KSH)&7; if(k==VAR) return; if(EX[t]){ C_old++; oldwalk(p); return; } EX[t]=1; C_new++; if(k!=kind(t)) fail("build"); if(k==COMB) build(n->a,ND[t].a); p=n->b; t=ND[t].b; } }
static void sethy(u32 i,u32*v,u32 n){ NH[i]=(hy){n,NNHE}; memcpy(NHE+NNHE,v,4*n); NNHE+=n; }
static void addh(u32 t){ for(u32 i=0;i<NW;i++) if(W[i]==t) return; W[NW++]=t; }
static void addset(u32 y){ for(u32 i=0;i<NH[y].n;i++) addh(NHE[NH[y].off+i]); }
static void needvars(u32 p,u32*out,u32*n){ node*x=ND+p; if(!x->bl) return; u32 k=(x->t>>KSH)&7; if(k==VAR){ if(BND[p]!=BST){ BND[p]=BST; out[(*n)++]=p; } return; } if(k==CONST) return; if(x->st==SV+1) return; x->st=SV+1; needvars(x->a,out,n); needvars(x->b,out,n); }
static void go(void){ hc_init(); plan_alloc(); hc_run(F,SZ); fprintf(stderr,"read\n"); plan(); fprintf(stderr,"planned\n");
  printf("cuts %llu (useless %llu, up to alpha %llu)  merged %llu  not merged %llu  mp %llu\n",(unsigned long long)PS.cut,(unsigned long long)PS.alias,(unsigned long long)PS.cutaeq,(unsigned long long)PS.merge,(unsigned long long)PS.split,(unsigned long long)PS.mp);
  EX=area(1ull<<32,0); BND=area(1ull<<30,0); M1=area(1ull<<30,0); M2=area(1ull<<30,0); M3=area(1ull<<30,0); NH=area(sizeof(hy)*(u64)NTH+64,0); NHE=area(1ull<<34,0);
  for(u32 i=0;i<NTH;i++){ inf*s=I+i; if(s->dead) continue; CUR=i; WH=0; C_steps[s->tag]++; NW=0;
    switch(s->tag){
    case 'R': case 'B': case 'X': case 'C': case 'A': case 'D': need(s->arg); sethy(i,0,0); break;
    case 'U': need(s->arg); addh(s->arg); sethy(i,W,1); break;
    case 'F': need(s->arg); if(!EX[s->t.l]) EX[s->t.l]=1,C_new++; if(!EX[s->t.r]) EX[s->t.r]=1,C_new++; addset(s->p); sethy(i,W,NW); break;
    case 'E': if(!EX[s->t.l]) EX[s->t.l]=1,C_new++; if(!EX[s->t.r]) EX[s->t.r]=1,C_new++; /* fall through */
    case 'V': case 'P': addset(s->p); { u32 n=NW; addset(s->q); if(n&&NH[s->q].n){ if(NW==n) C_subset++; else if(NW==NH[s->q].n) C_subset++; else C_merge++; } } sethy(i,W,NW); break;
    case 'Z': { u32 p=s->t.l,q=s->t.r; u64 e=C_exp; need(p); need(q); C_exp=e; for(u32 k=0;k<NH[s->p].n;k++){ u32 t=NHE[NH[s->p].off+k]; if(!aeq(t,q)) addh(t); } for(u32 k=0;k<NH[s->q].n;k++){ u32 t=NHE[NH[s->q].off+k]; if(!aeq(t,p)) addh(t); } sethy(i,W,NW); break; }
    case 'T': { SY=++STAMP; for(u32 k=0;k<s->np;k++){ type*y=TY+POOL[s->po+2*k]; if(y->st!=SY){ y->st=SY; y->m=POOL[s->po+2*k+1]; } } SI=++STAMP; u64 e=C_exp; need(s->t.l); if(s->t.r) need(s->t.r); for(u32 k=0;k<NH[s->p].n;k++){ u32 t=inst(NHE[NH[s->p].off+k]); need(t); addh(t); } C_new+=C_exp-e; C_exp=e; sethy(i,W,NW); break; }
    case 'L': { lem*l=LE+i; static u32 vv[1<<16],ww[1<<16]; for(u32 k=0;k<l->np;k++){ ww[k]=POOL[l->po+2*k]; vv[k]=POOL[l->po+2*k+1]; } VAL=vv; VARS=ww; NP=l->np; setpairs(); u32 sv=SV; u64 bv=BV; u32 hn=NH[l->L].n,*hh=NHE+NH[l->L].off; u32 hs[hn+1],as[hn+1]; for(u32 j=0;j<hn;j++){ hs[j]=vs(hh[j]); as[j]=NONE; }
        u32 np=0; for(u32 e=l->first;e;e=PR[e].next){ int hit=0; for(u32 j=0;j<hn;j++) if(as[j]==NONE&&(hs[j]==PR[e].form||aeq(hs[j],PR[e].form))){ as[j]=PR[e].y; hit=1; C_prem++; np++; } if(!hit) C_drop++; }
        C_npreds[np>19?19:np]++; C_nhyps[hn>19?19:hn]++;
        /* open: bind variables while matching */
        int open=l->np&&(np||l->mp!=NONE); WH=1; MV=open?~0ull:bv; if(open) C_open++; else C_closed++; BST++;
        thm*L=&I[l->L].t; for(u32 j=0;j<hn;j++) if(as[j]!=NONE){ match(hh[j]); addset(as[j]); C_match++; }
        u32 cl=L->l,cr=L->r; if(l->mp!=NONE){ match(cl); addset(l->mp); C_match++; norm(cr,&cl,&cr); }
        WH=2;
        if(!open) C_expl_pairs+=l->np; for(u32 k=0;k<l->np;k++) if(!open) need(vv[k]);
        STAMP++; if(open){ static u32 out[1<<16]; u32 n=0; needvars(cl,out,&n); if(cr) needvars(cr,out,&n); for(u32 j=0;j<hn;j++) if(as[j]==NONE) needvars(hh[j],out,&n); for(u32 k=0;k<n;k++) for(u32 m=0;m<l->np;m++) if(ww[m]==out[k]&&vv[m]!=out[k]){ C_expl_pairs++; need(vv[m]); break; } }
        WH=3; u32 tl=s->t.l,tr=s->t.r; if(!cr&&tr){ tl=termof(tl,tr); tr=0; } build(cl,tl); if(cr) build(cr,tr);
        for(u32 j=0;j<hn;j++) if(as[j]==NONE){ C_keep++; if(MV) build(hh[j],hs[j]); addh(hs[j]); } sethy(i,W,NW); (void)sv; break; }
    default: fail("step"); }
#ifdef DEBUG
    { static int bad; u32 tn=HS[s->t.h].len; int df=NH[i].n!=tn; for(u32 k=0;k<NH[i].n;k++) df|=!inset(s->t.h,NHE[NH[i].off+k]); if(df&&bad++<8){ printf("step %u %c: %u hypotheses, true %u; p %u (%u/%u) q %u (%u/%u)",i,s->tag,NH[i].n,tn,s->p,NH[s->p].n,HS[I[s->p].t.h].len,s->q,NH[s->q].n,HS[I[s->q].t.h].len); if(s->tag=='L'){ lem*l=LE+i; printf(" L %u (%u/%u) np %u mp %d:",l->L,NH[l->L].n,HS[I[l->L].t.h].len,l->np,(int)l->mp); for(u32 e=l->first;e;e=PR[e].next) printf(" [%u %u (%u/%u)]",PR[e].form,PR[e].y,NH[PR[e].y].n,HS[I[PR[e].y].t.h].len); } printf(" mine:"); for(u32 k=0;k<NH[i].n;k++) printf(" %u",NHE[NH[i].off+k]); printf(" true:"); for(u32 k=0;k<tn;k++) printf(" %u",HEL[HS[s->t.h].off+k]); printf("\n"); } }
#endif
  }
  u64 tot=0; for(int c=0;c<256;c++) if(C_steps[c]){ printf("%c %llu  ",c,(unsigned long long)C_steps[c]); tot+=C_steps[c]; } printf("\nsteps %llu\n",(unsigned long long)tot);
#define PV(x) printf("%-14s %11llu %6.2f\n",#x+2,(unsigned long long)x,(double)x/tot)
  PV(C_exp);PV(C_expl_pairs);PV(C_open);PV(C_closed);PV(C_match);PV(C_mvis);PV(C_leafcmp);PV(C_bind);PV(C_bvis);PV(C_new);PV(C_old);PV(C_oldvis);PV(C_keep);PV(C_prem);PV(C_drop);PV(C_merge);PV(C_subset);
  printf("premises per lemma:"); for(int i=0;i<20;i++) printf(" %llu",(unsigned long long)C_npreds[i]); printf("\nhypotheses per lemma:"); for(int i=0;i<20;i++) printf(" %llu",(unsigned long long)C_nhyps[i]); printf("\n"); fflush(stdout); _exit(0); }
int main(int argc,char**argv){ F=readfile(argv[1],&SZ); signal(SIGALRM,onalarm); alarm(15); onstack(go); (void)argc; }
