/* A file with 2^32-1 words of steps and of prefetch lists (48 GB, never stored: pread is replaced), through the real
 * kload() and krun().  RESET steps, and at the end: REFL and END.   big [BAD]   BAD 1: END before the last RESET,
 * 2: a REFL in place of END, whose argument is behind the end, 3: the file is 8 bytes shorter when its end is read */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>
static uint64_t SIZE,S0,S1,PF0; static int BAD; static uint8_t HEAD[4096]; static uint64_t calls,next_[2];
static long vread(int fd,void*p,uint64_t n,uint64_t off);
#define pread vread
#include "kern.h"
#undef pread
#define ALL 0xffffffffull
static long vread(int fd,void*p,uint64_t n,uint64_t off){ calls++; if(off>=SIZE) return 0; if(n>SIZE-off) n=SIZE-off; if(BAD==3&&off+n>S1-8&&off<S1) { if(off>=S1-8) return 0; n=S1-8-off; }
  if(off<S0){ if(n>S0-off) n=S0-off; memcpy(p,HEAD+off,n); return n; }
  int a=off>=PF0; if(off!=(a?next_[1]:next_[0])&&(off>=PF0||off<S1)) { puts("read twice or out of order"); _exit(5); } if(a) next_[1]=off+n; else next_[0]=off+n;
  if(off>=PF0){ memset(p,0,n); return n; }
  k32*w=p; k64 i=(off-S0)/4; if(off&3||n&3) abort(); for(k64 j=0;j<n/4;j++,i++){ k32 x=O_RESET; if(i==0) x=O_VARS|1<<5; else if(BAD!=1&&i>=ALL-3) x=i==ALL-3?O_REFL|NB<<5:i==ALL-2?0:BAD==2?O_REFL|NB<<5:O_END; else if(BAD==1&&i>=ALL-4) x=i==ALL-4?O_REFL|NB<<5:i==ALL-3?0:i==ALL-2?O_END:O_RESET; w[j]=x; } return n; }
int main(int c,char**v){ BAD=c>1?atoi(v[1]):0; k32*h=(k32*)HEAD; static const char*nm[]={"bool","=","fun","ind","@","A","p"}; static const k32 ar[]={1,0,3,1,0,0,0}; 
  k64 m=KMAGIC; memcpy(h,&m,8);
  /* types in order: bool; A; A>bool; A>A>bool; (A>bool)>A */ k32 T[]={0, 11, 4,1,0, 4,1,2, 4,2,1}; h[2]=7;h[3]=5;h[4]=1;h[5]=ALL;h[6]=0;h[7]=0;h[9]=11;h[10]=3;h[11]=4;h[12]=ALL;
  k32*q=h+16; k32 sl=0; for(int i=0;i<7;i++){*q++=strlen(nm[i]);*q++=ar[i];*q++=0;sl+=strlen(nm[i]);} q++; h[8]=sl; memcpy(q,T,44); q+=12; *q++=6;*q++=0;*q++=3; q++; k8*s=(k8*)q; for(int i=0;i<7;i++){memcpy(s,nm[i],strlen(nm[i])); s+=strlen(nm[i]);}
  S0=((k8*)q-HEAD)+((sl+7)&~7u); S1=S0+8*((ALL+1)>>1); PF0=S1; SIZE=PF0+8*((ALL+1)>>1); next_[0]=S0; next_[1]=PF0;
  kload(0,SIZE); krun(); kthm*t=KT+KFINAL; printf("accepted after %llu reads, theorem %u: %u = %u (the variable is %u), rest %llu, window at most %llu words\n",(unsigned long long)calls,KFINAL,t->l,t->r,NB,(unsigned long long)WP.left,(unsigned long long)(KPEND-WP.buf)); return 0; }
