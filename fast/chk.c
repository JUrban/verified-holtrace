/* Checker for binary proofs of large steps. NOT verified.   usage: chk [-h] FILE */
#include "kern.h"
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
static const k8*F; static k64 SZ;
static void pr(k32 t){ knode*n=KN+t; if(n->k==KCOMB){ printf("("); pr(n->a); printf(" "); pr(n->b); printf(")"); } else if(n->k==KABS){ printf("(\\%.*s. ",(int)KM[KN[n->a].a].len,KM[KN[n->a].a].p); pr(n->b); printf(")"); } else printf("%.*s",(int)KM[n->a].len,KM[n->a].p); }
static void go(void){ kload(F,SZ); krun(); kthm*t=KT+KFINAL; k32 n,one; elems(t->h,&n,&one); printf("unverified checker, accepted: %u axioms, %u definitions, %u type definitions, %u hypotheses\n",KNAX,KNDEF,KTD,n); pr(t->l); if(t->r){ printf(" = "); pr(t->r); } printf("\n");
  if(getenv("KINFO")){ printf("persistent: %u nodes %u theorems %u set words; %u variables %u types\n",NC[1]-NB,TC[1]-TB,HC[1]-HB,KNV,KNTY); } fflush(stdout); _exit(0); }
static void onstack(void(*f)(void)){ k8*s=mmap(0,1ull<<30,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE|MAP_STACK,-1,0); NEED(s!=MAP_FAILED,"stack"); k8*top=s+(1ull<<30)-64;
  __asm__ volatile("movq %%rsp,%%rbx; movq %0,%%rsp; call *%1; movq %%rbx,%%rsp"::"r"(top),"r"(f):"rbx","rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11","memory","cc"); }
int main(int argc,char**argv){ int i=1; if(i<argc&&!strcmp(argv[i],"-h")){ khuge=1; i++; } if(i>=argc) return 2; int fd=open(argv[i],O_RDONLY); struct stat st; if(fd<0||fstat(fd,&st)||st.st_size<64) return 2; SZ=st.st_size; F=mmap(0,SZ,PROT_READ,MAP_PRIVATE|MAP_POPULATE,fd,0); if(F==MAP_FAILED) return 2; onstack(go); return 1; }
