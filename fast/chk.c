/* Checker for binary proofs of large steps. NOT verified.
 * usage: chk [-h] [-g GOALS] FILE      -h: huge pages, -g: check the statement */
#include "goal.h"
#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#include <ucontext.h>
static const k8 *F, *G;
static k64 SZ, GZ;
static void pr(k32 t) {
  knode *n = KN + t;
  if (PK(n) == KCOMB) {
    printf("(");
    pr(PA(n));
    printf(" ");
    pr(n->b);
    printf(")");
  } else if (PK(n) == KABS) {
    printf("(\\%.*s. ", (int)KM[NA(PA(n))].len, KM[NA(PA(n))].p);
    pr(n->b);
    printf(")");
  } else printf("%.*s", (int)KM[PA(n)].len, KM[PA(n)].p);
}
static void go(void) {
  kload(F, SZ);
  krun();
  if (G) {
    goals(G, GZ);
    axioms();
    printf("the statement, its definitions and the axioms are those of the goals file\n");
  }
  kthm *t = KT + KFINAL;
  k32 n, one;
  elems(t->h, &n, &one);
  printf("unverified checker, accepted: %u axioms, %u definitions, %u type definitions, %u "
         "hypotheses\n",
         KNAX, KNDEF, KTD, n);
  pr(t->l);
  if (t->r) {
    printf(" = ");
    pr(t->r);
  }
  printf("\n");
  if (getenv("KINFO")) {
    printf("persistent: %u nodes %u theorems %u set words; %u variables %u types\n", NC[1] - NB,
           TC[1] - TB, HC[1] - HB, KNV, KNTY);
  }
#ifdef KTIME
  static const char *on[] = {"comb",    "abs",      "const",    "lemma",  "lemma-slow",
                             "mkcomb",  "abs-rule", "trans",    "deduct", "refl",
                             "assume",  "beta",     "insttype", "axiom",  "def",
                             "typedef", "typedef2", "reset",    "vars",   "end"};
  k64 T = 0;
  for (int i = 0; i < 64; i++) T += KCY[i];
  for (int i = 0; i < 64; i++)
    if (KCN[i]) {
      if (i < 20) printf("%-24s", on[i]);
      else
        printf("lemma %-10s%s%s ",
               (const char *[]){"", "keeps 1", "premise 1", "many"}[(i - 32) >> 2],
               (i & 1) ? " mp" : "   ", (i & 2) ? " inst" : "     ");
      printf(" %9llu %7.1f cycles each %5.1f%%\n", (unsigned long long)KCN[i],
             (double)KCY[i] / KCN[i], 100.0 * KCY[i] / T);
    }
  printf("total %.2f G\n", T / 1e9);
#endif
  fflush(stdout);
  _exit(0);
}
/* the recursion gets a stack of 1 GB; go() ends the program */
#ifndef STACKSZ
#define STACKSZ (1ull << 30)
#endif
#define GUARD (1u << 20) /* no access: a deeper recursion ends the program, no data is overwritten */
static void onstack(void (*f)(void)) {
  static ucontext_t c;
  k8 *s = mmap(0, STACKSZ, PROT_READ | PROT_WRITE,
               MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_STACK, -1, 0);
  NEED(s != MAP_FAILED && !mprotect(s, GUARD, PROT_NONE) && !getcontext(&c), "stack");
  c.uc_stack.ss_sp = s;
  c.uc_stack.ss_size = STACKSZ;
  c.uc_link = 0;
  makecontext(&c, f, 0);
  setcontext(&c);
  kfail("stack");
}
#ifdef PATCH
/* for the tests: PATCH=index:word,... changes words of the file in memory */
static void patch(k8 *f) {
  const char *s = getenv("PATCH");
  while (s && *s) {
    char *e;
    k64 i = strtoull(s, &e, 0);
    k32 v = strtoul(e + 1, &e, 0);
    memcpy(f + i, &v, 4);
    s = *e ? e + 1 : e;
  }
}
#define PROT_FILE PROT_READ | PROT_WRITE
#else
#define PROT_FILE PROT_READ
#define patch(f)
#endif
static const k8 *map(const char *fn, k64 *sz) {
  int fd = open(fn, O_RDONLY);
  struct stat st;
  if (fd < 0 || fstat(fd, &st) || st.st_size < 12) {
    fprintf(stderr, "cannot read %s\n", fn);
    exit(2);
  }
  *sz = st.st_size;
  void *p = mmap(0, st.st_size, PROT_FILE, MAP_PRIVATE | MAP_POPULATE, fd, 0);
  if (p == MAP_FAILED) {
    fprintf(stderr, "cannot map %s\n", fn);
    exit(2);
  }
  return p;
}
int main(int argc, char **argv) {
  int i = 1;
  for (; i < argc && argv[i][0] == '-'; i++) {
    if (!strcmp(argv[i], "-h")) khuge = 1;
    else if (!strcmp(argv[i], "-g") && i + 1 < argc) G = map(argv[++i], &GZ);
    else return 2;
  }
  if (i + 1 != argc) return 2;
  F = map(argv[i], &SZ);
  patch((k8 *)F);
  onstack(go);
  return 1;
}
