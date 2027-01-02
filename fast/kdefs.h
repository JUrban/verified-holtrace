/* The rare rules, and reading the tables at the start of a file. */
enum { N_BOOL, N_EQ, N_FUN, N_IND, N_SEL, N_A, NFIX };
typedef struct {
  const k8 *p;
  k32 len, arity, lvl, cty;
} kname; /* arity of the type operator + 1, number of its definition, generic type of the constant + 1 */
static kname *KM;
static k32 KNM, KTD, KNDEF, KNAX;
static k32 KAX[8], KFINAL = ~0u;
typedef struct {
  k32 P, rty, nty, op, abs, rep;
} ktdef;
static ktdef KTDF[1 << 12];
typedef struct {
  k32 name, c, rhs;
} kdef;
static kdef *KDF;
static const k32 *KVEND;
static k64 KVKEY;
static k32 KVLV;
static int tmatch(k32 g, k32 t) {
  ktype *x = KY + g, *y = KY + t;
  if (x->op & 1) {
    kval *v = TMAP + g;
    if (v->st == KST) return v->m == t;
    v->st = KST;
    v->m = t;
    return 1;
  }
  if (!(x->n >> 31)) return g == t;
  if (x->op != y->op) return 0;
  k32 n = x->n & ~PERS_;
  for (k32 i = 0; i < n; i++)
    if (!tmatch(n <= 2 ? (i ? x->a1 : x->a0) : KARG[x->a0 + i],
                n <= 2 ? (i ? y->a1 : y->a0) : KARG[y->a0 + i]))
      return 0;
  return 1;
}
static k32 KTV[1 << 10], KNTV;
static void ktyvars(k32 t) {
  ktype *x = KY + t;
  if (!(x->n >> 31) || TMAP[t].st == KST) return;
  TMAP[t].st = KST;
  if (x->op & 1) {
    NEED(KNTV < 1 << 10, "type variables");
    KTV[KNTV++] = t;
    return;
  }
  k32 n = x->n & ~PERS_;
  for (k32 i = 0; i < n; i++) ktyvars(n <= 2 ? (i ? x->a1 : x->a0) : KARG[x->a0 + i]);
}
static void ktmvars(k32 t) {
  for (;;) {
    knode *n = N_(t);
    if (PK(n) == KCOMB) {
      ktmvars(PA(n));
      t = n->b;
      continue;
    }
    ktyvars(PK(n) == KABS ? KNT[PA(n)] : KNT[t]);
    if (PK(n) != KABS) return;
    t = n->b;
  }
}
static int nmcmp(k32 a, k32 b) {
  kname *x = KM + a, *y = KM + b;
  k32 n = x->len < y->len ? x->len : y->len;
  int c = memcmp(x->p, y->p, n);
  return c ? c : (x->len > y->len) - (x->len < y->len);
}
AI void setnode(k32 i, k32 a, k32 b, k32 ty, k32 k, k64 bl) {
  (*N_(i)) = (knode){a | k << 29, b, bl};
  KNT[i] = ty;
}
/* Is t the instance of p, with types only? Quick and without the binders: no two
 * variables may become the same one, in the whole theorem, so none is captured.
 * VM has the variable that became the one with this number. A no is no answer. */
AI int tleaf(k32 p, knode *a, k32 t, knode *b) {
  if (PA(a) != PA(b) || !tymap(KNT[p], KNT[t])) return 0;
  if (PK(a) == KCONST) return 1;
  kval *v = VM + b->b;
  if (v->st == KST) return v->m == p;
  v->st = KST;
  v->m = p;
  return 1;
}
static int twalk(k32 p, k32 t) {
  for (;;) {
    knode *a = N_(p), *b = N_(t);
    if ((a->a ^ b->a) >> 29) return 0;
    if (PK(a) < KCOMB) return tleaf(p, a, t, b);
    k32 x = PA(a), y = PA(b);
    knode *c = N_(x), *d = N_(y);
    if (PK(c) < KCOMB) {
      if (PK(c) != PK(d) || !tleaf(x, c, y, d)) return 0;
    } else if (!twalk(x, y)) return 0;
    p = a->b;
    t = b->b;
  }
}
static void krare(k32 w) {
  k32 x = w >> 5;
  switch (w & 31) {
  case O_CONST: {
    k32 y = *KP++, ar = y >> 31;
    y &= ~PERS_;
    NEED(x < KNM && y < KNTY && KM[x].cty && KLV[y] <= KTD, "constant");
    KST++;
    NEED(tmatch(KM[x].cty - 1, y), "type of a constant");
    k32 i = NC[ar]++;
    NEED(i < NLIM[ar], "too many nodes");
    setnode(i, x, 0, y, KCONST, 0);
    return;
  }
  case O_VARS: {
    NEED(x <= (k64)(KVEND - KVARS) / 3, "variables");
    for (k32 j = 0; j < x; j++) {
      k32 nm = KVARS[0], ty = KVARS[1], bit = KVARS[2];
      KVARS += 3;
      NEED(nm < KNM && ty < KNTY && bit < 64 && KLV[ty] <= KTD, "variable");
      k64 key = (k64)ty << 32 | nm;
      NEED(KLV[ty] > KVLV || (KLV[ty] == KVLV && key > KVKEY) || !KNV, "order of variables");
      KVLV = KLV[ty];
      KVKEY = key;
      k32 i = NC[1]++;
      NEED(i < NLIM[1] && KNV < 1u << 26, "too many nodes");
#ifdef HT_NATIVE_MATCH
      setnode(i, nm, i, ty, KVAR, 1ull << bit);
#else
      setnode(i, nm, KNV, ty, KVAR, 1ull << bit);
#endif
      KNV++;
    }
    return;
  }
  case O_TINST: {
    kthm *L = rt(x);
    k32 f = *KP++, ar = f >> 31, np = f & 0xffff;
    KST++;
    BV = BT = 0;
    NBD = 0;
    TI = 1;
    more(2ull * np);
    for (k32 i = 0; i < np; i++) {
      k32 v = KP[0], t = KP[1];
      KP += 2;
      NEED(v < KNTY && t < KNTY && (KY[v].op & 1), "type pair");
      TMAP[v] = (kval){KST, t};
    }
    k32 n, one;
    const k32 *e = elems(L->h, &n, &one);
    wstart();
    more(n);
    const k32 *q = KP;
    KP += n;
    int ok = 1;
    for (k32 i = 0; i < n; i++) {
      k32 y = rn(q[i]);
      ok = ok && twalk(e[i], y);
      wadd(y);
    }
    k32 l = rn(*KP++), r = L->r ? rn(*KP++) : 0;
    ok = ok && twalk(L->l, l) && (!L->r || twalk(L->r, r));
    if (!ok) {
      for (k32 i = 0; i < n; i++) NEED(gwalk(e[i], q[i], 0, 0), "type instance");
      NEED(gwalk(L->l, l, 0, 0) && (!L->r || gwalk(L->r, r, 0, 0)), "type instance");
    }
    TI = 0;
    WD = 1;
    k32 h = wend(ar);
    if (L->r) newthm(ar, l, r, h);
    else newthmn(ar, l, h);
    return;
  }
  case O_AX: {
    k32 ar = *KP++ >> 31;
    rn(x);
    NEED(x >= NB && KNT[x] == N_BOOL && KNAX < 8, "axiom");
    KAX[KNAX++] = x;
    newthmn(ar, x, 0);
    return;
  }
  case O_DEF: {
    k32 r = *KP++;
    NEED(x < KNM && !KM[x].cty && x != N_EQ && x != N_SEL, "name of a definition");
    rn(r);
    NEED(r >= NB && !kopen(r, 0), "closed definition");
    KST++;
    KNTV = 0;
    ktyvars(KNT[r]);
    k32 n = KNTV;
    ktmvars(r);
    NEED(n == KNTV, "type variables of a definition");
    KM[x].cty = KNT[r] + 1;
    k32 i = NC[1]++;
    NEED(i < NLIM[1], "too many nodes");
    setnode(i, x, 0, KNT[r], KCONST, 0);
    NEED(KNDEF < 1u << 20, "definitions");
    KDF[KNDEF++] = (kdef){x, i, r};
    newthm(1, i, r, 0);
    return;
  }
  case O_TDEF: {
    kthm *L = rt(x);
    k32 op = KP[0], a = KP[1], r = KP[2], T = KP[3], f1 = KP[4], f2 = KP[5];
    KP += 6;
    NEED(!L->h && !L->r && NK(L->l) == KCOMB && KTD < (1u << 12) - 1, "type definition");
    k32 P = NA(L->l), t = KNT[(*N_(L->l)).b];
    NEED(P >= NB && !kopen(P, 0), "closed type definition");
    KST++;
    KNTV = 0;
    ktmvars(P);
    NEED(op < KNM && a < KNM && r < KNM && a != r && T < KNTY && f1 < KNTY && f2 < KNTY &&
             !KM[a].cty && !KM[r].cty && a != N_EQ && a != N_SEL && r != N_EQ && r != N_SEL,
         "names of a type definition");
    NEED(!memchr(KM[op].p, ']', KM[op].len) && !memchr(KM[a].p, ']', KM[a].len) &&
             !memchr(KM[r].p, ']', KM[r].len),
         "names of a type definition");
    NEED(KM[op].lvl == KTD + 1 && KM[op].arity == KNTV + 1, "type operator");
    ktype *y = KY + T;
    k32 n = y->n & ~PERS_;
    NEED(y->op == 2 * op && n == KNTV, "new type");
    for (k32 i = 0; i < n; i++) {
      k32 v = n <= 2 ? (i ? y->a1 : y->a0) : KARG[y->a0 + i];
      NEED(KY[v].op & 1, "type variable");
      int in = 0;
      for (k32 j = 0; j < n; j++) in |= KTV[j] == v;
      NEED(in, "type variable");
      if (i) {
        k32 u = n <= 2 ? y->a0 : KARG[y->a0 + i - 1];
        NEED(nmcmp(KY[u].op >> 1, KY[v].op >> 1) < 0, "order of type variables");
      }
    }
    NEED(isfun(f1, t, T) && isfun(f2, T, t), "types of a type definition");
    KM[a].cty = f1 + 1;
    KM[r].cty = f2 + 1;
    KTDF[KTD++] = (ktdef){P, t, T, op, a, r};
    return;
  }
  case O_TDEF2: {
    k32 f = *KP++, ar = f >> 31, l = rn(KP[0]), r = rn(KP[1]);
    KP += 2;
    NEED(x < KTD, "type definition");
    ktdef *D = KTDF + x;
    knode *n = N_(l);
    if (f & 1) {
      k32 u, v;
      NEED(PK(n) == KCOMB && PA(n) == D->P && NK(n->b) == KVAR && iseq(r, &u, &v) && v == n->b,
           "type definition");
      knode *q = N_(u), *q2 = N_(q->b);
      NEED(PK(q) == KCOMB && PK(q2) == KCOMB && q2->b == v && NK(PA(q)) == KCONST &&
               NA(PA(q)) == D->rep && NK(PA(q2)) == KCONST && NA(PA(q2)) == D->abs &&
               KNT[PA(q)] == KM[D->rep].cty - 1 && KNT[PA(q2)] == KM[D->abs].cty - 1,
           "type definition");
    } else {
      knode *q2 = N_(n->b);
      NEED(NK(r) == KVAR && PK(n) == KCOMB && PK(q2) == KCOMB && q2->b == r &&
               NK(PA(n)) == KCONST && NA(PA(n)) == D->abs && NK(PA(q2)) == KCONST &&
               NA(PA(q2)) == D->rep && KNT[PA(n)] == KM[D->abs].cty - 1 &&
               KNT[PA(q2)] == KM[D->rep].cty - 1,
           "type definition");
    }
    newthm(ar, l, r, 0);
    return;
  }
  case O_END: {
    rt(x);
    k32 ops = 0;
    for (k32 i = NFIX; i < KNM; i++) ops += !!KM[i].arity;
    NEED(KP == KPEND && !WP.left && KFINAL == ~0u && ops == KTD, "end");
    KFINAL = x;
    return;
  } /* the last step, and every type operator is defined */
  default: kfail("unknown step");
  }
}

/* ---- a file: 16 words, then the sections, each a whole number of 64-bit words
 * 0 magic (2 words) 2 names 3 types 4 variables 5 words of steps, references,
 * 7 words (64-bit) of hints, 8 bytes of strings, 9 words of type data,
 * 10 generic type of =, 11 of @, 12 words of prefetch lists */
#define KMAGIC 0x31304C48544C4F48ull
static const k32 *KF, *KFEND;
static void *karea(k64 n, int huge) {
  void *p = mmap(0, n + (2 << 20), PROT_READ | PROT_WRITE,
                 MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  NEED(p != MAP_FAILED, "memory");
  p = (void *)(((k64)p + (2 << 20) - 1) & ~(k64)((2 << 20) - 1));
  if (huge) madvise(p, n, MADV_HUGEPAGE);
  return p;
}
static int khuge;
static void kinit(k32 nnames, k32 ntypes, k32 nvars) {
#ifdef HT_NATIVE_BUILD
#ifdef HT_NATIVE_INSTANCE
  build_space = (void **)karea(8ull * MAXI + 16, 0) + 2;
#else
  build_space = karea(8ull * MAXI, 0);
#endif
#endif
#if defined(HT_NATIVE_ALPHA)
  walk_space = karea(16ull * MAXI, 0);
#elif defined(HT_NATIVE_MATCH)
  walk_space = karea(8ull * MAXI, 0);
#elif defined(HT_NATIVE_SEEK) || defined(HT_NATIVE_ABS)
  walk_space = karea(4ull * MAXI, 0);
#endif
  KN = karea(sizeof(knode) * (k64)MAXI, khuge);
  KNT = karea(4ull * MAXI, khuge);
  KT = karea(sizeof(kthm) * (k64)MAXI, khuge);
  KH = karea(4ull << 30, khuge);
  KY = karea(sizeof(ktype) * (ntypes + 1ull), 0);
  KARG = karea(1 << 26, 0);
  KLV = karea(4 * (ntypes + 1ull), 0);
  TMAP = karea(8 * (ntypes + 1ull), 0);
#ifdef HT_NATIVE_MATCH
  (void)nvars;
  match_state = karea(sizeof(kmatch), khuge);
#ifdef HT_NATIVE_GENERAL
  general_path = (void **)karea(16ull * MAXI + 16, 0) + 2;
  general_path[-2] = walk_space;
  general_path[-1] = match_state;
#ifdef HT_NATIVE_INSTANCE
  ((void **)build_space)[-1] = general_path;
#endif
#endif
#else
  VM = karea(8 * (nvars + 1ull), 0);
#endif
  KM = karea(sizeof(kname) * (nnames + 1ull), 0);
  KDF = karea(sizeof(kdef) << 20, 0);
  NC[0] = 1;
  NC[1] = NB;
  TC[0] = 0;
  TC[1] = TB;
  HC[0] = 2;
  HC[1] = HB;
  KNM = nnames;
}
static void ktypes(const k32 *q, k64 words, k32 n, k32 eqty, k32 selty) {
  const k32 *e = q + words;
  k32 na = 0, pm = 0, pop = 0, pn = 0;
  const k32 *pa = 0;
  NEED(n <= 1u << 27, "types");
  for (k32 i = 0; i < n; i++) {
    NEED(e - q >= 1, "types");
    k32 op = *q++, nm = op >> 1, c = 0;
    NEED(nm < KNM, "type");
    if (!(op & 1)) {
      NEED(KM[nm].arity, "type operator");
      c = KM[nm].arity - 1;
    }
    NEED(c < 1u << 24 && e - q >= (long)c && na + c < 1u << 24, "types");
    k32 m = 0, lv = op & 1 ? 0 : KM[nm].lvl, tv = op & 1;
    for (k32 j = 0; j < c; j++) {
      k32 a = q[j];
      NEED(a < i, "argument of a type");
      if (a + 1 > m) m = a + 1;
      tv |= KY[a].n >> 31;
      if (KLV[a] > lv) lv = KLV[a];
    }
    if (i) {
      int o = m > pm ? 1 : m < pm ? -1 : op > pop ? 1 : op < pop ? -1 : 0;
      for (k32 j = 0; !o && j < c && j < pn; j++) o = q[j] > pa[j] ? 1 : q[j] < pa[j] ? -1 : 0;
      NEED(o > 0, "order of types");
    } else NEED(op == 2 * N_BOOL, "first type");
    pm = m;
    pop = op;
    pn = c;
    pa = q;
    KY[i] = (ktype){op, c | tv << 31, c > 2 ? na : c ? q[0] : 0, c == 2 ? q[1] : 0};
    if (c > 2) {
      memcpy(KARG + na, q, 4 * c);
      na += c;
    }
    KLV[i] = lv;
    q += c;
  }
  KNTY = n;
  NEED(eqty < n && selty < n, "types of the constants");
  k32 A = KY[eqty].a0, B = KY[eqty].a1;
  NEED(KY[eqty].op == 4 && KY[A].op == 2 * N_A + 1 && isfun(B, A, 0), "type of =");
  k32 P = KY[selty].a0;
  NEED(KY[selty].op == 4 && KY[selty].a1 == A && isfun(P, A, 0), "type of @");
  KM[N_EQ].cty = eqty + 1;
  KM[N_SEL].cty = selty + 1;
}
static void knames(const k32 *q, const k8 *s, k64 bytes, k32 n) {
  static const char *fix[NFIX] = {"bool", "=", "fun", "ind", "@", "A"};
  static const k32 far[NFIX] = {1, 0, 3, 1, 0, 0};
  NEED(n >= NFIX && n <= 1u << 26, "names"); /* a name fits in AMASK, twice one in a type's op */
  const k8 *e = s + bytes;
  for (k32 i = 0; i < n; i++, q += 3) {
    NEED(q[0] <= (k64)(e - s) && q[0] < 1 << 20, "names");
    for (k32 j = 0; j < q[0]; j++) NEED(s[j] >= 32 && s[j] < 127, "names");
    KM[i] = (kname){s, q[0], q[1], q[2], 0};
    s += q[0];
    if (i < NFIX)
      NEED(KM[i].len == strlen(fix[i]) && !memcmp(KM[i].p, fix[i], KM[i].len) && q[1] == far[i] &&
               !q[2],
           "fixed names");
    else {
      NEED(i == NFIX || nmcmp(i - 1, i) < 0, "order of names");
      NEED(!q[1] || q[2], "type operator without definition");
      for (k32 j = 0; j < NFIX; j++) NEED(nmcmp(j, i), "fixed name again");
    }
  }
}
static void kwindow(kwin *w, k64 off, k32 n, const k32 **p, const k32 **e) {
  *w = (kwin){karea(4 * (n + 2ull * KMIN), 0), off, n};
  *p = *e = w->buf;
  kslide(w, p, e);
}
static void kload(int fd, k64 size) {
  k32 h[16];
  KFD = fd;
  NEED(size >= 64 && !(size & 7), "file");
  kread(h, 0, 64);
  NEED((h[0] | (k64)h[1] << 32) == KMAGIC, "file");
  k64 n[8] = {(3ull * h[2] + 1) >> 1,
              (h[9] + 1ull) >> 1,
              (3ull * h[4] + 1) >> 1,
              (h[8] + 7ull) >> 3,
              (h[5] + 1ull) >> 1,
              (h[6] + 1ull) >> 1,
              h[7],
              (h[12] + 1ull) >> 1};
  k64 o[9];
  o[0] = 8;
  for (int i = 0; i < 8; i++) o[i + 1] = o[i] + n[i];
  NEED(o[8] * 8 == size, "length of the file");
  const k64 *g = karea(8 * o[4], 0), *r = karea(8 * (o[7] - o[5]), khuge);
  kread((k64 *)g + 8, 64, 8 * (o[4] - 8));
  kread((k64 *)r, 8 * o[5], 8 * (o[7] - o[5]));
  kinit(h[2], h[3], h[4]);
  knames((k32 *)(g + o[0]), (k8 *)(g + o[3]), h[8], h[2]);
  ktypes((k32 *)(g + o[1]), h[9], h[3], h[10], h[11]);
  KVARS = (k32 *)(g + o[2]);
  KVEND = KVARS + 3ull * h[4];
  KR = (k32 *)r;
  KREND = KR + h[6];
  KB = r + n[5];
  KBEND = KB + h[7];
  BN = 0;
  kwindow(&WP, 8 * o[4], h[5], &KP, &KPEND);
  kwindow(&WF, 8 * o[7], h[12], &KF, &KFEND);
}
