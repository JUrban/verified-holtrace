/* The statement: a goals file in HOLTrace 1 text, made without the proof.
 * Its definitions (C, A) must be those of the proof, its last X is the theorem
 * that must have been proved. Its proofs are not read. Every axiom of the proof
 * must be one of the three of HOL Light, over the definitions of the goals file. */
#ifndef GOAL_H
#define GOAL_H
#include "kern.h"
typedef struct {
  k32 k, a, b, ty;
} gnode; /* as in the kernel; names are kernel names */
typedef struct {
  k32 op, n, a[14];
} gtype;
static gnode *GN;
static gtype *GT;
static k32 *GTM, *GTY, GNN = 1, GTN, NGM, NGY, NGT;
static k32 GGOAL;
static k8 *GPIN; /* of a name: 1 its constant, 2 its type operator is defined in the goals file */
static const k8 *GP;
static k8 GD[256];
#define GNEED(c, s) NEED(c, "goals file: " s)
static k32 gnum(void) {
  k64 v = 0;
  k32 d = GD[*GP];
  if (d < 32) {
    do {
      v = v << 5 | d;
      GNEED(v >> 32 == 0, "number");
      d = GD[*++GP];
    } while (d < 32);
    if (*GP == ' ') GP++;
    return v;
  }
  GNEED(*GP == ' ', "number");
  GP++;
  return 0;
}
static k32 gref(k32 n) {
  k32 d = GD[*GP], v;
  if (d > 32 && d < 43) {
    GP++;
    v = d - 32;
  } else if (*GP == '-') {
    GP++;
    v = gnum();
    GNEED(v, "reference");
  } else {
    v = gnum();
    GNEED(v < n, "reference");
    return v;
  }
  GNEED(v <= n, "reference");
  return n - v;
}
/* kernel name of the text up to the end of the line or ] */
static k32 gname(k8 stop) {
  const k8 *q = GP;
  while (*GP >= 32 && *GP < 127 && *GP != stop) GP++;
  GNEED(*GP == stop && GP < q + (1 << 20), "name");
  kname x = {q, GP - q, 0, 0, 0};
  GP++;
  for (k32 i = 0; i < NFIX; i++)
    if (KM[i].len == x.len && !memcmp(KM[i].p, x.p, x.len)) return i;
  k32 lo = NFIX, hi = KNM;
  while (lo < hi) {
    k32 m = (lo + hi) / 2;
    k32 n = KM[m].len < x.len ? KM[m].len : x.len;
    int c = memcmp(KM[m].p, x.p, n);
    if (!c) c = (KM[m].len > x.len) - (KM[m].len < x.len);
    if (!c) return m;
    if (c < 0) lo = m + 1;
    else hi = m;
  }
  return KNM;
} /* KNM: not in the proof */
static k32 gtm(void) { return GTM[gref(NGM)]; }
static k32 gty(void) { return GTY[gref(NGY)]; }
static int tyeq(k32 g, k32 t) {
  gtype *x = GT + g;
  ktype *y = KY + t;
  k32 n = y->n & ~PERS_;
  if (x->op != y->op || x->n != n) return 0;
  for (k32 i = 0; i < n; i++)
    if (!tyeq(x->a[i], n <= 2 ? (i ? y->a1 : y->a0) : KARG[y->a0 + i])) return 0;
  return 1;
}
static int tmeq(k32 g, k32 t) {
  for (;;) {
    gnode *x = GN + g;
    if (x->k != NK(t)) return 0;
    if (x->k == KCOMB) {
      if (!tmeq(x->a, NA(t))) return 0;
    } else if (x->k == KABS) {
      if (!tmeq(x->a, NA(t))) return 0;
    } else return x->a == NA(t) && tyeq(x->ty, KNT[t]);
    g = x->b;
    t = KN[t].b;
  }
}
/* is this the constant = for two terms of the kernel's type t? */
static int eqat(k32 g, k32 t) {
  gnode *x = GN + g;
  if (x->k != KCONST || x->a != N_EQ) return 0;
  gtype *y = GT + x->ty;
  if (y->op != 2 * N_FUN || y->n != 2 || !tyeq(y->a[0], t)) return 0;
  y = GT + y->a[1];
  return y->op == 2 * N_FUN && y->n == 2 && tyeq(y->a[0], t) && GT[y->a[1]].op == 2 * N_BOOL &&
         !GT[y->a[1]].n;
}
static void gskip(void) {
  while (*GP != '\n') GP++;
  GP++;
}
static void geol(void) {
  GNEED(*GP == '\n', "end of line");
  GP++;
}
static void goals(const k8 *f, k64 size) {
  const k8 *hd = (const k8 *)"HOLTrace 1\n";
  GNEED(size > 11 && !memcmp(f, hd, 11) && f[size - 1] == '\n' && size < 1 << 26, "header");
  GP = f + 11;
  const k8 *e = f + size;
  memset(GD, 255, 256);
  for (int i = 0; i < 10; i++) GD['0' + i] = i;
  for (int i = 0; i < 22; i++) GD['A' + i] = 10 + i;
  const char *sh = "!@#$%^&*()";
  for (int i = 0; i < 10; i++) GD[(k8)sh[i]] = 33 + i;
  GN = karea(sizeof(gnode) * (size + 2), 0);
  GT = karea(sizeof(gtype) * (size + 2), 0);
  GTM = karea(4 * (size + 2), 0);
  GTY = karea(4 * (size + 2), 0);
  GPIN = karea(KNM + 1, 0);
  while (GP < e) {
    k8 c = *GP++;
    k32 a, b, t;
    switch (c) {
    case 'a':
      a = gname('\n');
      GT[GTN] = (gtype){2 * a + 1, 0, {0}};
      GTY[NGY++] = GTN++;
      break;
    case 'b': {
      k32 n = gnum();
      GNEED(n <= 14, "type");
      gtype y = {0, n, {0}};
      for (k32 i = 0; i < n; i++) y.a[i] = gty();
      y.op = 2 * gname('\n');
      GNEED(y.op == 2 * N_BOOL || y.op == 2 * N_FUN || y.op == 2 * N_IND || (GPIN[y.op / 2] & 2),
            "type operator");
      GT[GTN] = y;
      GTY[NGY++] = GTN++;
      break;
    }
    case 'c':
    case 'd':
      t = gty();
      a = gname('\n');
      if (c == 'c') GNEED(a == N_EQ || a == N_SEL || (GPIN[a] & 1), "constant");
      GN[GNN] = (gnode){c == 'c' ? KCONST : KVAR, a, 0, t};
      GTM[NGM++] = GNN++;
      break;
    case 'e':
    case 'f':
      t = gty();
      a = gtm();
      b = gtm();
      geol();
      GNEED(c == 'e' || GN[a].k == KVAR, "abstraction");
      GN[GNN] = (gnode){c == 'e' ? KCOMB : KABS, a, b, t};
      GTM[NGM++] = GNN++;
      break;
    case 'C': {
      a = gtm();
      b = gname('\n');
      GNEED(b < KNM && !(GPIN[b] & 1), "definition not in the proof, or twice");
      gnode *q = GN + a, *l = GN + q->a;
      GNEED(q->k == KCOMB && l->k == KCOMB && GN[l->b].k == KVAR && GN[l->b].a == b, "definition");
      k32 i = 0;
      while (i < KNDEF && KDF[i].name != b) i++;
      GNEED(i < KNDEF && tmeq(q->b, KDF[i].rhs), "another definition in the proof");
      k32 dt = KNT[KDF[i].rhs];
      GNEED(eqat(l->a, dt) && tyeq(GN[l->b].ty, dt), "types of a definition");
      GPIN[b] |= 1;
      break;
    }
    case 'A': {
      t = gty();
      a = gtm();
      gref(NGT);
      GNEED(*GP == ']', "type definition");
      GP++;
      k32 o = gname(']'), x = gname(']'), y = gname(']');
      k32 i = 0;
      while (i < KTD && KTDF[i].op != o) i++;
      GNEED(o < KNM && i < KTD && KTDF[i].abs == x && KTDF[i].rep == y && tyeq(t, KTDF[i].rty) &&
                tmeq(a, KTDF[i].P),
            "another type definition in the proof");
      ktype *T = KY + KTDF[i].nty; /* its type variables */
      k32 n = T->n & ~PERS_;
      for (k32 j = 0; j < n; j++) {
        k32 v = n <= 2 ? (j ? T->a1 : T->a0) : KARG[T->a0 + j];
        GNEED(gname(']') == KY[v].op >> 1, "type variables of a type definition");
      }
      geol();
      GPIN[o] |= 2;
      GPIN[x] |= 1;
      GPIN[y] |= 1;
      break;
    }
    case 'X':
      if (GGOAL) {
        k32 i = 0;
        while (i < KNAX && !tmeq(GGOAL, KAX[i])) i++;
        GNEED(i < KNAX, "it asks for more than one theorem");
      }
      GGOAL = gtm();
      geol();
      break; /* the others are axioms of the proof */
    case 't':
      NGT++;
      gskip();
      break;
    case 'R':
    case 'U':
    case 'B':
    case 'E':
    case 'F':
    case 'V':
    case 'P':
    case 'Z':
    case 'S':
    case 'T':
    case 'D':
    case '/': gskip(); break;
    default: kfail("goals file: unknown line");
    }
  }
  GNEED(GP == e && GGOAL, "no goal");
  GNEED(KFINAL != ~0u && !KT[KFINAL].h, "the theorem has hypotheses");
  kthm *K = KT + KFINAL;
  if (!K->r) GNEED(tmeq(GGOAL, K->l), "another theorem was proved");
  else {
    gnode *q = GN + GGOAL;
    GNEED(q->k == KCOMB && GN[q->a].k == KCOMB && tmeq(q->b, K->r) && tmeq(GN[q->a].b, K->l) &&
              eqat(GN[q->a].a, KNT[K->l]),
          "another theorem was proved");
  }
}

/* The axioms in prefix notation. @ application, \ abstraction, v and c with a
 * name and a type; types: > function, * bool, i ind, a letter for a variable. */
static const char *AXIOMS[3] = {
    "@c!:>>>AB**\\vt:>AB@@c=:>>AB>>AB*\\vx:A@vt:>ABvx:Avt:>AB",
    "@c!:>>>A***\\vP:>A*@c!:>>A**\\vx:A@@c==>:>*>**@vP:>A*vx:A@vP:>A*@c@:>>A*AvP:>A*",
    "@c?:>>>ii**\\vf:>ii@@c/\\:>*>**@cONE_ONE:>>ii*vf:>ii@c~:>**@cONTO:>>ii*vf:>ii"};
static int axty(const char **s, k32 t) {
  char c = *(*s)++;
  ktype *y = KY + t;
  if (c == '>') return y->op == 2 * N_FUN && axty(s, y->a0) && axty(s, y->a1);
  if (c == '*') return t == N_BOOL;
  if (c == 'i') return y->op == 2 * N_IND;
  return (y->op & 1) && KM[y->op >> 1].len == 1 && *KM[y->op >> 1].p == c;
}
static int axtm(const char **s, k32 t) {
  char c = *(*s)++;
  if (c == '@') return NK(t) == KCOMB && axtm(s, NA(t)) && axtm(s, KN[t].b);
  if (c == '\\') return NK(t) == KABS && axtm(s, NA(t)) && axtm(s, KN[t].b);
  const char *q = *s;
  while (*q != ':') q++;
  k32 n = q - *s;
  kname *m = KM + NA(t);
  if (NK(t) != (c == 'v' ? KVAR : KCONST) || m->len != n || memcmp(m->p, *s, n)) return 0;
  if (c == 'c' && !(NA(t) == N_EQ || NA(t) == N_SEL || (GPIN[NA(t)] & 1))) return 0;
  *s = q + 1;
  return axty(s, KNT[t]);
}
static void axprt(k32 t) {
  ktype *y = KY + t;
  if (y->op == 2 * N_FUN) {
    fprintf(stderr, ">");
    axprt(y->a0);
    axprt(y->a1);
  } else fprintf(stderr, "%.*s", (int)KM[y->op >> 1].len, KM[y->op >> 1].p);
}
static void axpr(k32 t) {
  if (NK(t) >= KCOMB) {
    fprintf(stderr, NK(t) == KCOMB ? "@" : "\\");
    axpr(NA(t));
    axpr(KN[t].b);
  } else {
    fprintf(stderr, "%c%.*s%s:", NK(t) == KVAR ? 'v' : 'c', (int)KM[NA(t)].len, KM[NA(t)].p,
            NK(t) == KCONST && !(GPIN[NA(t)] & 1) ? "(not in the goals file)" : "");
    axprt(KNT[t]);
  }
}
/* Infinity uses two constants that a goals file need not define. */
static const char *AXDEFS[2][2] = {
    {"ONE_ONE", "\\vf:>AB@c!:>>A**\\vx1:A@c!:>>A**\\vx2:A@@c==>:>*>**@@c=:>B>B*@vf:>ABvx1:A@vf:>"
                "ABvx2:A@@c=:>A>A*vx1:Avx2:A"},
    {"ONTO", "\\vf:>AB@c!:>>B**\\vy:B@c?:>>A**\\vx:A@@c=:>B>B*vy:B@vf:>ABvx:A"}};
static void axioms(void) {
  for (int j = 0; j < 2; j++)
    for (k32 i = 0; i < KNDEF; i++) {
      kname *m = KM + KDF[i].name;
      if ((GPIN[KDF[i].name] & 1) || m->len != strlen(AXDEFS[j][0]) || memcmp(m->p, AXDEFS[j][0], m->len))
        continue;
      const char *s = AXDEFS[j][1];
      if (!axtm(&s, KDF[i].rhs) || *s) {
        fprintf(stderr, "%s: ", AXDEFS[j][0]);
        axpr(KDF[i].rhs);
        fprintf(stderr, "\n");
        kfail("another definition");
      }
      GPIN[KDF[i].name] |= 1;
    }
  for (k32 i = 0; i < KNAX; i++) {
    int ok = 0;
    for (int j = 0; j < 3; j++) {
      const char *s = AXIOMS[j];
      ok |= axtm(&s, KAX[i]) && !*s;
    }
    if (!ok) {
      fprintf(stderr, "axiom: ");
      axpr(KAX[i]);
      fprintf(stderr, "\n");
      kfail("an axiom that is not one of the three");
    }
  }
}
#endif
