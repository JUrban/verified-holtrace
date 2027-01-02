/* Kernel for binary proofs made of large steps. NOT verified.
 *
 * Nothing is looked up in a hash table. The file says where things are and the
 * kernel checks it. The invariants:
 *  - A node is stored after its children, and is never changed while it can be
 *    reached. Nodes, theorems and sets live in a nursery (small numbers) or in
 *    a persistent area (numbers from the base on). Something persistent never
 *    refers to the nursery, so the nursery can be emptied at any time.
 *  - Different types have different numbers and different variables different
 *    nodes, as the file must list both in strictly increasing order. The same
 *    compound term may have two nodes: then some check fails that could have
 *    passed, never the other way round.
 *  - bl of a node includes the bits of all its free variables. */
#ifndef KERN_H
#define KERN_H
#define AI static inline __attribute__((always_inline))
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
typedef uint8_t k8;
typedef uint32_t k32;
typedef uint64_t k64;
enum { KNONE, KVAR, KCONST, KCOMB, KABS };
typedef struct {
  k32 a, b;
  k64 bl;
} knode; /* a: kind in the top 3 bits; var: name, number; const: name */
#define AMASK ((1u << 27) - 1)
#define PA(n) ((n)->a & AMASK)
#define PK(n) ((n)->a >> 29)
/* every use of a node passes here; the converter watches what is used */
#ifndef KTOUCH
#define KTOUCH(area, line)
#endif
AI knode *N_(k32 i);
#define NA(i) PA(N_(i))
#define NK(i) PK(N_(i))
typedef struct {
  k32 l, r, h, x;
} kthm; /* l = r, or l if r is 0 */
typedef struct {
  k32 op, n, a0, a1;
} ktype; /* op: 2*name or 2*name+1 for a variable; n: arguments, bit 31 if it has type variables */
typedef struct {
  k32 st, m;
} kval;
#define NB (1u << 22) /* first persistent node */
#define TB (1u << 22) /* first persistent theorem */
#define HB (1u << 22) /* first persistent word of a set */
#define MAXI (1u << 27)
enum {
  O_COMB,
  O_ABS,
  O_CONST,
  O_LEM,
  O_LEMS,
  O_EQ,
  O_FUN,
  O_TRANS,
  O_DED,
  O_REFL,
  O_ASM,
  O_BETA,
  O_TINST,
  O_AX,
  O_DEF,
  O_TDEF,
  O_TDEF2,
  O_RESET,
  O_VARS,
  O_END
};
static knode *KN;
static k32 *KNT; /* nodes and their types */
static kthm *KT;
static k32 *KH;
static ktype *KY;
static k32 *KARG, *KLV;
static kval *TMAP;
static k32 TC[2], HC[2], KNTY, KNV;
static const k32 *KP, *KVARS, *KPEND;
#ifndef HT_NATIVE_BUILD
static k32 NC[2];
static const k32 *KR, *KREND;
static const k64 *KB, *KBEND;
static k64 BB;
static k32 BN;
#endif
static k32 bad;
#ifdef HT_NATIVE_MATCH
#include "match.h"
static kmatch *match_state;
#ifdef HT_NATIVE_BUILD
#include "build.h"
static kbuilder cursor;
static void *build_space;
#define NC (cursor.next)
#define KR (cursor.ref)
#define KREND (cursor.rend)
#define KB (cursor.hint)
#define KBEND (cursor.hend)
#define BB (cursor.bits)
#define BN (cursor.left)
#endif
#define KST (match_state->stamp)
#define VM (match_state->slots)
#define BV (match_state->active)
#define BT (match_state->values)
#define AV (match_state->binders)
#define PB (match_state->passed)
#define NPB (match_state->nbinders)
#define BD (match_state->bound)
#define NBD (match_state->nvalues)
#else
static k32 KST;
static kval *VM;
static k64 BV, BT, AV;
static k32 PB[1 << 14], NPB, BD[1 << 16], NBD; /* binders passed, variables with a value */
#endif
static __attribute__((noinline, noreturn, cold)) void kfail(const char *s) {
  fprintf(stderr, "rejected: %s\n", s);
  exit(1);
}
#define NEED(c, s)                                                                                 \
  do {                                                                                             \
    if (__builtin_expect(!(c), 0)) kfail(s);                                                       \
  } while (0)

AI knode *N_(k32 i) {
  KTOUCH(0, i >> 2);
  return KN + i;
}
/* not 0: it is no term, and as a right side it means that there is none */
AI int okn(k32 i) { return i - 1 < NC[0] - 1 || (i >= NB && i < NC[1]); }
AI int okt(k32 i) { return i < TC[0] || (i >= TB && i < TC[1]); }
AI k32 rn(k32 i) {
  NEED(okn(i), "node");
  return i;
}
/* the next reference; are there n more words in the steps? */
AI k32 rr(void) {
  NEED(KR < KREND, "references");
  return rn(*KR++);
}
#ifdef PATCH
/* for the tests: PATCH=index:word,... changes words of the file as they are read */
static void kpatch(k8 *p, k64 off, k64 n) {
  const char *s = getenv("PATCH");
  while (s && *s) {
    char *e;
    k64 i = strtoull(s, &e, 0);
    k32 v = strtoul(e + 1, &e, 0);
    for (k32 j = 0; j < 4; j++)
      if (i + j - off < n) p[i + j - off] = v >> 8 * j;
    s = *e ? e + 1 : e;
  }
}
#endif
/* ---- the file. Each byte is read once, into memory of our own: with mmap, a change by
 * someone else during the run would be seen, and some words are used twice. The steps
 * and the prefetch lists go through a window of KWIN words, which moves between steps. */
#ifndef KWIN
#define KWIN (1u << 16)
#endif
#define KMIN 64 /* more than a step reads without asking more() */
_Static_assert(KWIN >= KMIN, "window");
static int KFD;
static void kread(void *p, k64 off, k64 n) {
  for (k64 i = 0; i < n;) {
    long z = pread(KFD, (k8 *)p + i, n - i, off + i);
    NEED(z > 0, "reading the file");
    i += z;
  }
#ifdef PATCH
  kpatch(p, off, n);
#endif
}
typedef struct {
  k32 *buf;
  k64 off, left; /* place in the file and number of the words not read yet */
} kwin;
static kwin WP, WF;
static void kappend(kwin *w, const k32 **e) {
  k64 n = w->left < KWIN ? w->left : KWIN;
  kread((k32 *)*e, w->off, 4 * n);
  *e += n;
  w->off += 4 * n;
  w->left -= n;
}
static __attribute__((noinline)) void kslide(kwin *w, const k32 **p, const k32 **e) {
  k64 r = *e - *p;
  memmove(w->buf, *p, 4 * r);
  *p = w->buf;
  *e = w->buf + r;
  kappend(w, e);
}
/* n more words of the step? The step stays where it is. */
static __attribute__((noinline)) void kmore(k64 n) {
  while (KPEND - KP < (long)n + KMIN && WP.left) kappend(&WP, &KPEND);
  NEED((long)n <= KPEND - KP, "steps");
}
AI void more(k64 n) {
  if (__builtin_expect(KPEND - KP < (long)n + KMIN, 0)) kmore(n);
} /* n < 2^34; KP may be past the end */
AI kthm *rt(k32 i) {
  NEED(okt(i), "theorem");
  KTOUCH(1, i >> 2);
  return KT + i;
}
AI k32 hint(void) {
  if (!BN) {
    NEED(KB < KBEND, "hints");
    BB = *KB++;
    BN = 32;
  }
  k32 h = BB & 3;
  BB >>= 2;
  BN--;
  return h;
}
static const k32 NLIM[2] = {NB - 64, MAXI - 64}, TLIM[2] = {TB - 64, MAXI - 64},
                 HLIM[2] = {HB - (1 << 17), (1u << 30) - (1 << 17)}; /* a set has up to 2^16 elements */
AI k32 mk(k32 area, k32 a, k32 b, k32 ty, k32 k, k64 bl) {
  k32 i = NC[area]++;
  NEED(i < NLIM[area], "too many nodes");
  if (area) NEED(b >= NB && (a >= NB), "persistent node");
  knode *n = N_(i);
  n->a = a | k << 29;
  n->b = b;
  n->bl = bl;
  KNT[i] = ty;
  return i;
}
AI int iseqc(k32 c) { return NK(c) == KCONST && NA(c) == 1; } /* name 1 is "=" */
#ifdef HT_NATIVE_DECOMPOSE
extern k64 ht_bin_decompose(const knode *, k64);
AI int iseq(k32 t, k32 *l, k32 *r) {
  k64 sides = ht_bin_decompose(KN, t);
  if (!(sides >> 32)) return 0;
  *l = (k32)sides;
  *r = sides >> 32;
  return 1;
}
#else
AI int iseq(k32 t, k32 *l, k32 *r) {
  knode *n = N_(t);
  if (PK(n) != KCOMB) return 0;
  knode *f = N_(PA(n));
  if (PK(f) != KCOMB || !iseqc(PA(f))) return 0;
  *l = f->b;
  *r = n->b;
  return 1;
}
#endif
AI int isterm(k32 t, k32 l, k32 r) {
  if (!r) return t == l;
  k32 x, y;
  return iseq(t, &x, &y) && x == l && y == r;
}

AI void bound(k32 p) {
  NEED(NBD < 1 << 16, "variables");
  BD[NBD++] = p;
}
AI void pass(k32 v) {
  AV |= (*N_(v)).bl;
  if (__builtin_expect(NPB < 1 << 14, 1)) PB[NPB++] = v; /* never more, as counting on could wrap */
  else bad = 1;
}
/* ---- the slow ways: up to bound names, with types instantiated */
typedef struct kenv {
  struct kenv *up;
  k32 v, w;
} kenv;
#if defined(HT_NATIVE_SEEK) || defined(HT_NATIVE_ABS) || defined(HT_NATIVE_ALPHA) || defined(HT_NATIVE_MATCH)
static void *walk_space;
#ifdef HT_NATIVE_GENERAL
/* A different path must survive nested alpha and free-variable calls. */
static void **general_path;
extern k64 ht_bin_general(const knode *, const k32 *, k64, k64, void *, k64);
#endif
#endif
#ifdef HT_NATIVE_SEEK
extern k64 ht_bin_seek(const knode *, k64, k64, k64, k64, k32 *);
static int kfree(k32 v, k32 t) {
  return ht_bin_seek(KN, t, KN[v].bl, 0, v, walk_space);
}
static int kother(k32 t, k64 b, k32 v, kenv *e) {
  NEED(!e, "nonempty initial environment");
  return ht_bin_seek(KN, t, b, v, 0, walk_space);
}
static int kopen(k32 t, kenv *e) {
  NEED(!e, "nonempty initial environment");
  return ht_bin_seek(KN, t, ~0ull, 0, 0, walk_space);
}
#else
static int kfree(k32 v, k32 t) {
  for (;;) {
    knode *n = N_(t);
    if (t == v) return 1;
    if (!(n->bl & (*N_(v)).bl) || PK(n) < KCOMB) return 0;
    if (PK(n) == KCOMB) {
      if (kfree(v, PA(n))) return 1;
    } else if (PA(n) == v) return 0;
    t = n->b;
  }
}
/* does t have a free variable with a bit in b, other than v? */
#ifndef KLOOK
#define KLOOK /* the converter counts here */
#endif
static int kother(k32 t, k64 b, k32 v, kenv *e) {
  for (;;) {
    KLOOK;
    knode *n = N_(t);
    if (!(n->bl & b)) return 0;
    if (PK(n) == KVAR) {
      if (t == v) return 0;
      for (; e; e = e->up)
        if (e->v == t) return 0;
      return 1;
    }
    if (PK(n) == KCOMB) {
      if (kother(PA(n), b, v, e)) return 1;
      t = n->b;
      continue;
    }
    kenv f = {e, PA(n), 0};
    return kother(n->b, b, v, &f);
  }
}
/* has t a free variable? */
static int kopen(k32 t, kenv *e) {
  for (;;) {
    knode *n = N_(t);
    if (!n->bl) return 0;
    if (PK(n) == KVAR) {
      for (; e; e = e->up)
        if (e->v == t) return 0;
      return 1;
    }
    if (PK(n) == KCOMB) {
      if (kopen(PA(n), e)) return 1;
      t = n->b;
      continue;
    }
    kenv f = {e, PA(n), 0};
    return kopen(n->b, &f);
  }
}
#endif
/* filter bits of \v. s; the file may ask to keep the bit of v, as a look at all of s can cost more than it saves */
static k64 absbl(k32 v, k32 s, k32 keep) {
  k64 b = (*N_(v)).bl, c = (*N_(s)).bl;
  if (!(b & c)) return c;
  if (!keep && !kother(s, b, v, 0)) c &= ~b;
  return c;
}
#ifdef HT_NATIVE_ALPHA
extern k64 ht_bin_alpha(const knode *, const k32 *, k64, k64, k64 *);
static int kaeq(k32 p, k32 t, kenv *e, k64 d) {
  NEED(!e && !d, "nonempty comparison environment");
  return ht_bin_alpha(KN, KNT, p, t, walk_space);
}
#else
static int kaeq(k32 p, k32 t, kenv *e, k64 d) {
  for (;;) {
    knode *a = N_(p), *b = N_(t);
    if (p == t && !(a->bl & d)) return 1;
    if (PK(a) != PK(b)) return 0;
    if (PK(a) == KCOMB) {
      if (!kaeq(PA(a), PA(b), e, d)) return 0;
      p = a->b;
      t = b->b;
      continue;
    }
    if (PK(a) == KABS) {
      if (KNT[PA(a)] != KNT[PA(b)]) return 0;
      kenv f = {e, PA(a), PA(b)};
      if (PA(a) != PA(b)) d |= (*N_(PA(a))).bl | (*N_(PA(b))).bl;
      return kaeq(a->b, b->b, &f, d);
    }
    for (; e; e = e->up)
      if (e->v == p || e->w == t) return e->v == p && e->w == t;
    return p == t;
  }
}
#endif
static int TI; /* types are instantiated */
static int tymap(k32 a, k32 b) {
  if (!(KY[a].n >> 31)) return a == b;
  kval *v = TMAP + a;
  if (v->st == KST) return v->m == b;
  ktype *x = KY + a, *y = KY + b;
  if (x->op & 1) return a == b;
  if (x->op != y->op || (x->n << 1) != (y->n << 1)) return 0;
  k32 n = x->n & ~(1u << 31);
  if (n <= 2) {
    if (!tymap(x->a0, y->a0) || (n == 2 && !tymap(x->a1, y->a1))) return 0;
  } else
    for (k32 i = 0; i < n; i++)
      if (!tymap(KARG[x->a0 + i], KARG[y->a0 + i])) return 0;
  v->st = KST;
  v->m = b;
  return 1;
}
AI int tyok(k32 a, k32 b) { return TI ? tymap(a, b) : a == b; }
/* is t the instance of p, up to bound names? e: binders passed in p and t */
static int gwalk(k32 p, k32 t, kenv *e, k64 d) {
#ifdef HT_NATIVE_GENERAL
  if (!TI) {
    NEED(!e && !d, "nonempty instance environment");
    return ht_bin_general(KN, KNT, p, t, general_path, BV);
  }
#endif
  for (;;) {
    knode *a = N_(p), *b = N_(t);
    if (PK(a) == KVAR) {
      for (kenv *f = e; f; f = f->up) {
        if (f->v == p) return f->w == t;
        if (f->w == t) return 0;
      }
      if (a->bl & BV) {
        kval *v = VM + a->b;
        for (kenv *f = e; f; f = f->up)
          if (kfree(f->w, t)) return 0;
        if (v->st == KST) return v->m == t || kaeq(v->m, t, 0, 0);
        if (KNT[p] != KNT[t]) return 0;
        v->st = KST;
        v->m = t;
        BT |= b->bl;
        bound(p);
        return 1;
      }
      return TI ? PK(b) == KVAR && PA(a) == PA(b) && tymap(KNT[p], KNT[t]) : p == t;
    }
    if (!TI && p == t && !(a->bl & (BV | d))) return 1;
    if (PK(a) != PK(b)) return 0;
    if (PK(a) == KCOMB) {
      if (!gwalk(PA(a), PA(b), e, d)) return 0;
      p = a->b;
      t = b->b;
      continue;
    }
    if (PK(a) == KABS) {
      if (!tyok(KNT[PA(a)], KNT[PA(b)])) return 0;
      kenv f = {e, PA(a), PA(b)};
      if (PA(a) != PA(b)) d |= (*N_(PA(a))).bl | (*N_(PA(b))).bl;
      return gwalk(a->b, b->b, &f, d);
    }
    return PK(a) == KCONST && PA(a) == PA(b) && tyok(KNT[p], KNT[t]);
  }
} /* not p==t: its type may change */
/* for an equation the file gives the term */
AI int gwalkc(k32 p, kthm *y) {
  if (!y->r) return gwalk(p, y->l, 0, 0);
  k32 t = rn(*KP++);
  return isterm(t, y->l, y->r) && gwalk(p, t, 0, 0);
}

/* ---- instances, the fast way: nothing is captured. walk() is up to bound names.
 * The substitution: a variable whose bit is in BV goes to its value, which is
 * fixed when it is met first; other variables stay. At the end no binder that
 * was passed (AV) may have a bit in BV or in a value (BT), or else the binders
 * are looked at one by one. */
#ifdef HT_NATIVE_INSTANCE
extern k64 ht_bin_walk(const knode *, const k32 *, kmatch *, k64, k64, void *);
extern k64 ht_bin_instance(knode *, k32 *, kmatch *, k64, kbuilder *, void *);
#else
static __attribute__((noinline, cold)) int walkslow(k32 p, k32 t) { return gwalk(p, t, 0, 0); }
#endif
#ifdef HT_NATIVE_MATCH
AI void walk(k32 p, k32 t) {
#ifdef HT_NATIVE_INSTANCE
  NEED(ht_bin_walk(KN, KNT, match_state, p, t, general_path), "instance");
#else
  k64 answer = ht_bin_match(KN, KNT, match_state, p, t, walk_space);
  if (__builtin_expect(answer != 1, 0))
    NEED(answer == 2 && walkslow(p, t), "instance");
#endif
}
AI void walkin(k32 p, knode *a, k32 t) {
  (void)a;
  walk(p, t);
}
#else
static __attribute__((noinline, cold)) int differ(k32 p, k32 t) { return !kaeq(p, t, 0, 0); }
AI void walkvar(k32 p, knode *a, k32 t) {
  kval *v = VM + a->b;
  if (v->st == KST) {
    if (__builtin_expect(v->m != t, 0)) bad |= differ(v->m, t);
  } else {
    v->st = KST;
    v->m = t;
    BT |= (*N_(t)).bl;
    bad |= KNT[p] ^ KNT[t];
    bound(p);
  }
}
/* is the child a leaf: without variables to replace, or one of them? */
#define WLEAF(p, a, t)                                                                             \
  if (!((a)->bl & BV)) {                                                                           \
    if (__builtin_expect((p) != (t), 0)) bad |= differ(p, t);                                      \
  } else if (PK(a) == KVAR) walkvar(p, a, t);                                                      \
  else
static void walkin(k32 p, knode *a, k32 t);
AI void walk(k32 p, k32 t) {
  knode *a = N_(p);
  WLEAF(p, a, t) walkin(p, a, t);
}
/* p is an application or abstraction with something to replace */
static void walkin(k32 p, knode *a, k32 t) {
  for (;;) {
    knode *b = N_(t);
    if (__builtin_expect((a->a ^ b->a) >> 29, 0)) {
      bad = 1;
      return;
    }
    if (PK(a) == KCOMB) {
      k32 x = PA(a), y = PA(b);
      knode *c = N_(x);
      WLEAF(x, c, y) walkin(x, c, y);
    } else {
      if (__builtin_expect(a->a != b->a, 0)) {
        bad |= !walkslow(p, t);
        return;
      }
      pass(PA(a));
    }
    p = a->b;
    t = b->b;
    a = N_(p);
    WLEAF(p, a, t) continue;
    return;
  }
}
#endif
#ifdef HT_NATIVE_BUILD
AI k32 build(k32 p) {
  if (!(N_(p)->bl & BV)) return p;
#ifdef HT_NATIVE_INSTANCE
  k64 r = ht_bin_instance(KN, KNT, match_state, p, &cursor, build_space);
  NEED(r, "instance construction");
  return (k32)r;
#else
  for (;;) {
    k64 r = ht_bin_build(KN, KNT, match_state, p, &cursor, build_space);
    NEED(r, "instance construction");
    if (!(r >> 32)) return (k32)r;
    walk(r >> 32, (k32)r);
    p = (k32)r | (1u << 31);
  }
#endif
}
#else
AI k32 valof(k32 p, knode *a) {
  kval *v = VM + a->b;
  if (v->st == KST) return v->m;
  v->st = KST;
  v->m = p;
  BT |= a->bl;
  bound(p);
  return p;
}
static k32 buildin(k32 p, knode *a);
AI k32 build(k32 p) {
  knode *a = N_(p);
  if (!(a->bl & BV)) return p;
  if (PK(a) == KVAR) return valof(p, a);
  return buildin(p, a);
}
static k32 buildin(k32 p, knode *a) {
  k32 h = hint();
  if (h & 2) {
    k32 t = rr();
    walkin(p, a, t);
    return t;
  }
  if (PK(a) == KCOMB) {
    k32 x = build(PA(a)), y = build(a->b);
    return mk(h & 1, x, y, KNT[p], KCOMB, (*N_(x)).bl | (*N_(y)).bl);
  }
  k32 v = PA(a);
  pass(v);
  k32 y = build(a->b);
  return mk(h & 1, v, y, KNT[p], KABS, (*N_(y)).bl & (a->bl | BT));
}
#endif
/* the sides of a pattern that is an equation, maybe only after instantiation */
AI int split(k32 p, k32 *l, k32 *r) {
  knode *a = N_(p);
  if (PK(a) != KCOMB) return 0;
  knode *f = N_(PA(a));
  if (PK(f) != KCOMB) return 0;
  k32 c = PA(f);
  *l = f->b;
  *r = a->b;
  if (iseqc(c)) return 1;
  knode *q = N_(c);
  return PK(q) == KVAR && (q->bl & BV) && VM[q->b].st == KST && iseqc(VM[q->b].m);
}
/* pattern p against a conclusion */
AI void walkc(k32 p, kthm *y) {
  if (!y->r) {
    walk(p, y->l);
    return;
  }
  knode *a = N_(p);
  if (PK(a) == KVAR) {
    kval *v = VM + a->b;
    bad |= !(a->bl & BV) || v->st != KST || !isterm(v->m, y->l, y->r);
    return;
  }
  k32 l, r;
  if (!split(p, &l, &r)) {
    bad = 1;
    return;
  }
  walk(l, y->l);
  walk(r, y->r);
}

/* ---- sets of hypotheses: 0, a node with bit 31 set, or a place in KH: length, bits (2 words), nodes */
#define ONE (1u << 31)
static k32 W[1 << 16], WN, WS, WD; /* collected nodes; WS: a set equal to them unless WD */
AI const k32 *elems(k32 h, k32 *n, k32 *one) {
  if (h & ONE) {
    *one = h & ~ONE;
    *n = 1;
    return one;
  }
  if (!h) {
    *n = 0;
    return one;
  }
  KTOUCH(2, h >> 4);
  *n = KH[h];
  return KH + h + 3;
}
AI k64 setbl(k32 h) {
  k64 b = 0;
  if (h & ONE) return (*N_(h & ~ONE)).bl;
  if (h) memcpy(&b, KH + h + 1, 8);
  return b;
}
#ifdef HT_NATIVE_COLLECT
extern k64 ht_bin_collect(k32 *, k64, const k32 *, k64, k64);
AI void wadd(k32 t) {
  k32 n = ht_bin_collect(W, WN, NULL, 0, t);
  NEED(n, "hypotheses");
  if (n != WN) WD = 1;
  WN = n;
}
#else
AI void wadd(k32 t) {
  for (k32 i = 0; i < WN; i++)
    if (W[i] == t) return;
  NEED(WN < 1 << 16, "hypotheses");
  W[WN++] = t;
  WD = 1;
}
#endif
static void wset(k32 h) {
  k32 n, one;
  if (!h || (h == WS && !WD)) return;
  const k32 *e = elems(h, &n, &one);
#ifdef HT_NATIVE_COLLECT
  k32 m = WN;
  WN = ht_bin_collect(W, m, e, n, 0);
  NEED(WN, "hypotheses");
  if (WN > m) WD = 1;
#else
  if (!WN) {
    memcpy(W, e, 4 * n);
    WN = n;
    WS = h;
    WD = 0;
    return;
  }
  k32 m = WN;
  for (k32 i = 0; i < n; i++) wadd(e[i]);
#endif
  if (WN > m && WN == n) {
    WS = h;
    WD = 0;
  }
}
AI void wstart(void) {
  WN = 0;
  WS = 0;
  WD = 0;
}
#ifdef HT_NATIVE_FINISH
extern k64 ht_bin_finish(const knode *, k32 *, const k32 *, k64, k64, k64);
AI k32 wend(k32 area) {
  k64 r = ht_bin_finish(KN, KH, W, WN, HC[area], ((k64)area << 32) | (WD ? 0 : WS));
  NEED(r, "hypothesis store");
  HC[area] = r >> 32;
  return (k32)r;
}
#else
AI k32 wend(k32 area) {
  if (!WN) return 0;
  if (WN == 1) {
    if (area) NEED(W[0] >= NB, "persistent set");
    return W[0] | ONE;
  }
  if (!WD && (!area || WS >= HB)) return WS;
  k32 h = HC[area];
  NEED(h < HLIM[area], "too many hypotheses");
  HC[area] += (WN + 5) & ~1u;
  k64 b = 0;
  KH[h] = WN;
  for (k32 i = 0; i < WN; i++) {
    k32 t = W[i];
    if (area) NEED(t >= NB, "persistent set");
    KH[h + 3 + i] = t;
    b |= (*N_(t)).bl;
  }
  memcpy(KH + h + 1, &b, 8);
  return h;
}
#endif
AI k32 psets(k32 h, k32 area) {
  if (area && h) {
    if (h & ONE) NEED((h & ~ONE) >= NB, "persistent set");
    else if (h < HB) {
      wstart();
      wset(h);
      return wend(1);
    }
  }
  return h;
}
#ifdef HT_NATIVE_PUBLISH
extern k64 ht_bin_publish(kthm *, k64, k64, k64, k64, k64);
AI void newthm(k32 area, k32 l, k32 r, k32 h) {
  NEED(ht_bin_publish(KT, TC[area], area, l, r, h), "theorem");
  ++TC[area];
}
#else
AI void newthm(k32 area, k32 l, k32 r, k32 h) {
  k32 i = TC[area]++;
  NEED(i < TLIM[area], "too many theorems");
  if (area) NEED(l >= NB && (!r || r >= NB), "persistent theorem");
  KT[i] = (kthm){l, r, h, 0};
}
#endif
AI void newthmn(k32 area, k32 t, k32 h) {
  k32 l = t, r = 0;
  iseq(t, &l, &r);
  newthm(area, l, r, h);
}
AI k32 uni2(k32 a, k32 b, k32 area) {
  if (a == b || !b) return psets(a, area);
  if (!a) return psets(b, area);
  wstart();
  wset(a);
  wset(b);
  return wend(area);
}
/* comb or abs of given children: made, or found where the file says */
AI k32 comb(k32 x, k32 y) {
  ktype *f = KY + KNT[x];
  NEED(f->op == 4 && f->a0 == KNT[y], "application");
  k32 h = hint();
  if (h & 2) {
    k32 t = rr();
    knode *n = N_(t);
    NEED(PK(n) == KCOMB && PA(n) == x && n->b == y, "application");
    return t;
  }
  return mk(h & 1, x, y, f->a1, KCOMB, (*N_(x)).bl | (*N_(y)).bl);
}
AI k32 absn(k32 v, k32 s, k32 ty, k32 keep) {
  k32 h = hint();
  if (h & 2) {
    k32 t = rr();
    knode *n = N_(t);
    NEED(PK(n) == KABS && PA(n) == v && n->b == s, "abstraction");
    return t;
  }
  return mk(h & 1, v, s, ty, KABS, absbl(v, s, keep));
}
AI int isfun(k32 f, k32 a, k32 b) {
  ktype *y = KY + f;
  return y->op == 4 && y->a0 == a && y->a1 == b;
} /* name 2 is "fun" */
#define PERS_ (1u << 31)
#include "kdefs.h"

/* flags in the second word of a step */
#define PERS (1u << 31)
#ifdef HT_NATIVE_PAIRS
AI void pairs(k32 n) {
  more(2ull * n);
  k64 ends = NC[0] | ((k64)NC[1] << 32);
  for (k32 i = 0; i < n; i++) {
    NEED(ht_bin_pair(KN, KNT, match_state, KP[0], KP[1], ends), "pair");
    KP += 2;
  }
}
#else
AI void pairs(k32 n) {
  more(2ull * n);
  for (k32 i = 0; i < n; i++) {
    k32 v = rn(KP[0]), t = rn(KP[1]);
    KP += 2;
    knode *a = N_(v);
    NEED(PK(a) == KVAR && KNT[v] == KNT[t], "pair");
    VM[a->b] = (kval){KST, t};
    BV |= a->bl;
    BT |= (*N_(t)).bl;
    bound(v);
  }
}
#endif
#ifdef KDEBUG
#define GOK(x)                                                                                     \
  do {                                                                                             \
    int o_ = (x);                                                                                  \
    if (!o_) fprintf(stderr, "failed: %s\n", #x);                                                  \
    ok &= o_;                                                                                      \
  } while (0)
#else
#define GOK(x) ok &= (x)
#endif
/* A binder that was passed has a bit in BV or BT. It may still be another
 * variable: it must stay as it is and not be free in the value of another one. */
#ifndef HT_NATIVE_MATCH
static __attribute__((noinline)) int nocapture(void) {
  for (k32 i = 0; i < NPB; i++) {
    k32 v = PB[i];
    if (!((*N_(v)).bl & (BV | BT))) continue;
    kval *x = VM + (*N_(v)).b;
    if (x->st == KST && x->m != v) return 0;
    for (k32 j = 0; j < NBD; j++)
      if (BD[j] != v && kfree(v, VM[(*N_(BD[j])).b].m)) return 0;
  }
  return 1;
}
#endif
#ifdef HT_NATIVE_APPLY
_Static_assert(sizeof(knode) == 16 && sizeof(ktype) == 16 && KCOMB == 3, "apply.S layout");
extern k64 ht_bin_comb(knode *, k32 *, const ktype *, k64, k64, k64);
#endif
AI void kapp(k32 x, k32 y) {
  k32 ar = y >> 31;
#ifdef HT_NATIVE_APPLY
  NEED(ht_bin_comb(KN, KNT, KY, x, y, NC[0] | ((k64)NC[1] << 32)), "application");
  NC[ar]++;
#else
  y = rn(y & ~PERS);
  rn(x);
  ktype *f = KY + KNT[x];
  NEED(f->op == 4 && f->a0 == KNT[y], "application");
  mk(ar, x, y, f->a1, KCOMB, (*N_(x)).bl | (*N_(y)).bl);
#endif
}
/* LEM. The shape says what to expect: 1: an EQ_MP at the end, 2: a mask of
 * variables and maybe pairs, and 4 times: 0 no hypothesis, 1 one that stays,
 * 2 one with a premise, 3 any number, with a word for each. One copy of the
 * code for each shape, so that there is less to decide. */
AI void lemma_step(k32 x, k32 f, k32 shape) {
  const k32 mp = shape & 1, mask = shape & 2, hc = shape >> 2;
  kthm *L = rt(x);
  k32 ar = f >> 31;
#ifdef HT_NATIVE_PAIRS
  bad = 0;
  k64 active = 0;
  if (mask) {
    memcpy(&active, KP, 8);
    KP += 2;
  }
  NEED(ht_bin_begin(match_state, active), "substitution stamp");
  if (mask && (f & 0xffff)) pairs(f & 0xffff);
#else
  KST++;
  bad = 0;
  AV = BT = 0;
  BV = 0;
  NPB = NBD = 0;
  if (mask) {
    memcpy(&BV, KP, 8);
    KP += 2;
    k32 np = f & 0xffff;
    if (np) pairs(np);
  }
#endif
  k32 H = 0, n = 0, one;
  const k32 *e = 0, *q = 0;
  kthm *y;
  if (hc == 0) NEED(!L->h, "lemma");
  else if (hc < 3) NEED(L->h & ONE, "lemma");
  else {
    e = elems(L->h, &n, &one);
    more(n);
    q = KP;
    KP += n;
    wstart();
    for (k32 i = 0; i < n; i++)
      if (q[i] != ~0u) {
        y = rt(q[i]);
        walkc(e[i], y);
        wset(y->h);
      }
  }
  if (hc == 2) {
    y = rt(*KP++);
    walkc(L->h & ~ONE, y);
    H = y->h;
  }
  k32 l = L->l, r = L->r;
  if (mp) {
    y = rt(*KP++);
    if (!r) NEED(split(l, &l, &r), "equation");
    walkc(l, y);
    if (hc == 3) wset(y->h);
    else if (hc == 2) H = uni2(H, y->h, ar);
    else H = y->h;
    l = r;
    r = 0;
    iseq(l, &l, &r);
  }
  k32 nl = build(l), nr = r ? build(r) : 0;
  if (hc == 1) {
    k32 t = build(L->h & ~ONE) | ONE;
    H = mp ? uni2(H, t, ar) : t;
  }
  if (hc == 3) {
    for (k32 i = 0; i < n; i++)
      if (q[i] == ~0u) {
        k32 t = build(e[i]);
        if (!WN) {
          W[0] = t;
          WN = 1;
          WS = t | ONE;
          WD = 0;
        } else wadd(t);
      }
    H = wend(ar);
  } else H = psets(H, ar);
#ifdef HT_NATIVE_MATCH
  NEED(!bad && ht_bin_capture(KN, match_state, walk_space), "lemma");
#else
  NEED(!bad && (!(AV & (BV | BT)) || nocapture()), "lemma");
#endif
  if (r) newthm(ar, nl, nr, H);
  else newthmn(ar, nl, H);
}
#ifdef HT_NATIVE_ABS
extern k64 ht_bin_abs(knode *, k32 *, const ktype *, k64, k64, k64, k64, k32 *);
#endif
#ifdef HT_NATIVE_BASIC
extern k64 ht_bin_basic(const knode *, const k32 *, kthm *, k64, k64, k64);
#endif
AI void kstep(k32 w) {
  k32 x = w >> 5;
  switch (w & 31) {
  case O_COMB: {
    more(2ull * x + 2);
    do {
      k32 a = *KP++;
      kapp(a, *KP++);
    } while (x--);
    return;
  } /* x+1 applications */
  case O_ABS: {
#ifdef HT_NATIVE_ABS
    k32 y = *KP++, ty = *KP++;
    NEED(ht_bin_abs(KN, KNT, KY, x, y, NC[0] | ((k64)NC[1] << 32),
                    ty | ((k64)KNTY << 32), walk_space), "abstraction");
    NC[y >> 31]++;
#else
    k32 y = *KP++, ar = y >> 31, ty = *KP++, keep = ty >> 31;
    ty &= ~PERS;
    y = rn(y & ~PERS);
    rn(x);
    NEED(NK(x) == KVAR && ty < KNTY && isfun(ty, KNT[x], KNT[y]), "abstraction");
    mk(ar, x, y, ty, KABS, absbl(x, y, keep));
#endif
    return;
  }
  case O_LEM: {
    k32 f = *KP++;
    switch (f >> 16 & 31) {
#define SH(n)                                                                                      \
  case n: lemma_step(x, f, n); return;
      SH(0)
      SH(1) SH(2) SH(3) SH(4) SH(5) SH(6) SH(7) SH(8) SH(9) SH(10) SH(11) SH(12) SH(13) SH(14)
          SH(15) default : kfail("lemma");
    }
  }
  case O_LEMS: {
    kthm *L = rt(x);
    k32 f = *KP++, ar = f >> 31, np = f & 0xffff;
#ifdef HT_NATIVE_PAIRS
    NEED(ht_bin_begin(match_state, 0), "substitution stamp");
#else
    KST++;
    BV = BT = 0;
    NBD = 0;
#ifdef HT_NATIVE_GENERAL
    AV = 0;
    NPB = 0;
#endif
#endif
    pairs(np);
    wstart();
    k32 n, one;
    const k32 *e = elems(L->h, &n, &one);
    int ok = 1;
    for (k32 i = 0; i < n; i++) {
      more(1);
      k32 y = *KP++;
      if (y & PERS) {
        y = rn(y & ~PERS);
        GOK(gwalk(e[i], y, 0, 0));
        wadd(y);
        WD = 1;
      } else {
        kthm *Y = rt(y);
        GOK(gwalkc(e[i], Y));
        wset(Y->h);
      }
    }
    k32 l = L->l, r = L->r;
    if (f & 1 << 29) {
      kthm *y = rt(*KP++);
      if (!r) { /* the file gives the equation */
        k32 q = rn(*KP++), t = rn(*KP++);
        NEED(ok && gwalk(l, q, 0, 0) && iseq(q, &l, &r) && isterm(t, y->l, y->r) &&
                 kaeq(l, t, 0, 0),
             "equation");
        wset(y->h);
        WD = 1;
        k32 h = wend(ar);
        newthmn(ar, r, h);
        return;
      }
      GOK(gwalkc(l, y));
      wset(y->h);
      l = r;
      r = 0;
      iseq(l, &l, &r);
    }
    k32 nl = rn(*KP++);
    GOK(gwalk(l, nl, 0, 0));
    k32 nr = 0;
    if (r) {
      nr = rn(*KP++);
      GOK(gwalk(r, nr, 0, 0));
    }
    NEED(ok, "lemma");
    WD = 1;
    k32 h = wend(ar);
    if (r) newthm(ar, nl, nr, h);
    else newthmn(ar, nl, h);
    return;
  }
  case O_EQ: {
    kthm *a = rt(x);
    k32 y = *KP++, ar = y >> 31;
    kthm *b = rt(y & ~PERS);
    NEED(a->r && b->r, "equation");
    k32 l = comb(a->l, b->l), r = a->l == a->r && b->l == b->r ? l : comb(a->r, b->r);
    newthm(ar, l, r, uni2(a->h, b->h, ar));
    return;
  }
  case O_FUN: {
    kthm *a = rt(x);
    k32 v = *KP++, ar = v >> 31, ty = *KP++, keep = ty >> 31;
    ty &= ~PERS;
    v = rn(v & ~PERS);
    NEED(a->r && NK(v) == KVAR && ty < KNTY && isfun(ty, KNT[v], KNT[a->l]), "abstraction");
    if (setbl(a->h) & (*N_(v)).bl) {
      k32 n, one;
      const k32 *e = elems(a->h, &n, &one);
      for (k32 i = 0; i < n; i++) NEED(!kfree(v, e[i]), "free variable");
    }
    k32 l = absn(v, a->l, ty, keep), r = a->l == a->r ? l : absn(v, a->r, ty, keep);
    newthm(ar, l, r, psets(a->h, ar));
    return;
  }
  case O_TRANS: {
    kthm *a = rt(x);
    k32 y = *KP++, ar = y >> 31;
    kthm *b = rt(y & ~PERS);
    NEED(a->r && b->r && (a->r == b->l || kaeq(a->r, b->l, 0, 0)), "transitivity");
    newthm(ar, a->l, b->r, uni2(a->h, b->h, ar));
    return;
  }
  case O_DED: {
    kthm *a = rt(x);
    k32 y = *KP++, ar = y >> 31;
    kthm *b = rt(y & ~PERS);
    k32 p = rn(*KP++), q = *KP++, al = q >> 31;
    q = rn(q & ~PERS);
    NEED(isterm(p, a->l, a->r) && isterm(q, b->l, b->r), "deduction");
    wstart();
    k32 n, one;
    const k32 *e = elems(a->h, &n, &one);
    for (k32 i = 0; i < n; i++)
      if (e[i] != q && !(al && kaeq(e[i], q, 0, 0))) wadd(e[i]);
    e = elems(b->h, &n, &one);
    for (k32 i = 0; i < n; i++)
      if (e[i] != p && !(al && kaeq(e[i], p, 0, 0))) wadd(e[i]);
    WD = 1;
    k32 h = wend(ar);
    newthm(ar, p, q, h);
    return;
  }
#ifdef HT_NATIVE_BASIC
  case O_REFL:
  case O_ASM:
  case O_BETA: {
    k32 ar = *KP++ >> 31;
    NEED(ht_bin_basic(KN, KNT, KT, x | ((k64)(w & 31) << 32), NC[0] | ((k64)NC[1] << 32),
                      TC[ar] | ((k64)ar << 32)), "basic inference");
    ++TC[ar];
    return;
  }
#else
  case O_REFL: {
    k32 ar = *KP++ >> 31;
    rn(x);
    newthm(ar, x, x, 0);
    return;
  }
  case O_ASM: {
    k32 ar = *KP++ >> 31;
    rn(x);
    NEED(KNT[x] == 0, "assumption");
    if (ar) NEED(x >= NB, "persistent set");
    newthmn(ar, x, x | ONE);
    return;
  }
  case O_BETA: {
    k32 ar = *KP++ >> 31;
    rn(x);
    knode *n = N_(x), *f = N_(PA(n));
    NEED(PK(n) == KCOMB && PK(f) == KABS && PA(f) == n->b, "beta");
    newthm(ar, x, f->b, 0);
    return;
  }
#endif
  case O_RESET:
    NC[0] = 1;
    TC[0] = 0;
    HC[0] = 2;
    return;
  default: krare(w);
  }
}
#ifdef KTIME
#include <x86intrin.h>
static k64 KCY[64], KCN[64];
#define TIMED(x)                                                                                   \
  do {                                                                                             \
    k64 t_ = __rdtsc();                                                                            \
    int c_ = w & 31;                                                                               \
    if (c_ == O_LEM) c_ = 32 + (*KP >> 16 & 15);                                                   \
    x;                                                                                             \
    KCY[c_] += __rdtsc() - t_;                                                                     \
    KCN[c_]++;                                                                                     \
  } while (0)
#else
#define TIMED(x) x
#endif
/* Every PFN steps: lines that will be used soon. Any list is fine. */
#define PFN 8
AI void kprefetch(void) {
  if (KFEND - KF < KMIN && WF.left) kslide(&WF, &KF, &KFEND);
  if (KF == KFEND) return;
  k32 n = *KF++;
  while (n > KFEND - KF && WF.left) kappend(&WF, &KFEND);
  NEED(n <= KFEND - KF, "prefetch");
  static k8 *base[4];
  if (!base[0]) {
    base[0] = (k8 *)KN;
    base[1] = (k8 *)KT;
    base[2] = (k8 *)KH;
    base[3] = (k8 *)KNT;
  }
  while (n--) {
    k32 w = *KF++;
    __builtin_prefetch(base[w >> 30] + ((k64)(w << 2) << 4));
  }
}
static void krun(void) {
  k32 c = 0;
  for (;;) {
    if (KPEND - KP < KMIN && WP.left) kslide(&WP, &KP, &KPEND);
    if (KP == KPEND) break;
    if (!(c++ % PFN)) kprefetch();
    k32 w = *KP++;
    TIMED(kstep(w));
    NEED(KP <= KPEND && KR <= KREND && KB <= KBEND, "end of a section");
  }
  NEED(KFINAL != ~0u, "no theorem");
}
#endif
