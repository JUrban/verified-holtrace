/* Development oracle for the x86 claim path. This C callback is outside
   the proof. Use only on the small fixtures in this test. */
#include "../src/claims.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
typedef struct ht_claims state;
extern const unsigned char ht_class_data[512];
extern word drive_claims(const char *,size_t,state *);
extern word ht_unary(const char *,size_t,state *);
extern word drive_rb(const char *,size_t,state *);
extern word drive_assume(const char *,size_t,state *);
extern word drive_target(const char *,size_t,state *);
static word (*run)(const char *,size_t,state *);

static word key(const struct ht_pool *pool, word id) {
    assert(id && id <= pool->used);
    return pool->records[id-1].key;
}
static word node(const state *s, word id) { return key(&s->rules.decl.terms,id); }
static word tag(word v) { return v>>62; }
static word left(word v) { return (v>>31)&0x7fffffff; }
static word right(word v) { return v&0x7fffffff; }
static word slot(const state *s, word i) {
    assert(i < s->rules.decl.tms.used);
    return s->rules.decl.tms.words[i];
}
static word term(const state *s, word i) { return slot(s,i)>>32; }
static int boolean(const state *s, word i) {
    return key(&s->rules.decl.types,(uint32_t)slot(s,i)) == 0;
}
static int equation(const state *s, word t, word *l, word *r) {
    word a=node(s,t);
    if (tag(a)!=2) return 0;
    word b=node(s,left(a));
    if (tag(b)!=2) return 0;
    word c=node(s,left(b));
    if (tag(c)!=1 || left(c)) return 0;
    *l=right(b);
    *r=right(a);
    return 1;
}

struct bind { word a,b; const struct bind *prev; };
static int alpha(const state *s, word x, word y, const struct bind *env) {
    if (!env && x==y) return 1;
    word a=node(s,x), b=node(s,y);
    if (tag(a)!=tag(b)) return 0;
    switch (tag(a)) {
    case 0:
        for (;env;env=env->prev)
            if (x==env->a || y==env->b) return x==env->a && y==env->b;
        return x==y;
    case 1: return x==y;
    case 2: return alpha(s,left(a),left(b),env) && alpha(s,right(a),right(b),env);
    default: {
        struct bind pair={left(a),left(b),env};
        return right(node(s,pair.a))==right(node(s,pair.b)) &&
               alpha(s,right(a),right(b),&pair);
    }
    }
}
static int same(const state *s, word x, word y) { return alpha(s,x,y,NULL); }
static int free_in(const state *s, word x, word t) {
    word v=node(s,t);
    if (tag(v)==3) return left(v)!=x && free_in(s,x,right(v));
    if (tag(v)==2) return free_in(s,x,left(v)) || free_in(s,x,right(v));
    return x==t;
}

struct span { word start,stop; };
static struct span hypotheses(const state *s, word i) {
    assert(i <= s->rules.nthms && i < s->limit);
    word start=s->ends[i],end=s->ends[i+1];
    assert(start < end && end <= s->room);
    return (struct span){start,end-1};
}
static word at(const state *s, word j) { return term(s,s->cells[j]); }
static int has(const state *s, struct span h, word t) {
    for (word i=h.start;i<h.stop;i++) if (same(s,at(s,i),t)) return 1;
    return 0;
}
static int keep(const state *s, word x, word omit) {
    return !omit || !same(s,x,omit);
}
static int included(const state *s, struct span from, word omit, struct span to) {
    for (word i=from.start;i<from.stop;i++) {
        word t=at(s,i);
        if (keep(s,t,omit) && !has(s,to,t)) return 0;
    }
    return 1;
}
static int match(const state *s, struct span h, struct span a, word x, struct span b, word y) {
    if (!included(s,a,x,h) || !included(s,b,y,h)) return 0;
    for (word i=h.start;i<h.stop;i++) {
        word t=at(s,i);
        if (!(keep(s,t,x) && has(s,a,t)) && !(keep(s,t,y) && has(s,b,t))) return 0;
    }
    return 1;
}

/* The fixed goal checks literal variable and binder identity. */
static int goal(const state *s) {
    struct span h=hypotheses(s,s->rules.nthms-1);
    word redex,p;
    if (h.start!=h.stop || !equation(s,at(s,h.stop),&redex,&p)) return 0;
    word v=node(s,p),c=node(s,redex);
    if (tag(v)!=0 || key(&s->rules.decl.names,left(v))!='p' ||
        key(&s->rules.decl.types,right(v))!=0 || tag(c)!=2 || right(c)!=p) return 0;
    word f=node(s,left(c));
    return tag(f)==3 && left(f)==p && right(f)==p;
}
word validate(state *s, word is_claim) {
    assert(run!=drive_rb || (is_claim && s->rules.pending!='R' &&
                             s->rules.pending!='B' && s->rules.pending!='U'));
    assert(run!=drive_assume || (is_claim && s->rules.pending!='U'));
    if (!is_claim) return goal(s);
    word op=s->rules.pending, i=s->rules.left, j=s->rules.right;
    struct span h=hypotheses(s,s->rules.nthms);
    for (word k=h.start;k<=h.stop;k++)
        if (!boolean(s,s->cells[k]) ||
            (k<h.stop && has(s,(struct span){h.start,k},at(s,k)))) return 0;
    word q=at(s,h.stop),l=0,r=0;
    if (op!='U' && op!='P' && !equation(s,q,&l,&r)) return 0;
    if (op=='R' || op=='U' || op=='B') {
        word x=term(s,i);
        if (op=='U') return h.start+1==h.stop && same(s,x,at(s,h.start)) && same(s,x,q);
        if (h.start!=h.stop || !same(s,l,x)) return 0;
        if (op=='R') return same(s,r,x);
        word c=node(s,x);
        if (tag(c)!=2) return 0;
        word f=node(s,left(c));
        return tag(f)==3 && left(f)==right(c) && same(s,r,right(f));
    }
    struct span b=hypotheses(s,j);
    word v=at(s,b.stop),aa,ab,ba,bb;
    if (op=='F') {
        word x=term(s,i),z=node(s,x),m=node(s,l),n=node(s,r);
        if (tag(z) || !equation(s,v,&ba,&bb) || tag(m)!=3 || tag(n)!=3 ||
            right(z)!=right(node(s,left(m))) || right(z)!=right(node(s,left(n)))) return 0;
        for (word k=b.start;k<b.stop;k++) if (free_in(s,x,at(s,k))) return 0;
        return alpha(s,ba,right(m),&(struct bind){x,left(m),NULL}) &&
               alpha(s,bb,right(n),&(struct bind){x,left(n),NULL}) &&
               match(s,h,b,0,(struct span){0,0},0);
    }
    struct span a=hypotheses(s,i);
    word u=at(s,a.stop);
    if (op=='Z') return same(s,l,u) && same(s,r,v) && match(s,h,a,v,b,u);
    if (!equation(s,u,&aa,&ab) || !match(s,h,a,0,b,0)) return 0;
    if (op=='P') return same(s,aa,v) && same(s,ab,q);
    if (!equation(s,v,&ba,&bb)) return 0;
    if (op=='V') return same(s,ab,ba) && same(s,aa,l) && same(s,bb,r);
    if (op!='E') return 0;
    word m=node(s,l),n=node(s,r);
    return tag(m)==2 && tag(n)==2 && same(s,left(m),aa) && same(s,right(m),ba) &&
           same(s,left(n),ab) && same(s,right(n),bb);
}

enum { N=64 };
static struct ht_pool pool(void) {
    struct ht_pool p={calloc(N,sizeof *p.records),0,N,calloc(1u<<24,8)};
    assert(p.records && p.heads);
    return p;
}
static void release(struct ht_pool p) { free(p.records); free(p.heads); }
static void check(const char *text, word capacity, word count, word expected, word accepted) {
    word types[N],terms[N],cells[N+1],ends[N+2]={0};
    assert(capacity<=N && count<=N);
    cells[capacity]=ends[count+1]=UINT64_MAX;
    state s={
        .rules.decl={pool(),pool(),pool(),{types,0,N},{terms,0,N},ht_class_data},
        .cells=cells,.room=capacity,.ends=ends,.limit=count
    };
    word result=run(text,strlen(text),&s);
    if (result!=expected || s.rules.nthms!=accepted) {
        fprintf(stderr,"got %lu at %lu, wanted %lu at %lu\n%s",result,s.rules.nthms,expected,accepted,text);
        abort();
    }
    assert(cells[capacity]==UINT64_MAX && ends[count+1]==UINT64_MAX);
    assert(!ends[0] && ends[accepted]<=capacity);
    for (word i=0;i<accepted;i++) assert(ends[i]<ends[i+1]);
    release(s.rules.decl.names);
    release(s.rules.decl.types);
    release(s.rules.decl.terms);
}
static void fixture(const char *file, char *out) {
    FILE *f=fopen(file,"rb");
    assert(f);
    size_t len=fread(out,1,512,f);
    assert(feof(f) && !fclose(f));
    out[len]=0;
}
static void change(const char *text, const char *before, const char *after, word accepted) {
    char buf[1024];
    const char *p=strstr(text,before);
    assert(p && !strstr(p+1,before));
    int n=snprintf(buf,sizeof buf,"%.*s%s%s",(int)(p-text),text,after,p+strlen(before));
    assert(n>0 && n<(int)sizeof buf);
    check(buf,N,N,0,accepted);
}
static void suite(void) {
    char text[1024];
    fixture("tests/derive.50",text); check(text,N,N,1,5);
    fixture("tests/refl.50",text); check(text,N,N,1,3);
    fixture("tests/order.50",text); check(text,N,N,0,3);
    change(text,"t$!#","t!#",2);
    change(text,"t$!#","t$$!#",2);
    fixture("tests/alpha.50",text); check(text,N,N,0,run==drive_rb ? 0 : 1);
    change(text,"f#!!","f#@!",0);
    fixture("tests/pure.50",text); check(text,N,N,0,1);
    check("HOLTrace 1\n",N,N,0,0);
    check("HOLTrace 1\nt!\n",N,N,0,0);
    /* U produces p=p |- p=p. F must reject the otherwise matching
       lambda equation because p is free in the assumption. */
    check("HOLTrace 1\nb0bool\nb2!!fun\nb2@!fun\nc!=\nd#p\ne@@!\ne#!@\n"
          "U!\nt!!\nF#!\nb2@#fun\nb2#!fun\nc!=\nf$$$\ne@@!\ne%!@\nt%!\n",N,N,0,1);
    check("HOLTrace 1\nb0bool\nd!p\nd!p\nU!\nt@@\n",N,N,0,1);
    check("HOLTrace 1\nb0ind\nd!p\nU!\nt!!\n",N,N,0,0);
    check("HOLTrace 1\nb0bool\nd!p\nd!q\nU!\nt@!\n",N,N,0,0);
    check("HOLTrace 1\nb0bool\nd!p\nd!q\nU!\nt!@\n",N,N,0,0);
    check("HOLTrace 1\nb0bool\nd!p\nU!\nt!!!\n",N,N,0,0);
    fixture("tests/eight.50",text);
    check(text,11,9,1,9);
    check(text,10,9,0,8);
    check(text,11,8,0,8);
    check(text,0,9,0,0);
    check(text,11,0,0,0);
    change(text,"R!","R@",0);
    change(text,"F#!","F!!",1);
    change(text,"E!@","E@!",2);
    change(text,"B#","B!",3);
    change(text,"V@!","V!@",4);
    change(text,"U1","U0",5);
    change(text,"P^!","P!^",6);
    change(text,"Z!@","Z!#",7);
    change(text,"t1 1\nP","t1\nP",5);
    change(text,"V$!\nt!","V$!\nt",8);
    change(text,"V$!\nt!","V$!\ntV",8);
    change(text,"V$!\nt!","V$!\nt! ",8);
    change(text,"V$!\nt!","V$!\nt!\nR!",9);
    change(text,"V$!\nt!","V$!\nt!\nt!",9);
    change(text,"V$!\nt!","V$!\nt!\n/!name",9);
    change(text,"d#p","d#q",9);
    change(text,"d#p","d#pp",9);
}
static void unary_suite(void) {
    char text[1024];
    fixture("tests/unary.50",text);
    check(text,4,3,1,3);
    check(text,3,3,0,2);
    check(text,4,2,0,2);
    change(text,"U&","U#",0);
    change(text,"R&","R#",1);
    change(text,"t%","t%%",1);
    change(text,"t%","t&",1);
    change(text,"t%","t!",1);
    change(text,"B#","B&",2);
    change(text,"B#\nt!","B#\nt%",2);
    change(text,"d#p","d#q",3);
    fixture("tests/eight.50",text);
    check(text,N,N,0,1);
    fixture("tests/derive.50",text);
    check(text,N,N,0,1);
    fixture("tests/refl.50",text);
    check(text,N,N,0,2);
    fixture("tests/alpha.50",text);
    check(text,N,N,0,0);
}
int main(void) {
    run=drive_claims;
    suite();
    run=drive_target;
    suite();
    run=drive_assume;
    suite();
    run=drive_rb;
    suite();
    run=ht_unary;
    unary_suite();
    puts("PASS: x86 U R B and EOF with no oracle, five additional rules with C oracle");
}
