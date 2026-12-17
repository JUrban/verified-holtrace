/* Check the physical operands delivered by the x86 prefix to each claim.
   This observer deliberately skips proof checking. No theorem is exported. */
#include "../src/rules.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
extern const unsigned char ht_class_data[512];
extern word drive_fixed(const char *,size_t,struct ht_rules *);

static const struct { word tag, left, right; } want[] = {
    {'R',1,0}, {'T',0,0}, {'S',0,0}, {'F',8,2}, {'E',3,2}, {'B',15,0},
    {'V',4,5}, {'U',8,0}, {'P',2,7}, {'Z',8,7}, {'V',6,9}
};
static int finished;

word fixed_test_other(const char *p, size_t n, word op, struct ht_rules *s) {
    (void)p;
    assert(op < 127 && (!op || !strchr("abcdefRBUEPVZF",op)));
    if (!op) {
        assert(!n && !finished);
        ++finished;
        return s->pending == 0;
    }
    if (op == 'S' || op == 'T') {
        assert(!s->pending);
        s->pending = op;
        s->left = s->right = 0;
        return 1;
    }
    if (op == 't') {
        assert(s->nthms < sizeof want/sizeof *want);
        assert(s->pending == want[s->nthms].tag);
        assert(s->left == want[s->nthms].left);
        assert(s->right == want[s->nthms].right);
        ++s->nthms;
        s->pending = 0;
        return 1;
    }
    return op == '/';
}

static struct ht_pool pool(void) {
    struct ht_pool p = {calloc(32,sizeof *p.records),0,32,calloc(1u<<24,8)};
    assert(p.records && p.heads);
    return p;
}

static void drop(struct ht_pool p) {
    free(p.records);
    free(p.heads);
}

static void check(const char *buf, size_t n, word good) {
    word tys[32],tms[32];
    struct ht_rules s = {
        .decl = {pool(),pool(),pool(),{tys,0,32},{tms,0,32},ht_class_data}
    };
    finished = 0;
    assert(drive_fixed(buf,n,&s) == good);
    assert(finished == (int)good);
    if (good) {
        assert(s.nthms == 11 && s.decl.tys.used == 8 && s.decl.tms.used == 19);
        assert(!s.pending);
    }
    drop(s.decl.names);
    drop(s.decl.types);
    drop(s.decl.terms);
}

int main(void) {
    char buf[512];
    FILE *f = fopen("tests/pure.50","rb");
    assert(f);
    size_t n = fread(buf,1,sizeof buf,f);
    assert(feof(f) && !fclose(f));
    check(buf,n,1);
    /* Each fixed-arity line must consume exactly its operands, and the
       handler must reject a second inference while a claim is pending. */
    size_t seen = 0;
    for (size_t i = 11; i < n;) {
        char *lf = memchr(buf+i,'\n',n-i);
        assert(lf && lf > buf+i);
        size_t k = (size_t)(lf-buf);
        if (strchr("RBUEPVZF",buf[i])) {
            char tmp[1024];
            memcpy(tmp,buf,k);
            tmp[k-1] = '\n';
            check(tmp,k,0);
            tmp[k-1] = buf[k-1];
            tmp[k] = '!';
            tmp[k+1] = '\n';
            check(tmp,k+2,0);
            tmp[k] = '\n';
            memcpy(tmp+k+1,buf+i,k+1-i);
            check(tmp,k+1+k+1-i,0);
            ++seen;
        }
        i = k+1;
    }
    assert(seen == 9);
    puts("PASS: fixed-arity queue, absolute operands at 9 claims and 27 invalid prefixes");
}
