/* Check the physical operands delivered by the x86 prefix to each claim.
   This observer deliberately skips proof checking. No theorem is exported. */
#include "../src/inst.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
extern const unsigned char ht_class_data[512];
extern word drive_fixed(const char *,size_t,struct ht_inst *);

static const struct { word tag, left, right; } want[] = {
    {'R',1,0}, {'T',0,0}, {'S',1,0}, {'F',8,2}, {'E',3,2}, {'B',15,0},
    {'V',4,5}, {'U',8,0}, {'P',2,7}, {'Z',8,7}, {'V',6,9}
};
static int finished;
static size_t words = 2;
static const word type_pairs[] = {0,1,1,0};
static const word term_pairs[] = {5,8,8,5};

word fixed_test_other(const char *p, size_t n, word op, struct ht_inst *q) {
    struct ht_rules *s = &q->core.rules;
    (void)p;
    assert(op < 127 && (!op || !strchr("abcdefRBUEPVZFST",op)));
    if (!op) {
        assert(!n && !finished);
        ++finished;
        return s->pending == 0;
    }
    if (op == 't') {
        assert(s->nthms < sizeof want/sizeof *want);
        assert(s->pending == want[s->nthms].tag);
        assert(s->left == want[s->nthms].left);
        assert(s->right == want[s->nthms].right);
        if (s->pending == 'S' || s->pending == 'T') {
            assert(q->used == words);
            const word *pair = s->pending == 'S' ? term_pairs : type_pairs;
            assert(!memcmp(q->ids,pair,words*sizeof *pair));
        } else {
            assert(!q->used);
        }
        q->used = 0;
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

static void check_size(const char *buf, size_t n, word good, word capacity) {
    word tys[32],tms[32];
    word ids[5] = {0};
    assert(capacity <= 4);
    ids[capacity] = UINT64_MAX;
    struct ht_inst q = {
        .core.rules.decl = {pool(),pool(),pool(),{tys,0,32},{tms,0,32},ht_class_data},
        .ids = ids, .capacity = capacity
    };
    finished = 0;
    assert(drive_fixed(buf,n,&q) == good);
    assert(ids[capacity] == UINT64_MAX);
    struct ht_rules s = q.core.rules;
    assert(finished == (int)good);
    if (good) {
        assert(s.nthms == 11 && s.decl.tys.used == 8 && s.decl.tms.used == 19);
        assert(!s.pending);
    }
    drop(s.decl.names);
    drop(s.decl.types);
    drop(s.decl.terms);
}

static void check(const char *buf, size_t n, word good) {
    check_size(buf,n,good,words);
}

int main(void) {
    char buf[512];
    FILE *f = fopen("tests/pure.50","rb");
    assert(f);
    size_t n = fread(buf,1,sizeof buf,f);
    assert(feof(f) && !fclose(f));
    check(buf,n,1);
    check_size(buf,n,0,1);
    /* Each inference line must consume exactly its operands, and the
       handler must reject a second inference while a claim is pending. */
    size_t seen = 0;
    for (size_t i = 11; i < n;) {
        char *lf = memchr(buf+i,'\n',n-i);
        assert(lf && lf > buf+i);
        size_t k = (size_t)(lf-buf);
        if (strchr("RBUEPVZFST",buf[i])) {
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
            if (buf[i] == 'S' || buf[i] == 'T') {
                memcpy(tmp,buf,k+1);
                tmp[i+1] = ')';    /* Invalid theorem. */
                check(tmp,k+1,0);
                tmp[i+1] = '!';
                tmp[i+2] = ')';    /* Invalid type or term. */
                check(tmp,k+1,0);
                tmp[i+1] = '\n';   /* Missing theorem. */
                check(tmp,i+2,0);
            }
            ++seen;
        }
        i = k+1;
    }
    assert(seen == 11);
    /* Zero pairs and two distinct pairs in sequence, still with declarations
       intervening before t. The observer only checks queue representation. */
    for (words = 0; words <= 4; words += 4) {
        char tmp[1024];
        size_t used = 0;
        for (size_t i = 0; i < n;) {
            size_t end = (size_t)((char *)memchr(buf+i,'\n',n-i)-buf);
            if (buf[i] == 'S' || buf[i] == 'T') {
                tmp[used++] = buf[i];
                tmp[used++] = '!';
                if (words) {
                    memcpy(tmp+used,buf[i] == 'S' ? "$!!$" : "$##$",4);
                    used += 4;
                }
                tmp[used++] = '\n';
            } else {
                memcpy(tmp+used,buf+i,end+1-i);
                used += end+1-i;
            }
            i = end+1;
        }
        check(tmp,used,1);
        if (words) check_size(tmp,used,0,3);
    }
    puts("PASS: all ten rule queues, 11 claims, 0 to 2 pairs, 39 invalid prefixes and capacity guards");
}
