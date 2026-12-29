/* Compare the six separately verified payloads called from C with
   assembly dispatch. Both paths deliberately skip inference lines. */
#include "../src/layout.h"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
typedef struct ht_record record;
typedef struct { word id,count; } ids;
extern const unsigned char ht_class_data[512];
extern ids tyvar_test(const char *,word,record *,word,word,word *,
                      word,word,record *,word,word,word *,word *,word *);
extern ids ht_constructor(const char *,word,const unsigned char *,word,word,word,
                          word,word,record *,word,word,word *,word *);
extern word ht_constant(const char *,word,const unsigned char *,word,const word *,word,
                        word *,word,word,record *,word,word,word *,const record *);
extern word variable_test(const char *,word,const unsigned char *,word,const word *,word,
                          word *,word,word,record *,word,word,word *,
                          record *,word,word,word *,word *);
typedef word extend(const char *,word,const unsigned char *,word,const word *,word,word *,
                    const record *,record *,word,word,word *,word);
extern extend ht_extend_comb,ht_extend_abs;

enum { N = 32 };
static word nn,nt,nm,ntys,ntms;
static word *names,*types,*terms;
static word tys[N],tms[N];
static record symbols[N],ts[N],ms[N];

static int declare(char op, const char *p, size_t n) {
    ids r;
    word count;
    switch (op) {
    case 'a':
        r = tyvar_test(p,n,symbols,nn,N,names,ntys,N,ts,nt,N,types,tys,&nn);
        break;
    case 'b':
        r = ht_constructor(p,n,ht_class_data,0,0,0,ntys,N,ts,nt,N,types,tys);
        break;
    case 'c':
        count = ht_constant(p,n,ht_class_data,ntys,tys,0,tms,ntms,N,ms,nm,N,terms,ts);
        goto term;
    case 'd':
        count = variable_test(p,n,ht_class_data,ntys,tys,0,tms,ntms,N,ms,nm,N,terms,
                              symbols,nn,N,names,&nn);
        goto term;
    case 'e':
    case 'f':
        count = (op == 'e' ? ht_extend_comb : ht_extend_abs)
            (p,n,ht_class_data,ntys,tys,ntms,tms,ts,ms,nm,N,terms,N);
        goto term;
    default:
        abort();
    }
    if (!r.id) return 0;
    assert(tys[ntys++] == r.id);
    nt = r.count;
    return 1;
term:
    if (!count) return 0;
    nm = count;
    ++ntms;
    return 1;
}

static word pack(word tag,word a,word b) {
    return (tag<<62)|(a<<31)|b;
}


/* Test the assembly driver and dispatch on a second set of arrays.
   The callback counts records outside a-f. It checks no theorem. */
extern word drive_declarations(const char *,size_t,struct ht_declarations *);
static size_t skipped,finished;
word declaration_test_other(const char *p, size_t n, word op, struct ht_declarations *ctx) {
    (void)p;
    assert(ctx && ctx->classes == ht_class_data);
    if (!op) {
        assert(!n && !finished);
        ++finished;
    } else {
        assert(op < 127 && op >= 32 && !strchr("abcdef",op));
        ++skipped;
    }
    return 1;
}

static struct ht_pool make_pool(void) {
    struct ht_pool p = {calloc(N,sizeof(record)),0,N,calloc(1u<<24,8)};
    assert(p.records && p.heads);
    return p;
}
static void release_pool(struct ht_pool p) {
    free(p.records);
    free(p.heads);
}

static void check_dispatch(const char *buf, size_t n, int good, word type_limit, word term_limit) {
    word a[N]={0}, b[N]={0};
    struct ht_declarations state = {
        make_pool(),make_pool(),make_pool(),{a,0,type_limit},{b,0,term_limit},ht_class_data
    };
    skipped = finished = 0;
    assert(drive_declarations(buf,n,&state) == (word)good);
    assert(finished == (word)good);
    if (good) {
        assert(skipped == 23);
        assert(state.names.used == nn && state.types.used == nt && state.terms.used == nm);
        assert(state.tys.used == ntys && state.tms.used == ntms);
        assert(!memcmp(state.names.records,symbols,nn*sizeof(record)));
        assert(!memcmp(state.types.records,ts,nt*sizeof(record)));
        assert(!memcmp(state.terms.records,ms,nm*sizeof(record)));
        assert(!memcmp(a,tys,sizeof a) && !memcmp(b,tms,sizeof b));
    }
    assert(state.tys.used <= type_limit && state.tms.used <= term_limit);
    release_pool(state.names);
    release_pool(state.types);
    release_pool(state.terms);
}

static void run_dispatch(void) {
    char buf[512];
    FILE *f = fopen("tests/pure.50","rb");
    assert(f);
    size_t n = fread(buf,1,sizeof buf,f);
    assert(feof(f) && !fclose(f));
    check_dispatch(buf,n,1,ntys,ntms);
    check_dispatch(buf,n,0,ntys-1,ntms);
    check_dispatch(buf,n,0,ntys,ntms-1);
    /* Replace each declaration by its bare opcode in an otherwise valid file. */
    size_t mutations = 0;
    for (size_t i = 11; i < n;) {
        char *lf = memchr(buf+i,'\n',n-i);
        assert(lf && lf > buf+i);
        if (strchr("abcdef",buf[i])) {
            char changed[sizeof buf];
            memcpy(changed,buf,i+1);
            size_t tail = buf+n-lf;
            memcpy(changed+i+1,lf,tail);
            check_dispatch(changed,i+1+tail,0,N,N);
            ++mutations;
        }
        i = lf-buf+1;
    }
    assert(mutations == 27);
}

int main(void) {
    names = calloc(1u<<24,8);
    types = calloc(1u<<24,8);
    terms = calloc(1u<<24,8);
    assert(names && types && terms);
    FILE *f = fopen("tests/pure.50","r");
    assert(f);
    char line[256];
    while (fgets(line,sizeof line,f)) {
        size_t n = strlen(line);
        assert(n >= 2 && line[n-1] == '\n');
        if (strchr("abcdef",line[0]))
            assert(declare(line[0],line+1,n-2));
    }
    assert(feof(f) && !fclose(f));
    assert(nn == 3 && nt == 8 && ntys == 8 && nm == 19 && ntms == 19);
    const word keys[] = {
        pack(1,0,1),pack(0,2,1),pack(2,1,2),pack(2,3,2),
        pack(1,0,2),pack(0,2,2),pack(2,5,6),pack(2,7,6),
        pack(0,3,2),pack(2,5,9),pack(2,10,9),pack(1,0,5),
        pack(3,9,9),pack(2,12,13),pack(2,14,13),pack(2,13,9),
        pack(2,5,16),pack(2,17,16),pack(2,17,9)
    };
    const word type_ids[] = {4,1,3,2,6,2,5,2,2,5,2,8,5,7,2,2,5,2,2};
    for (word i = 0; i < ntms; ++i) {
        assert(ms[i].key == keys[i]);
        assert(tms[i] == (((i+1)<<32)|type_ids[i]));
    }
    run_dispatch();
    assert(declare('b',"2 2 0fun",8));
    assert(declare('c',"!@",2));
    assert(ms[19].key == pack(1,1,1) && tms[19] == ((UINT64_C(20)<<32)|9));
    assert(declare('c',"8@",2) && tms[20] == tms[19] && nm == 20);
    const char *invalid[] = {"","!","!=","!@@","!x","! @","0=","3@","1@","-A=","9@"};
    for (size_t i = 0; i < sizeof invalid / sizeof *invalid; ++i)
        assert(!declare('c',invalid[i],strlen(invalid[i])));
    assert(!tms[21]);
    free(names);
    free(types);
    free(terms);
    puts("PASS: all a-f declarations in pure.50, exact term keys and type slots, choice and mutations");
}
