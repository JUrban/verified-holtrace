/* Integration harness for the six separately verified payloads. The C
   dispatch is only for testing. This deliberately skips inference lines. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint64_t word;
typedef struct { word key,prev; } record;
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
