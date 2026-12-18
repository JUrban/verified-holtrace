/* Development adapter to the general driver. Input, memory preparation,
   reporting, and the integration between x86 contracts remain unaudited. */
#include "claims.h"
#include <stdio.h>
#include <stdlib.h>

extern uint64_t ht_unary(const unsigned char *,uint64_t,struct ht_claims *);
extern const unsigned char ht_class_data[512];

static void *allocate(size_t n, size_t width) {
    void *p=calloc(n,width);
    if (!p) exit(111);
    return p;
}
static struct ht_pool pool(size_t n) {
    return (struct ht_pool){
        allocate(n,sizeof(struct ht_record)),0,n,allocate(1u<<24,sizeof(uint64_t))
    };
}
static struct ht_slots slots(size_t n) {
    return (struct ht_slots){allocate(n,sizeof(uint64_t)),0,n};
}

int main(void) {
    /* Fixed limit for this small, one-shot development executable. */
    const size_t max_bytes=1u<<24;
    unsigned char *data=allocate(max_bytes+1,1);
    size_t size=fread(data,1,max_bytes+1,stdin);
    if (ferror(stdin) || size>max_bytes || !feof(stdin)) return 111;
    size_t n=size+1;
    struct ht_claims s={
        .rules.decl={pool(n),pool(n),pool(n),slots(n),slots(n),ht_class_data},
        .cells=allocate(n,sizeof(uint64_t)),.room=n,
        .ends=allocate(n+1,sizeof(uint64_t)),.limit=n
    };
    if (ht_unary(data,size,&s)!=1) return 100;
    if (puts("accepted |- (\\p:bool. p) p = p")<0 || fflush(stdout)) return 111;
    return 0;
}
