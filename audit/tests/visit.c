/* Exercise the control flow without relying on type checking. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
typedef uint64_t u64;
extern u64 try_visit(u64, const u64 *, const u64 *, const u64 *, const u64 *);

static u64 graph[393272][2], slots[393272], used;
static u64 put(u64 tag, u64 a, u64 b) {
    ++used;
    graph[used-1][0]=(tag<<62)|(a<<31)|b;
    slots[used]=(used<<32)|1;
    return used;
}
static void expect(u64 var, u64 root, u64 ok) {
    assert(try_visit(var,&root,*graph,&root+1,slots)==ok);
}
int main(void) {
    u64 x=put(0,1,1), y=put(0,2,1), c=put(1,0,1);
    expect(x,x,0);
    expect(x,y,1);
    expect(x,c,1);
    u64 pair=put(2,x,y);
    expect(x,pair,0);
    expect(y,pair,0);
    u64 abs=put(3,x,pair);
    expect(x,abs,1);
    expect(y,abs,0);
    expect(x,put(3,y,abs),1);
    expect(x,put(2,abs,x),0);
    expect(x,put(2,x,abs),0);
    u64 t=c;
    for (unsigned i=0;i<393216;i++) t=put(2,y,t);
    expect(x,t,1);
    expect(x,put(2,y,t),0);
    t=c;
    for (unsigned i=0;i<23;i++) t=put(2,t,t);
    expect(x,t,1);
    expect(x,put(2,t,t),0);
    puts("PASS: free variables, shadowing, pending siblings, stack and work limits");
}
