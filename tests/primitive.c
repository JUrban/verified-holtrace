#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key,prev; };
struct pair { uint64_t x,y; };
extern struct pair unfun_test(const struct record *, uint64_t);
extern uint64_t ht_primitive(const struct record *, uint64_t, uint64_t);
extern uint64_t ht_predicate(const struct record *, uint64_t, uint64_t);

static uint64_t pack(uint64_t tag, uint64_t x, uint64_t y) {
    return (tag<<62)|(x<<31)|y;
}

int main(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    char *mem = mmap(NULL,3*page,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    assert(mem != MAP_FAILED);
    assert(!mprotect(mem+page,page,PROT_READ|PROT_WRITE));
    struct record *base = (void *)(mem+page);
    const size_t count = page/sizeof *base;
    assert(count >= 128);
    base[0].key = 1;    // Ind
    base[1].key = pack(1,1,0);
    base[2].key = 0;    // Bool
    for (size_t i = 3; i < 12; ++i) base[i].key = pack(1,i-1,0);
    for (size_t i = 12; i < count; ++i) {
        size_t x = (i-12)/12+1, y = (i-12)%12+1;
        base[i].key = pack(2,x,y);
    }
    for (size_t i = 0; i < count; ++i) {
        struct pair ids = unfun_test(base,i+1);
        uint64_t x = i < 12 ? 0 : (i-12)/12+1, y = (i-12)%12+1;
        assert(ids.x == x && (!x || ids.y == y));
        for (size_t j = 1; j <= count; ++j)
            assert(ht_predicate(base,i+1,j) == (x == j && y == 3));
    }
    for (size_t i = 0; i < 12; ++i) {
        for (size_t sel = 0; sel < 2; ++sel) {
            assert(!ht_primitive(base,i+1,sel));
            assert(!ht_primitive(base,13+i,sel));
        }
    }
    // Entry 3 is Bool. Entry 13+12*(i-1)+2 is the type i -> Bool.
    for (uint64_t i = 1; i <= 8; ++i) {
        uint64_t pred = 15 + 12*(i-1);
        for (uint64_t j = 1; j <= 12; ++j) {
            for (size_t sel = 0; sel < 2; ++sel) {
                base[count-1].key = sel ? pack(2,pred,j) : pack(2,j,pred);
                assert(ht_primitive(base,count,sel) == (i == j ? pack(1,sel,i) : 0));
                assert(ht_primitive(base,count,!sel) == 0);
                base[count-1].key = sel ? pack(2,pred-1,j) : pack(2,j,pred-1);
                assert(ht_primitive(base,count,sel) == 0);
            }
        }
    }
    base[0].key = pack(2,0x7fffffff,0x7ffffffe);
    struct pair high = unfun_test(base,1);
    assert(high.x == 0x7fffffff && high.y == 0x7ffffffe);
    assert(!munmap(mem,3*page));
    puts("PASS: unpacked type fields and primitive types, guarded records, all domain candidates");
}
