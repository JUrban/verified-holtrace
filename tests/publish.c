/* One type dictionary and a separate array in wire order. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

struct record { uint64_t key, prev; };
struct ids { uint64_t id, count; };
extern struct ids ht_publish(struct record *, uint64_t, uint64_t, uint64_t, uint64_t *,
                             uint64_t *, uint64_t, uint64_t);
static uint64_t pack(uint64_t tag, uint64_t l, uint64_t r) {
    return (tag << 62) | (l << 31) | r;
}

int main(void) {
    uint64_t *heads = calloc(1u << 24, sizeof(*heads));
    assert(heads);
    size_t page = sysconf(_SC_PAGESIZE);
    char *arena = mmap(NULL, 4*page, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(arena != MAP_FAILED);
    assert(!mprotect(arena, page, PROT_READ|PROT_WRITE));
    assert(!mprotect(arena + 2*page, page, PROT_READ|PROT_WRITE));
    void *guard = arena + page;
    uint64_t *slots = (uint64_t *)(arena + page) - 8;
    struct record *base = (struct record *)(arena + 3*page) - 4;
    assert(!ht_publish(guard,0,1,1,guard,guard,0,0).id);
    assert(!ht_publish(guard,0,1,1,guard,guard,2,1).id);
    assert(!ht_publish(guard,0,0,1,heads,slots,0,8).id);
    uint64_t keys[] = {pack(0,0,0),pack(0,0,1),pack(1,1,0),pack(2,1,2)};
    uint64_t expected[] = {1,1,2,3,2,4,4,1};
    uint64_t count = 0;
    for (size_t i = 0; i < 8; ++i) {
        uint64_t key = keys[expected[i]-1];
        struct ids result = ht_publish(base,count,4,key,heads,slots,i,8);
        if (count < expected[i]) ++count;
        assert(result.id == expected[i] && result.count == count);
        for (size_t k = 0; k <= i; ++k)
            assert(slots[k] == expected[k] && base[slots[k]-1].key == keys[expected[k]-1]);
        if (count == 4 && i < 7) {
            assert(!ht_publish(base,count,4,pack(2,2,1),heads,slots,i+1,8).id);
            assert(slots[i+1] == 0);
        }
    }
    assert(!ht_publish(base,count,4,keys[0],heads,slots,8,8).id);
    assert(!munmap(arena,4*page));
    free(heads);
    puts("PASS: type publication, zero key, duplicates, independent capacities, guarded arrays");
}
