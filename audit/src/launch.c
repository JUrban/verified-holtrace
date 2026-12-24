/* Unverified adapter. The proof boundary is the call and its uint64_t return.
   Read the entire stream before invoking the checker. */
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

extern const unsigned char ht_table_data[65536];
extern uint64_t ht_walk(const unsigned char *, uint64_t, const unsigned char *, uint64_t);

int main(void) {
    size_t size = 0, cap = 4096;
    unsigned char *data = malloc(cap);
    if (!data) return 111;
    for (;;) {
        if (size == cap) {
            if (cap >= (1ULL << 33)) {
                free(data);
                return 111;
            }
            cap *= 2;
            unsigned char *more = realloc(data, cap);
            if (!more) {
                free(data);
                return 111;
            }
            data = more;
        }
        ssize_t got = read(STDIN_FILENO, data + size, cap - size);
        if (got < 0 && errno == EINTR) continue;
        if (got < 0) {
            free(data);
            return 111;
        }
        if (got == 0) break;
        size += (size_t)got;
    }
    uint64_t result = ht_walk(data, size, ht_table_data, 2);
    free(data);
    if (result != 1) return 100;
    if (puts("verified |- (\\p:bool. p) p = p") < 0 || fflush(stdout)) return 111;
    return 0;
}
