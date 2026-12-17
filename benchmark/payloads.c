/* Profile the three reference encodings in a comb sample. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int digit(unsigned char c) {
    return ('0' <= c && c <= '9') || ('A' <= c && c <= 'V');
}

int main(void) {
    static uint32_t triples[1<<24];
    uint64_t lengths[65] = {0}, patterns[27] = {0}, counts[3][3] = {0}, total = 0;
    uint32_t row[9];
    unsigned char buf[64];
    while (fread(row,sizeof row,1,stdin)) {
        const size_t n = row[8];
        assert(n <= sizeof buf && fread(buf,1,n,stdin) == n);
        if (n==3) ++triples[buf[0]*65536u + buf[1]*256u + buf[2]];
        ++lengths[n];
        ++total;
        size_t pos = 0;
        unsigned pattern = 0;
        for (size_t j = 0; j < 3; ++j) {
            assert(pos < n);
            unsigned cls = 0;
            if (strchr("!@#$%^&*()",buf[pos])) ++pos;
            else {
                if (buf[pos] == '-') { ++pos; cls = 2; } else cls = 1;
                assert(pos < n && digit(buf[pos]));
                while (pos < n && digit(buf[pos])) ++pos;
                if (pos < n && buf[pos] == ' ') ++pos;
            }
            ++counts[j][cls];
            pattern = pattern*3+cls;
        }
        assert(pos == n);
        ++patterns[pattern];
    }
    assert(!ferror(stdin) && total);
    printf("Total %lu\nposition shortcut absolute relative\n",total);
    for (unsigned j = 0; j < 3; ++j)
        printf("%u %lu %lu %lu\n",j,counts[j][0],counts[j][1],counts[j][2]);
    for (unsigned j = 0; j < 65; ++j)
        if (lengths[j]) printf("length %u %lu\n",j,lengths[j]);
    for (unsigned j = 0; j < (1<<24); ++j)
        if (triples[j] > total/100) printf("triple %c%c%c %u\n",
            j>>16,j>>8&255,j&255,triples[j]);
    const char labels[] = "SAR";
    for (unsigned j = 0; j < 27; ++j)
        if (patterns[j]) printf("%c%c%c %lu\n",labels[j/9],labels[j/3%3],labels[j%3],patterns[j]);
}
