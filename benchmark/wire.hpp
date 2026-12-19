// Wire index reader shared by the untrusted trace experiments.
#pragma once
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using Id = uint32_t;
constexpr Id none = UINT32_MAX;
static Id line;
static void check(bool valid) {
    if (!valid) {
        fprintf(stderr, "unsupported record or range at line %u\n", line);
        exit(1);
    }
}

static const char *cur, *endp;
static Id shortcut[256];
static Id index_arg(Id count) {
    check(cur < endp);
    uint64_t n = shortcut[(unsigned char)*cur];
    bool relative = n != 0;
    if (relative) ++cur;
    else {
        if (*cur == '-') { relative = true; ++cur; }
        const char *start = cur;
        while (cur < endp) {
            unsigned char c = *cur;
            if ('0' <= c && c <= '9') n = 32*n + c-'0';
            else if ('A' <= c && c <= 'V') n = 32*n + c-'A'+10;
            else break;
            check(n < none);
            ++cur;
        }
        check(cur != start);
        if (cur < endp && *cur==' ') ++cur;
    }
    if (relative) {
        check(n && n <= count);
        n = count - n;
    }
    check(n < count);
    return n;
}
