/* Try a forward walk on the original three sequences. Even if the inputs
   are unsorted, consuming all three witnesses set equality. Distinctness
   of the result is checked separately by check_sets. */
static void check_order(u32 *data, u32 nt, u32 nth) {
    u32 **db = alloc(nth+1,sizeof(*db)), *p = data;
    u64 total[256] = {0}, misses[256] = {0};
    for (u32 i = 0; i < nth; ++i) {
        db[i] = p;
        u32 op = p[0], a = p[1], b = p[2], n = p[4], *h = p+5;
        assert(p[3] < nt);
        for (u32 j = 0; j < n; ++j) assert(h[j] < nt);
        p += 5+n;
        if (op != 'E' && op != 'P' && op != 'V' && op != 'Z' && op != 'F') continue;
        assert(a < i && (op == 'F' || b < i));
        u32 *l = db[a], *r = db[op == 'F' ? a : b], u = 0, v = 0;
        u32 dl = op == 'Z' ? ids[r[3]] : 0, dr = op == 'Z' ? ids[l[3]] : 0;
        ++total[op];
        for (u32 j = 0;; ++j) {
            while (u < l[4] && ids[l[5+u]] == dl) ++u;
            while (v < r[4] && ids[r[5+v]] == dr) ++v;
            if (j == n) {
                misses[op] += u != l[4] || v != r[4];
                break;
            }
            u32 c = ids[h[j]];
            int x = u < l[4] && ids[l[5+u]] == c;
            int y = v < r[4] && ids[r[5+v]] == c;
            if (!x && !y) { ++misses[op]; break; }
            u += x; v += y;
        }
    }
    for (int c = 0; c < 256; ++c) if (total[c])
        fprintf(stderr,"%c %"PRIu64"/%"PRIu64" missed\n",c,misses[c],total[c]);
    free(db);
}
