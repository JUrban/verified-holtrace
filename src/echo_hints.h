/* The same HTECHO01 format for saved hints and the process boundary. */
extern const struct vector *ht_echo_propose(const uint8_t *, size_t, const uint8_t *,
                                          size_t, size_t *, const char **, size_t *);

static void save(const char *path, const struct vector *v, size_t n, const char *suffix, size_t size) {
#ifdef HT_SEARCH
    FILE *f = stdout;
#else
    FILE *f = fopen(path,"wbx");
#endif
    if (!f || fwrite("HTECHO01",8,1,f)!=1 || fwrite(&n,8,1,f)!=1 ||
        fwrite(&size,8,1,f)!=1) error(path);
    for (size_t i=0; i<n; ++i)
        if (fwrite(&v[i].count,8,1,f)!=1 || fwrite(v[i].words,2,v[i].count,f)!=v[i].count)
            error(path);
    if (fwrite(suffix,1,size,f)!=size || fclose(f)) error(path);
}
