/* Enabled only in the two diagnostic builds. Stream the normalized
   projection store to stdout after success for a byte comparison. */
static void dump_projection(const struct ht_projection *p) {
    uint64_t n=p->pool.used, counts[2]={p->filled,n};
    if (fwrite(counts,sizeof(*counts),2,stdout)!=2) exit(111);
    for (uint64_t i=1;i<=p->filled;i++) {
        uint32_t j=p->cache[i];
#ifdef HT_DIRECT
        j&=0x7fffffff;
#endif
        if (!j || j>n || fwrite(&j,sizeof(j),1,stdout)!=1) exit(111);
    }
    if (fwrite(p->masks+1,sizeof(uint32_t),n,stdout)!=n) exit(111);
    for (uint64_t i=0;i<n;i++)
        if (fwrite(&p->pool.records[i].key,sizeof(uint64_t),1,stdout)!=1) exit(111);
}
