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
#ifdef HT_MODEL_MASK
    /* Compute the additional lambda bit on the unmodified graph,
       which is topologically ordered, after checking has returned. */
    for (uint64_t j=1;j<=n;j++) {
        uint64_t k=p->pool.records[j-1].key;
        if ((k>>62)==3) p->masks[j]|=UINT32_C(1)<<31;
        if ((k>>62)==2) {
            uint32_t a=(k>>31)&0x7fffffff, b=k&0x7fffffff;
            if (!a || a>=j || !b || b>=j) exit(111);
            p->masks[j]|=(p->masks[a]|p->masks[b])&(UINT32_C(1)<<31);
        }
    }
#endif
    if (fwrite(p->masks+1,sizeof(uint32_t),n,stdout)!=n) exit(111);
    for (uint64_t i=0;i<n;i++)
        if (fwrite(&p->pool.records[i].key,sizeof(uint64_t),1,stdout)!=1) exit(111);
}
