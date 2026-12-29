/* Untrusted post-run diagnostics, called only after a successful check.
   Write two u32 IDs per term slot and one per type slot in wire order. */
static void dump_archive(const struct ht_inst *st) {
    const struct ht_declarations *d=&st->core.rules.decl;
    const struct ht_projection *p=&st->projection;
    const char *path=getenv("HT_ARCHIVE");
    if (!path) exit(111);
    FILE *f=fopen(path,"wbx");
    if (!f) exit(111);
    uint64_t header[]={d->tys.used,d->tms.used,d->types.used,d->terms.used,p->pool.used};
    if (fwrite(header,sizeof header,1,f)!=1) exit(111);
    uint32_t buf[16384];
    for (size_t i=0;i<d->tys.used;) {
        size_t n=0;
        while (i<d->tys.used && n<16384) {
            uint64_t ty=d->tys.words[i++];
            if (!ty || ty>d->types.used) exit(111);
            buf[n++]=ty;
        }
        if (fwrite(buf,sizeof(*buf),n,f)!=n) exit(111);
    }
    for (size_t i=0;i<d->tms.used;) {
        size_t n=0;
        while (i<d->tms.used && n<16384) {
            uint32_t id=d->tms.words[i++]>>32;
            if (!id || id>p->filled) exit(111);
            uint32_t q=p->cache[id];
            if (!q || (q&0x7fffffffu)>p->pool.used) exit(111);
            buf[n++]=id;
            buf[n++]=q;
        }
        if (fwrite(buf,sizeof(*buf),n,f)!=n) exit(111);
    }
    if (fclose(f)) exit(111);
}
