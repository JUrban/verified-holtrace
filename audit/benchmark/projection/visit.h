/* Run the exact free-variable scan over the named parent hypotheses.
   Named keys are interned in C. Treat constants as opaque leaves. */
extern u64 try_visit(u64, const u64 *, const u64 *, const u64 *, const u64 *);

static void check_visit(u32 *data, u32 nt, u32 nth) {
    u64 *terms=alloc(count,16), *slots=alloc(nt,8);
    u32 **db=alloc(nth, sizeof(*db)), *p=data;
    for (u32 j=0; j<nt; ++j) slots[j]=(u64)ids[j]<<32;
    for (u32 i=1; i<=count; ++i) {
        u32 k=nodes[i].key;
        u32 tag=k<VAR?1:k<APP?0:k>>30;
        terms[2*(i-1)]=((u64)tag<<62)|((u64)(k&MASK)<<31)|nodes[i].arg;
    }
    u64 runs=0, nh=0;
    for (u32 i=0; i<nth; ++i) {
        db[i]=p;
        if (*p=='F') {
            assert(p[1]<i && p[2]<nt);
            u32 *parent=db[p[1]], n=parent[4];
            u64 *cells=alloc(n+1,8);
            for (u32 j=0; j<n; ++j) {
                assert(parent[5+j]<nt);
                cells[j]=parent[5+j];
            }
            assert(try_visit(ids[p[2]], cells, terms, cells+n, slots)==1);
            cells[n]=p[2];
            assert(try_visit(ids[p[2]], cells, terms, cells+n+1, slots)==0);
            ++runs;
            nh+=n;
            free(cells);
        }
        p+=5+p[4];
    }
    fprintf(stderr,"ABS x86 scans=%"PRIu64" hypotheses=%"PRIu64" inserted free variables rejected=%"PRIu64"\n",
            runs, nh, runs);
    free(db); free(slots); free(terms);
}
