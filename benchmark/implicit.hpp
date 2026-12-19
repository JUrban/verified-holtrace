// Untrusted encoder for the experimental HOLTrace 1 implicit-1 reader.
// The logical theorem slot number advances in exactly the same order.
// Keep the original type indices. Rebuild all references to term slots.
struct PackedOutput {
    FILE *out;
    bool last=false;
    static bool digit(char c) {
        return ('0'<=c && c<='9') || ('A'<=c && c<='V');
    }
    void bytes(const char *p, const char *q) {
        check(p<=q && fwrite(p,1,q-p,out)==size_t(q-p));
    }
    void suffix(const char *p, const char *q) {
        if (p==q) return;
        if (last && digit(*p)) putc(' ',out);
        bytes(p,q);
        last=digit(q[-1]);
    }
    void arg(Id id, Id count) {
        check(id<count);
        Id diff=count-id;
        char buf[16], *q=buf+sizeof buf, *p=q;
        if (diff<=10) *--p="!@#$%^&*()"[diff-1];
        else {
            auto width=[](Id n) {int w=1;while(n>=32) {n/=32; ++w;}return w;};
            bool relative=diff<id && width(diff)+1<=width(id);
            Id n=relative?diff:id;
            do { *--p="0123456789ABCDEFGHIJKLMNOPQRSTUV"[n%32]; n/=32; } while(n);
            if (relative) *--p='-';
        }
        suffix(p,q);
    }
};

static void pack(const File &f, const char *path, uint16_t bit,
                 const std::vector<uint16_t> &omit, const std::vector<uint16_t> &live) {
    check(bit);
    PackedOutput w{fopen(path,"wbx")};
    check(w.out);
    fputs("HOLTrace 1 implicit-1\n",w.out);
    std::vector<Id> remap;
    remap.reserve(live.size());
    Id thms=0, tys=0, kept=0;
    bool pending=false;
    line=1;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        ++line;
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && *p);
        cur=p+1;
        if (*p=='a' || *p=='b') ++tys;
        if (strchr("cdef",*p)) {
            check(remap.size()<live.size());
            if (!(live[remap.size()]&bit)) {remap.push_back(none);continue;}
        }
        if (*p=='t') {
            check(thms<omit.size() && pending==bool(omit[thms]&bit));
            ++thms;
            if (pending) {pending=false; continue;}
        } else if (strchr("EFVBPZUR",*p)) {
            check(!pending && thms<omit.size());
            if (omit[thms]&bit) {pending=true;putc('I',w.out);}
        } else if (pending) {
            check(strchr("abcdef",*p));
        }
        auto ty=[&]() {w.arg(index_arg(tys),tys);};
        auto term=[&]() {w.arg(remap[index_arg(remap.size())],kept);};
        auto thm=[&]() {w.arg(index_arg(thms),thms);};
        putc(*p,w.out);
        w.last=false;
        switch (*p) {
        case 'e': case 'f': ty();term();term();break;
        case 't': while(cur<endp) term();break;
        case 'F': term();thm();break;
        case 'S': thm();while(cur<endp) term();break;
        case 'R': case 'B': case 'U': case 'X': term();break;
        case 'A': ty();term();thm();w.suffix(cur,endp);cur=endp;break;
        case 'C': term();w.suffix(cur,endp);cur=endp;break;
        default: w.bytes(cur,endp);cur=endp;break;
        }
        check(cur==endp);
        if (strchr("cdef",*p)) remap.push_back(kept++);
        putc('\n',w.out);
    }
    check(!pending && thms==omit.size() && tys==types && remap.size()==terms);
    check(!ferror(w.out) && !fclose(w.out));
}
