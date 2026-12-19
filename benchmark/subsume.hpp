// An untrusted producer for ordinary HOLTrace 1. Redirect uses to earlier
// proofs of the same named conclusion with fewer assumptions, and update
// the affected claims before re-pruning. No information reaches the checker
// except through its ordinary input file.
namespace subsume {
static std::vector<bool> needed, fixed;
static std::vector<Id> head, next;
static Id blocked, dropped, changed, redirects, equal_sets;

static Id goal(Id i) { return cells[start[i+1]-1]; }
static Id count(Id i) { return start[i+1]-start[i]-1; }
static Id find(Id i, Id t) {
    if (i!=none) for (Id k=start[i];k<start[i+1]-1;++k)
        if (cells[k]==t) return k;
    return none;
}
static bool propagates(Id i) { return strchr("EFVPZ",rule[i]); }

static void protect(Id i) {
    for (Id k=start[i];k<start[i+1]-1;++k) needed[k]=true;
}

// Rely on named wire equality only where it explains every original
// hypothesis. In particular, alpha-equivalent names on opposite sides
// can make a merge opaque here. Freeze those two inputs, and all S and T
// inputs. Preserve the claims of named exports.
static void backwards() {
    needed.resize(cells.size());
    fixed.resize(proofs.size());
    protect(proofs.size()-1);
    for (Id i=proofs.size();i--;) {
        if (exported[i]) protect(i);
        auto [l,r]=proofs[i];
        if (!propagates(i)) {
            if (l!=none) protect(l);
            continue;
        }
        auto contributes=[&](Id j, Id t) {
            if (j==none || (rule[i]=='Z' && goal(j==l?r:l)==t)) return none;
            return find(j,t);
        };
        bool opaque=false;
        for (Id k=start[i];k<start[i+1]-1;++k) {
            Id a=contributes(l,cells[k]), b=contributes(r,cells[k]);
            if (a==none && b==none) opaque=true;
            if (needed[k]) {
                if (a!=none) needed[a]=true;
                if (b!=none) needed[b]=true;
            }
        }
        for (Id j:{l,r}) if (j!=none)
            for (Id k=start[j];k<start[j+1]-1;++k)
                if (contributes(j,cells[k])!=none && find(i,cells[k])==none)
                    opaque=true;
        if (opaque) {
            fixed[i]=true;
            ++blocked;
            protect(l);
            if (r!=none) protect(r);
        }
    }
}

static Id size(Id i) {
    Id n=0;
    for (Id k=start[i];k<start[i+1]-1;++k) n+=cells[k]!=none;
    return n;
}
static Id choose(Id i, Id current) {
    if (i==none) return i;
    Id best=i, width=size(i), limit=24;
    for (Id j=head[goal(i)];j!=none && limit; j=next[j],--limit) {
        if (j==i) continue;
        Id n=size(j);
        if (n>width || (n==width && j>=best)) continue;
        bool ok=true;
        for (Id k=start[j];k<start[j+1]-1;++k)
            if (cells[k]!=none && find(i,cells[k])==none) {ok=false;break;}
        if (!ok) continue;
        for (Id k=start[current];k<start[current+1]-1;++k)
            if (needed[k] && find(i,cells[k])!=none && find(j,cells[k])==none)
                {ok=false;break;}
        if (ok) { best=j; width=n; }
    }
    if (best!=i) {
        ++redirects;
        if (width==size(i)) ++equal_sets;
    }
    return best;
}
static void forwards() {
    head.resize(terms,none);
    next.resize(proofs.size());
    for (Id i=0;i<proofs.size();++i) {
        if (propagates(i) && !fixed[i]) {
            Id l=choose(proofs[i].left,i), r=choose(proofs[i].right,i);
            proofs[i]={l,r};
            for (Id k=start[i];k<start[i+1]-1;++k) {
                Id t=cells[k];
                if (find(l,t)!=none && (rule[i]!='Z' || goal(r)!=t)) continue;
                if (find(r,t)!=none && (rule[i]!='Z' || goal(l)!=t)) continue;
                check(!needed[k]);
                cells[k]=none;
                ++dropped;
            }
            if (size(i)<count(i)) ++changed;
        }
        Id &first=head[goal(i)];
        if (first==none || size(first)) {
            next[i]=first;
            first=i;
        }
    }
}

static void write(const char *input, const char *output) {
    backwards();
    forwards();
    printf(",\"subsume\":{\"blocked\":%u,\"changed_claims\":%u,"
           "\"dropped_assumptions\":%u,\"redirected\":%u,\"equal_sets\":%u}",
           blocked,changed,dropped,redirects,equal_sets);
    File f(input);
    PackedOutput w{fopen(output,"wbx")};
    check(w.out);
    Id i=0, nt=0;
    line=1;
    const char *begin=f.data;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        ++line;
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && *p);
        if (strchr("cdef",*p)) ++nt;
        else if (*p=='t') {
            check(i<proofs.size());
            if (size(i)!=count(i)) {
                w.bytes(begin,p+1);
                w.last=false;
                for (Id k=start[i];k<start[i+1];++k)
                    if (cells[k]!=none) w.arg(cells[k],nt);
                begin=endp;
            }
            ++i;
        } else if (strchr("EFVPZ",*p)) {
            check(i<proofs.size() && rule[i]==*p);
            cur=p+1;
            Id var=*p=='F'?index_arg(nt):none;
            Id l=index_arg(i), r=*p=='F'?none:index_arg(i);
            check(cur==endp);
            if (proofs[i].left!=l || proofs[i].right!=r) {
                w.bytes(begin,p+1);
                w.last=false;
                if (var!=none) w.arg(var,nt);
                w.arg(proofs[i].left,i);
                if (r!=none) w.arg(proofs[i].right,i);
                begin=endp;
            }
        }
    }
    w.bytes(begin,f.data+f.size);
    check(nt==terms && i==proofs.size() && !ferror(w.out) && !fclose(w.out));
}
}
