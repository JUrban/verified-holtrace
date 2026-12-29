// An untrusted producer for ordinary HOLTrace 1. Index earlier small
// sequents, treating free variables as typed wildcards.
// A successful match can replace a derivation by one simultaneous INST.
// The actual proof, including all its new S instructions, is rechecked.
namespace instances {
constexpr Id var=none-1, abs=none-2, wild=1u<<31;
constexpr Id length=51, width=3;
static Id limit;
static bool closed, lambdas, opened;
static Id opened_count, scope_ids[length];
static bool bound(Id depth, Id v) {
    return std::find(scope_ids,scope_ids+depth,v)!=scope_ids+depth;
}
static std::vector<Id> freevar;

// A conservative approximation to the free variables of a wire term.
// none = empty, var = unknown, other = one variable. The latter is a
// sufficient condition to close a lambda if the variable is the binder.
// A closed term, even a large lambda, can be matched as a literal.
static void scope(Id a, Id b, bool lambda) {
    if (!closed) return;
    if (lambda) {
        freevar.push_back(freevar[b]==a ? none : freevar[b]);
    } else {
        Id x=freevar[a], y=freevar[b];
        freevar.push_back(x==none ? y : (y==none || x==y) ? x : var);
    }
}
struct Term { Id ty, a, b; }; // a is a function slot, tag or tagged binder
struct Node { Id parent, token, sibling, first; };
struct Pattern { Id claim, next; };
struct Binding { Id from, to; };
static std::vector<Term> term;
static std::vector<Node> nodes;
static std::vector<Pattern> patterns;
static std::vector<Id> heads;
static Id path[length], pending[length+width], n, variables, work, found, pairs;
static Binding subst[8];
static Id replaced[256], queries, exhausted, accepted, arguments;

static Id step(Id node, Id token, bool add) {
    auto &head=heads[mix((uint64_t(node)<<32)|token)&(heads.size()-1)];
    for (Id j=head;j!=none;j=nodes[j].sibling)
        if (nodes[j].parent==node && nodes[j].token==token) return j;
    if (!add || nodes.size()>=limit) return none;
    nodes.push_back({node,token,head,none});
    return head=nodes.size()-1;
}

static bool index_term(Id t, Id depth=0) {
    Id budget=lambdas?length:35;
    if (n==budget) return false;
    auto [ty,a,b]=term[t];
    if (closed && freevar[t]==none) { path[n++]=t; return true; }
    // A lambda token carries the exact named binder. Its bound
    // occurrences use literal IDs. Only free variables are holes.
    if (a>=wild && a<var) {
        if (!lambdas || n+2>=budget) return false;
        scope_ids[depth]=a-wild;
        path[n++]=abs; path[n++]=a-wild;
        return index_term(b,depth+1);
    }
    if (a==var && bound(depth,t)) { path[n++]=t; return true; }
    if (a==var) { ++variables; path[n++]=wild|ty; return true; }
    if (a==none) { path[n++]=t; return true; }
    path[n++]=none;
    return index_term(a,depth) && index_term(b,depth);
}

static void insert(Id i) {
    if (nodes.size()>=limit || patterns.size()>=limit) return;
    n=variables=0;
    for (Id k=start[i+1];k>start[i];)
        if (!index_term(cells[--k])) return;
    if (!variables) return;
    Id j=start[i+1]-start[i]-1; // one root per sequent width
    for (Id k=0;k<n;++k) {
        j=step(j,path[k],true);
        if (j==none) return;
    }
    Id count=0;
    for (Id k=nodes[j].first;k!=none;k=patterns[k].next)
        if (++count==6) return;
    patterns.push_back({i,nodes[j].first});
    nodes[j].first=patterns.size()-1;
}

// The index does not enforce equality between occurrences. Check each
// repeated variable against its binding, including identity bindings.
static bool match(Id x, Id y, Id depth=0) {
    auto [ty,a,b]=term[x];
    auto [ty2,c,d]=term[y];
    if (ty!=ty2) return false;
    if (a==var) {
        if (bound(depth,x)) return x==y;
        // A replacement may not acquire a new binder, even when
        // assigned outside this lambda at a previous occurrence.
        if (depth && (freevar[y]==var || bound(depth,freevar[y]))) return false;
        for (Id j=0;j<pairs;++j) if (subst[j].from==x) return subst[j].to==y;
        if (pairs==8) return false;
        subst[pairs++]={x,y};
        return true;
    }
    if (a==none || (closed && freevar[x]==none)) return x==y;
    if (a>=wild) {
        if (!lambdas || a!=c) return false;
        opened=true;
        scope_ids[depth]=a-wild;
        return match(b,d,depth+1);
    }
    return c<wild && match(a,c,depth) && match(b,d,depth);
}

static bool search(Id i, Id j, Id depth) {
    if (j==none || !work) return false;
    --work;
    if (!depth) {
        for (Id p=nodes[j].first;p!=none;p=patterns[p].next) {
            Id prior=patterns[p].claim;
            if (prior==proofs[i].left || prior==proofs[i].right) continue;
            pairs=0; opened=false;
            Id k=start[i], l=start[prior];
            while (k<start[i+1] && match(cells[l],cells[k])) { ++k; ++l; }
            if (k!=start[i+1]) continue;
            Id m=0;
            for (Id r=0;r<pairs;++r)
                if (subst[r].from!=subst[r].to) subst[m++]=subst[r];
            if (!m) continue;
            pairs=m;
            found=prior;
            opened_count+=opened;
            return true;
        }
        return false;
    }
    Id t=pending[--depth];
    auto [ty,a,b]=term[t];
    if (search(i,step(j,wild|ty,false),depth)) return true;
    if (a==none || (lambdas && a==var) || (closed && freevar[t]==none)) {
        if (search(i,step(j,t,false),depth)) return true;
    }
    if (a<wild) {
        Id next=step(j,none,false);
        if (next!=none) {
            check(depth+1<length+width);
            pending[depth]=b; pending[depth+1]=a;
            if (search(i,next,depth+2)) return true;
        }
    }
    if (lambdas && a>=wild && a<var) {
        Id next=step(j,abs,false);
        if (next!=none) {
            pending[depth]=b;
            if (search(i,step(next,a-wild,false),depth+1)) return true;
        }
    }
    pending[depth]=t;
    return false;
}

static bool replace(Id i) {
    auto [l,r]=proofs[i];
    if (l==none || (uses[l]!=1 && (r==none || uses[r]!=1))) return false;
    Id size=start[i+1]-start[i];
    std::copy_n(&cells[start[i]],size,pending);
    ++queries;
    work=lambdas?384:closed?256:128;
    if (!search(i,size-1,size)) { exhausted+=!work; return false; }
    ++replaced[rule[i]];
    ++accepted;
    arguments+=pairs;
    proofs[i]={found,none};
    return true;
}

static void write(const char *input, const char *output, bool ground=false, bool open=false) {
    lambdas=open;
    closed=ground||open;
    limit=lambdas ? 1u<<25 : closed ? 1u<<24 : 1u<<22;
    if (closed) freevar.reserve(terms);
    check(types<wild-3 && terms<wild-3);
    File f(input);
    PackedOutput w{fopen(output,"wbx")};
    check(w.out);
    Id capacity=1024;
    while (capacity<limit && capacity<proofs.size()*2) capacity*=2;
    heads.assign(capacity,none);
    nodes.reserve(capacity);
    nodes.resize(width,{none,none,none,none});
    term.reserve(terms);
    Id i=0, nt=0;
    const char *begin=f.data, *op=nullptr, *after=nullptr;
    line=1;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        ++line;
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p);
        cur=p+1;
        switch (*p) {
        case 'a': case 'b': ++nt; break;
        case 'c': case 'd':
            if (closed) freevar.push_back(*p=='c'?none:Id(term.size()));
            term.push_back({index_arg(nt), *p=='c'?none:var,none});
            break;
        case 'f': case 'e': {
            Id ty=index_arg(nt), a=index_arg(term.size()), b=index_arg(term.size());
            scope(a,b,*p=='f');
            // The high half of the ID space is disjoint from node IDs.
            Id code=*p=='f' ? (lambdas ? wild+a : abs) : a;
            term.push_back({ty,code,b});
            break;
        }
        case '/': break;
        case 't':
            check(op && i<rule.size() && *op==rule[i]);
            if (start[i+1]-start[i]<=width) {
                if (replace(i)) {
                    w.bytes(begin,op); w.bytes(after,p);
                    putc('S',w.out);
                    w.last=false;
                    w.arg(found,i);
                    for (Id k=0;k<pairs;++k) {
                        w.arg(subst[k].from,term.size());
                        w.arg(subst[k].to,term.size());
                    }
                    putc('\n',w.out);
                    begin=p;
                }
                insert(i);
            }
            ++i;
            op=nullptr;
            break;
        default: op=p; after=endp+1;
        }
    }
    check(!op && i==rule.size() && terms==term.size());
    w.bytes(begin,f.data+f.size);
    check(!fclose(w.out));
    if (lambdas) printf(",\"open_matches\":%u",opened_count);
    if (closed) printf(",\"closed_terms\":%zu",size_t(std::count(freevar.begin(),freevar.end(),none)));
    printf(",\"instances\":{\"patterns\":%zu,\"nodes\":%zu,\"queries\":%u,"
           "\"cutoffs\":%u,\"changed\":%u,\"bindings\":%u,\"rules\":{",
           patterns.size(),nodes.size(),queries,exhausted,accepted,arguments);
    bool first=true;
    for (int c=0;c<256;++c) if (replaced[c]) {
        printf("%s\"%c\":%u", first?"":",",c,replaced[c]);
        first=false;
    }
    printf("}}");
}
}
