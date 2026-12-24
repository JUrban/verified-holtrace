// A producer for native T or S instructions. For T the shape omits types,
// for S it omits names. A fingerprint hit is only a candidate.
#include <string_view>
#include <unordered_map>

namespace poly {
constexpr Id bit=Id(1)<<31, mask=bit-1, budget=384, atom_budget=1536;
static bool atoms, data;
static Id with_constant, with_compound;
// A data sort is any type other than a Boolean or function type.
// This affects indexing only. Every proposed substitution uses exact types.
static std::vector<bool> data_sort;
struct Type { Id name, pos, len; bool flexible; };
struct Node { Id type, left, right, shape; };
struct Pair { Id x,y; };
static std::unordered_map<std::string_view,Id> names;
static std::vector<Type> ty;
static std::vector<Id> args, head, link;
static std::vector<Node> term;
static Id fuel, count, binder_count, changed, bindings, opened, trials, cutoffs, rules[256];
static Pair subst[12], scope[atom_budget];

static Id symbol() {
    check(cur<endp && names.size()<mask);
    return names.try_emplace(std::string_view(cur,endp-cur),names.size()).first->second;
}

static void type_record(bool variable) {
    if (variable) { data_sort.push_back(true); ty.push_back({symbol(),none,0,true}); return; }
    Id n=index_arg(none), pos=args.size();
    check(n<=size_t(endp-cur) && args.size()+n<none);
    bool flexible=false;
    for (Id k=0;k<n;++k) {
        Id t=index_arg(ty.size());
        flexible|=ty[t].flexible;
        args.push_back(t);
    }
    std::string_view name(cur,endp-cur);
    data_sort.push_back(name!="fun" && name!="bool");
    ty.push_back({symbol(),pos,n,flexible});
}

static void node(char tag) {
    Id t=index_arg(ty.size()), a=none, b, shape;
    if (tag=='c' || tag=='d') {
        b=symbol()|(tag=='d'?bit:0);
        shape=mix(atoms ? t : b);
    } else {
        a=index_arg(term.size()); b=index_arg(term.size());
        check(cur==endp);
        shape=mix((uint64_t(term[a].shape&mask)<<32)|(term[b].shape&mask)|
                  (tag=='f'?uint64_t(1)<<63:0));
        if (tag=='f') a|=bit;
    }
    if (data && data_sort[t]) shape=mix(t);
    bool flexible=a==none ? (atoms ? (tag=='d') : ty[t].flexible)
                          : ((term[a&mask].shape|term[b].shape)&bit) || (!atoms && ty[t].flexible);
    term.push_back({t,a,b,(shape&mask)|(flexible?bit:0)});
}

static bool types_match(Id x, Id y) {
    if (!fuel) return false;
    --fuel;
    auto u=ty[x], v=ty[y];
    if (!u.flexible) return x==y;
    if (u.pos==none) {
        for (Id j=0;j<count;++j) if (subst[j].x==x) return subst[j].y==y;
        if (count==12) return false;
        subst[count++]={x,y}; // include identity assignments until the entire match succeeds
        return true;
    }
    if (v.pos==none || u.name!=v.name || u.len!=v.len) return false;
    for (Id i=0;i<u.len;++i)
        if (!types_match(args[u.pos+i],args[v.pos+i])) return false;
    return true;
}

// A conservative occurrence test. Even a shadowed occurrence of one
// of the enclosing binders in a proposed replacement can stop a match.
static bool clear_of_binders(Id y, Id depth) {
    if (!depth || !(term[y].shape&bit)) return true;
    if (!fuel) return false;
    --fuel;
    auto v=term[y];
    if (v.left==none) {
        for (Id j=0;j<depth;++j) if (scope[j].x==y) return false;
        return true;
    }
    return ((v.left&bit) || clear_of_binders(v.left,depth)) && clear_of_binders(v.right,depth);
}

// Exact named substitution. Every binder in the pattern is literal.
static bool atom_match(Id x, Id y, Id depth) {
    if (!fuel) return false;
    --fuel;
    auto u=term[x], v=term[y];
    if (u.type!=v.type || ((u.shape^v.shape)&mask)) return false;
    if (!(u.shape&bit)) return x==y;
    if (u.left==none) {
        if (v.left!=none && (!data || !data_sort[u.type])) return false;
        for (Id j=0;j<depth;++j) if (scope[j].x==x) return x==y;
        if (v.left!=none) {
            if (!clear_of_binders(y,depth)) return false;
        } else {
            for (Id j=0;j<depth;++j) if (scope[j].x==y) return false;
        }
        for (Id j=0;j<count;++j) if (subst[j].x==x) return subst[j].y==y;
        if (count==12) return false;
        subst[count++]={x,y};
        return true;
    }
    if (v.left==none || ((u.left^v.left)&bit)) return false;
    if (u.left&bit) {
        if (u.left!=v.left) return false;
        check(depth<atom_budget);
        scope[depth++]={u.left&mask,v.left&mask};
        ++binder_count;
    } else if (!atom_match(u.left,v.left,depth)) return false;
    return atom_match(u.right,v.right,depth);
}

static bool match(Id x, Id y, Id depth) {
    if (!fuel) return false;
    --fuel;
    auto u=term[x], v=term[y];
    if ((u.shape^v.shape)&mask) return false;
    if (!depth && !(u.shape&bit)) return x==y;
    if (!types_match(u.type,v.type)) return false;
    if (u.left==none || v.left==none) {
        if (u.left!=v.left || u.right!=v.right) return false;
        if (u.right&bit) {
            // A free occurrence may not become bound after two types
            // collapse. Check even unchanged occurrences under a binder.
            for (Id j=0;j<depth;++j)
                if ((scope[j].x==x)!=(scope[j].y==y)) return false;
        }
        return true;
    }
    if ((u.left^v.left)&bit) return false;
    if (!match(u.left&mask,v.left&mask,depth)) return false;
    if (u.left&bit) {
        check(depth<budget);
        scope[depth++]={u.left&mask,v.left&mask};
        ++binder_count;
    }
    return match(u.right,v.right,depth);
}

static Id replace(Id i) {
    auto lo=start[i], hi=start[i+1];
    if (hi-lo>6) return none;
    Id key=hi-lo, flags=0;
    for (Id k=lo;k<hi;++k) {
        Id s=term[cells[k]].shape;
        flags|=s;
        key=mix((uint64_t(key)<<32)|(s&mask));
    }
    Id& bucket=head[key&(head.size()-1)];
    Id candidate=bucket;
    if (flags&bit) { link[i]=bucket; bucket=i; }
    auto [a,b]=proofs[i];
    if (a==none || (uses[a]!=1 && (b==none || uses[b]!=1))) return none;
    for (unsigned j=0;candidate!=none && j<12;++j,candidate=link[candidate]) {
        if (candidate==a || candidate==b || start[candidate+1]-start[candidate]!=hi-lo) continue;
        Id p=start[candidate], k=lo;
        if ((term[cells[hi-1]].shape^term[cells[p+hi-lo-1]].shape)&mask) continue;
        count=binder_count=0; fuel=atoms?atom_budget:budget;
        ++trials;
        while (k<hi && (atoms ? atom_match(cells[p],cells[k],0) : match(cells[p],cells[k],0))) { ++k; ++p; }
        if (k!=hi) { cutoffs+=!fuel; continue; }
        Id m=0;
        for (Id z=0;z<count;++z)
            if (subst[z].x!=subst[z].y) subst[m++]=subst[z];
        if (!m) continue;
        count=m;
        if (atoms) {
            bool constant=false, compound=false;
            for (Id z=0;z<count;++z) {
                auto target=term[subst[z].y];
                if (target.left!=none) compound=true;
                else if (!(target.right&bit)) constant=true;
            }
            with_constant+=constant;
            with_compound+=compound;
        }
        opened+=binder_count!=0;
        ++changed; bindings+=m; ++rules[rule[i]];
        return candidate;
    }
    return none;
}

static void write(const char *input,const char *output,std::string_view mode) {
    data=mode=="--data";
    atoms=data || mode=="--atoms";
    check(terms<mask && types<mask && proofs.size()<mask);
    File f(input);
    PackedOutput w{fopen(output,"wbx")};
    check(w.out);
    Id capacity=1024;
    while (capacity<1u<<24 && capacity<proofs.size()) capacity*=2;
    head.assign(capacity,none);
    link.assign(proofs.size(),none);
    term.reserve(terms); ty.reserve(types);
    const char *begin=f.data, *op=nullptr, *after=nullptr;
    Id i=0;
    line=1;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        ++line;
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p);
        cur=p+1;
        switch (*p) {
        case 'a': case 'b': type_record(*p=='a'); break;
        case 'c': case 'd': case 'e': case 'f': node(*p); break;
        case '/': break;
        case 't': {
            check(op && i<rule.size() && *op==rule[i]);
            Id prior=replace(i);
            if (prior!=none) {
                w.bytes(begin,op); w.bytes(after,p);
                putc(atoms?'S':'T',w.out); w.last=false;
                w.arg(prior,i);
                for (Id k=0;k<count;++k) {
                    Id base=atoms?term.size():ty.size();
                    w.arg(subst[k].x,base);
                    w.arg(subst[k].y,base);
                }
                putc('\n',w.out);
                begin=p;
            }
            ++i; op=nullptr;
            break;
        }
        default: op=p; after=endp+1;
        }
    }
    check(!op && i==proofs.size() && ty.size()==types && term.size()==terms);
    w.bytes(begin,f.data+f.size);
    check(!fclose(w.out));
    if (data) printf(",\"with_compound\":%u",with_compound);
    if (atoms) printf(",\"with_constant\":%u",with_constant);
    printf(",\"%s\":{\"trials\":%u,\"cutoffs\":%u,\"changed\":%u,"
           "\"under_binders\":%u,\"bindings\":%u,\"rules\":{",data?"data":atoms?"atoms":"poly",trials,cutoffs,changed,opened,bindings);
    bool first=true;
    for (int c=0;c<256;++c) if (rules[c]) {
        printf("%s\"%c\":%u", first?"":",",c,rules[c]);
        first=false;
    }
    printf("}}");
}
}
