// A discrimination tree for earlier single-step INST proofs. Index the
// conclusion first, preorder. A variable edge can consume a whole term.
// Bound variables also take this edge. The final match checks scopes.
namespace native::pattern {
constexpr Id depth=72;
static constexpr Id head_count=1<<25;
struct NodeIndex { Id parent, key, sibling, first; };
struct Walk {
    Id stack[depth+2], count=0;
    explicit Walk(Id t) {stack[count++]=t;}
    Id take() {
        Id t=stack[--count];
        auto u=tm[t];
        if(u.a==var) return u.ty;
        if(u.a==con) return high|t;
        stack[count++]=u.b;
        if(u.lambda()) return (1u<<30)|u.ty;
        stack[count++]=u.a;
        return (1u<<29)|tm[u.a].ty;
    }
};
static vector<NodeIndex> nodes;
static vector<Id> head,links,mask;
static uint64_t probes=0,trials=0,stops=0;
static constexpr Id end=none-1;
static Id edge(Id parent, Id key, bool make) {
    ++probes;
    Id h=(parent*0x9e3779b9u)^key;
    h=(h^(h>>16))*0x7feb352du;
    Id &bucket=head[(h^(h>>16))&(head.size()-1)];
    for(Id j=bucket;j!=none;j=nodes[j].sibling)
        if(nodes[j].parent==parent && nodes[j].key==key) return j;
    if(!make) return none;
    check(nodes.size()<high);
    nodes.push_back({parent,key,bucket,none});
    return bucket=nodes.size()-1;
}
static void insert(Id i) {
    Id root=len(i);
    Walk walk(goal(i));
    for(Id d=1;;++d) {
        Id k=edge(root,walk.take(),true);
        Id first=nodes[k].first;
        if(first==end) {root=k;continue;}
        Id n=0;
        for(Id j=first;j!=none && n<8;j=links[j]) ++n;
        if(d==depth || !walk.count || n<8) {
            links[i]=first;
            nodes[k].first=i;
            return;
        }
        // Split a crowded leaf. Its existing entries all have the
        // same prefix, so either every walk ends here or none do.
        nodes[k].first=end;
        while(first!=none) {
            Id j=first;
            first=links[j];
            Walk prior(goal(j));
            for(Id z=0;z<d;++z) prior.take();
            check(prior.count);
            Id dest=edge(k,prior.take(),true);
            links[j]=nodes[dest].first;
            nodes[dest].first=j;
        }
        root=k;
    }
}
struct Pair { Id x,y; };
static Pair vars[20], scope[4096];
static Id fuel,nvar,same,changed,attempts;
static Id flag(Id x) {return 1u<<(x&31);}
static bool clear(Id y,Id d,Id blocked) {
    if(!(mask[y]&blocked)) return true;
    if(!fuel) return false;
    --fuel;
    auto u=tm[y];
    if(u.atom()) {
        for(Id j=0;j<d;++j) if(scope[j].y==y) return false;
        return true;
    }
    return (!u.app() || clear(u.a,d,blocked)) && clear(u.b,d,blocked);
}
static bool match(Id x,Id y,Id d=0,Id blocked=0) {
    if(!fuel) return false;
    --fuel;
    auto u=tm[x], v=tm[y];
    if(u.ty!=v.ty) return false;
    if(!d && x==y) {
        // A shared subtree that matched literally must stay fixed. A
        // collision can discard a possible replacement, which is safe.
        same|=mask[x];
        return !(changed&same);
    }
    if(u.a==var) {
        for(Id j=d;j--;) {
            if(scope[j].x==x) return scope[j].y==y;
            if(scope[j].y==y) return false;
        }
        if(x==y) {same|=flag(x);return !(same&changed);}
        if((same&flag(x)) || !clear(y,d,blocked)) return false;
        for(Id j=0;j<nvar;++j) if(vars[j].x==x) return vars[j].y==y;
        if(nvar==std::size(vars)) return false;
        vars[nvar++]={x,y};changed|=flag(x);
        return true;
    }
    if(u.atom()) return x==y;
    if(u.app()) return v.app() && match(u.a,v.a,d,blocked) && match(u.b,v.b,d,blocked);
    if(u.a!=v.a || d>=std::size(scope)) return false;
    scope[d]={u.left(),v.left()};
    return match(u.b,v.b,d+1,blocked|flag(v.left()));
}
static bool hyps(Id p,Id q,Id left,Id used) {
    if(!left) return true;
    Id x=cell[p+left-1], saved=nvar,a=same,b=changed;
    for(Id i=0;i<left+__builtin_popcount(used);++i) if(!(used&(1u<<i))) {
        if(match(x,cell[q+i]) && hyps(p,q,left-1,used|(1u<<i))) return true;
        nvar=saved;same=a;changed=b;
        if(!fuel) break;
    }
    return false;
}
static bool fits(Id i,Id j) {
    fuel=2048;same=changed=nvar=0;
    if(!match(goal(j),goal(i))) return false;
    if(!hyps(pr[j].first,pr[i].first,len(i)-1,0)) return false;
    return nvar>0;
}
static Id query(Id i,Id k,Walk &walk) {
    if(k==none || !attempts) return none;
    --attempts;
    if(nodes[k].first!=end) {
        Id n=0;
        for(Id j=nodes[k].first;j!=none && n<24;j=links[j],++n) {
            if(j==pr[i].l || j==pr[i].r) continue;
            ++trials;
            if(fits(i,j)) return j;
        }
        return none;
    }
    Id t=walk.stack[--walk.count];
    Id hit=query(i,edge(k,tm[t].ty,false),walk);
    if(hit==none && attempts && tm[t].a!=var) {
        Id base=walk.count;
        walk.stack[walk.count++]=t;
        Id key=walk.take();
        hit=query(i,edge(k,key,false),walk);
        walk.count=base;
    }
    walk.stack[walk.count++]=t;
    return hit;
}
static void apply() {
    check(types.size()<(1u<<29) && tm.size()<low-2);
    head.assign(size()>1000000?head_count:1<<18,none);
    nodes.reserve(size()+64);
    nodes.resize(16,{none,none,none,end});
    links.resize(size(),none);
    mask.reserve(tm.size());
    for(Id t=0;t<tm.size();++t) {
        auto u=tm[t];
        mask.push_back(u.a==var?flag(t):u.a==con?0:u.lambda()?mask[u.b]:mask[u.a]|mask[u.b]);
    }
    auto refs=uses();
    auto live=reachable();
    Id total=0,bindings=0,by_rule[256]={};
    for(Id i=0;i<size();++i) {
        if(!live[i] || len(i)>=16) continue;
        auto q=pr[i];
        if(!mandatory(rule[i]) && q.l!=none && (refs[q.l]==1 || (q.r!=none && refs[q.r]==1))) {
            attempts=96;
            Walk w(goal(i));
            Id j=query(i,len(i),w);
            if(j!=none) {
                ++total;
                bindings+=nvar;
                ++by_rule[rule[i]];
                rule[i]='S';
                pr[i]={j,none,Id(args.size()),q.first};
                args.push_back(2*nvar);
                for(Id b=0;b<nvar;++b) {args.push_back(vars[b].x);args.push_back(vars[b].y);}
            } else stops+=!attempts;
        }
        bool flexible=false;
        for(Id j=q.first;j<pr[i+1].first;++j) if(mask[cell[j]]) {flexible=true;break;}
        if(flexible) insert(i);
        if((i&0x3fffff)==0) fprintf(stderr,"%u: %zu nodes %u changes\n",i,nodes.size(),total);
    }
    fprintf(stderr,"%zu nodes %lu probes %lu trials %lu cutoffs %u changes %u pairs\n",
            nodes.size(),probes,trials,stops,total,bindings);
    for(int k=0;k<256;++k) if(by_rule[k]) fprintf(stderr,"%c %u ",k,by_rule[k]);
    fputc('\n',stderr);
}
}
