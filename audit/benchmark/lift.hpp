// Learn an open lemma from a short subproof. A term can be abstracted
// only if no rule in the subproof inspects its structure. For example
// composing two instances of conjunction elimination inspects both
// conjunctions but can leave all three conjuncts unspecified.
namespace native::lift {
using namespace schemes;
using Hash=uint64_t;
constexpr Id limit=32, parameters=16;
static vector<unsigned char> rigid;
static Id touched[2048],nt,steps[limit],ns,fuel;
static Id actual[parameters],formal[parameters],count;
static void fix(Id v) {
    if(!rigid[v] && nt<std::size(touched)) {
        touched[nt++]=v;rigid[v]=1;
    }
}
static void equation(Id g) {
    fix(g);fix(tm[g].a);fix(root(g));
}
static bool skeleton(Id x,Id y,Id a) {
    if(!fuel) return false;
    --fuel;
    auto u=tm[x],v=tm[y];
    if(u.a==var) {
        for(Id j=a+1;j<=a+args[a];j+=2)
            if(args[j]==x) return args[j+1]==y;
    }
    fix(y);
    if(u.atom()) return x==y;
    // No descent under binders. An entire abstraction may still
    // be an argument of a substitution.
    return u.app() && v.app() && skeleton(u.a,v.a,a) && skeleton(u.b,v.b,a);
}
static Id hyp(Id i) {return len(i)==2?cell[pr[i].first]:none;}
static bool inspect(Id i) {
    for(Id k=0;k<ns;++k) if(steps[k]==i) return true;
    if(len(i)>2 || ns>=limit) return false;
    Id g=goal(i);
    auto [l,r,a,f]=pr[i];
    if(rule[i]=='R') equation(g);
    else if(rule[i]=='S') {
        if(args[a]>parameters*2 || len(l)!=len(i)) return false;
        for(Id k=0;k<len(i);++k)
            if(!skeleton(cell[pr[l].first+k],cell[f+k],a)) return false;
    } else if(rule[i]!='U') {
        if(r==none || !inspect(l) || !inspect(r) || ns>=limit) return false;
        Id x=goal(l),y=goal(r),h=hyp(l),j=hyp(r);
        switch(rule[i]) {
        case 'V':
            if(rhs(x)!=lhs(y)) return false;
            equation(x);equation(y);equation(g);
            break;
        case 'E':
            equation(x);equation(y);equation(g);
            fix(lhs(g));fix(rhs(g));
            break;
        case 'P':
            if(lhs(x)!=y) return false;
            equation(x);
            break;
        case 'Z':
            equation(g);
            if(h==y) h=none;
            if(j==x) j=none;
            break;
        default: return false;
        }
        // Reject merges that need an alpha conversion or would need
        // sorting the new variables in a multi-hypothesis sequent.
        if((h!=none && j!=none && h!=j) || (h!=none?h:j)!=hyp(i)) return false;
    }
    steps[ns++]=i;
    return true;
}
static Hash mix(Hash x,Id y) {return (x^y)*1099511628211ULL;}
static Hash shape(Id t,Hash h) {
    if(!fuel) return 0;
    --fuel;
    auto u=tm[t];
    if(!rigid[t]) {
        Id j=0;
        while(j<count && actual[j]!=t) ++j;
        if(j==parameters) {fuel=0;return 0;}
        if(j==count) actual[count++]=t;
        return mix(mix(h,high|j),u.ty);
    }
    return u.app()?shape(u.b,shape(u.a,mix(h,none))):mix(h,t);
}
static Hash analyze(Id i) {
    while(nt) rigid[touched[--nt]]=0;
    ns=count=0;fuel=1024;
    if(!inspect(i) || nt==std::size(touched)) return 0;
    Hash h=len(i);
    for(Id k=pr[i].first;k<pr[i+1].first;++k) h=shape(cell[k],h);
    return count && fuel?h:0;
}
static Id general(Id t) {
    if(!rigid[t]) {
        for(Id k=0;k<count;++k) if(actual[k]==t) return formal[k];
        return t;
    }
    auto u=tm[t];
    if(!u.app()) return t;
    Id l=general(u.a),r=general(u.b);
    return app(u.ty,l,r);
}
static Id prove() {
    Id proof[limit];
    for(Id k=0;k<ns;++k) {
        auto dep=[&](Id j) {
            for(Id s=0;s<k;++s) if(steps[s]==j) return proof[s];
            check(j==none);return none;
        };
        Id i=steps[k];
        auto [l,r,a,f]=pr[i];
        if(rule[i]=='S') {
            Id start=args.size();
            args.push_back(args[a]);
            for(Id p=a+1;p<=a+args[a];p+=2) {
                args.push_back(args[p]);
                args.push_back(general(args[p+1]));
            }
            a=start;
        } else {
            l=dep(l);r=dep(r);
            if(a!=none) a=general(a);
        }
        Id g=general(goal(i));
        proof[k]=len(i)==1?add(rule[i],l,r,a,{g}):add(rule[i],l,r,a,{general(hyp(i)),g});
    }
    return proof[ns-1];
}
static std::string prefix="htLift";
static Id placeholder(Id k,Id ty) {
    static std::array<std::unordered_map<Id,Id>,parameters> table;
    static std::array<std::string,parameters> labels;
    if(labels[k].empty()) labels[k]=prefix+std::to_string(k);
    auto &m=table[k];
    auto it=m.find(ty);
    if(it!=m.end()) return it->second;
    return m[ty]=fresh(ty,labels[k]);
}
struct Group { Id gain=0,cost=0,instances=0,lemma=none; };
struct Change {Id i,group;};
static void apply() {
    for(auto name:names) {
        while(name.substr(0,prefix.size())==prefix) prefix+="X";
    }
    auto refs=uses();
    vector<Id> cost(size());
    vector<unsigned char> eligible(size());
    rigid.resize(tm.size());
    std::unordered_map<Hash,Id> index;
    vector<Group> groups;
    vector<Change> changes;
    for(Id i=0;i<size();++i) {
        if(len(i)>2) continue;
        auto [l,r,a,f]=pr[i];
        if(r==none) {
            if(rule[i]=='U' || rule[i]=='R' || rule[i]=='S') eligible[i]=cost[i]=1;
            continue;
        }
        if(!eligible[l] || !eligible[r] || eligible[l]+eligible[r]>=64) continue;
        eligible[i]=1+eligible[l]+eligible[r];
        Id gain=(refs[l]==1?cost[l]:0)+(refs[r]==1?cost[r]:0);
        // In P(Z(a,b),a) both uses of a can disappear.
        if(rule[i]=='P' && rule[l]=='Z' && refs[l]==1 && refs[r]==2 && pr[l].l==r)
            gain+=cost[r];
        cost[i]=gain+1;
        if(!gain) continue;
        Hash key=analyze(i);
        if(!key) continue;
        auto [it,ins]=index.try_emplace(key,groups.size());
        if(ins) groups.push_back({0,ns,0,none});
        auto &g=groups[it->second];
        ++g.instances;g.gain+=gain;
        changes.push_back({i,it->second});
    }
    fprintf(stderr,"lift %zu candidates %zu shapes\n",changes.size(),groups.size());
    index.clear();
    index_apps();
    vector<std::pair<Id,Proof>> rewrite;
    Id learned=0;
    for(auto [i,id]:changes) {
        auto &g=groups[id];
        if(g.instances<3 || g.gain<=g.cost+1) continue;
        check(analyze(i)!=0);
        for(Id k=0;k<count;++k) formal[k]=placeholder(k,tm[actual[k]].ty);
        if(g.lemma==none) {
            g.lemma=prove();++learned;
        } else {
            // The hash groups candidates. Only use the lemma when its
            // entire generalized sequent agrees, including its hypothesis.
            auto &proof=extra[g.lemma&low];
            if(proof.limit-proof.proof.first!=len(i) ||
               extra_cell[proof.limit-1]!=general(goal(i)) ||
               (len(i)==2 && extra_cell[proof.proof.first]!=general(hyp(i)))) continue;
        }
        Id a=args.size();
        args.push_back(2*count);
        for(Id k=0;k<count;k++) args.insert(args.end(),{formal[k],actual[k]});
        rewrite.emplace_back(i,Proof{g.lemma,none,a,pr[i].first});
    }
    // Keep source derivations intact until every lemma has been built.
    for(auto [i,p]:rewrite) {pr[i]=p;rule[i]='S';}
    fprintf(stderr,"lift %u lemmas %zu substitutions before pruning\n",learned,rewrite.size());
}
}
