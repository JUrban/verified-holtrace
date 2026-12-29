// Factor two frequent derivations through proved, reusable open sequents.
// All added claims travel with the proof. Only this offline tool knows
// about symmetry and modus ponens. The checkers perform primitive steps.
namespace native::schemes {
static Id add(char c,Id l,Id r,Id aux,std::initializer_list<Id> row) {
    check(extra.size()<low && extra_cell.size()+row.size()<none);
    Id j=extra.size(),start=extra_cell.size();
    extra_cell.insert(extra_cell.end(),row);
    extra.push_back({{l,r,aux,start},Id(extra_cell.size()),c});
    return high|j;
}
static Id bind(Id x,Id a,Id y,Id b) {
    Id base=args.size();
    args.insert(args.end(),{4,x,a,y,b});
    return base;
}
// A repeated term moves the wire index but leaves the machine's named
// index unchanged. Share every new application to preserve the layout.
static vector<Id> head,link;
static Id &bucket(Id a,Id b) {
    Id hash=a*0x9e3779b9u+b*0x45d9f3bu;
    return head[(hash^(hash>>16))&(head.size()-1)];
}
static void index_apps() {
    Id cap=1024;
    while(cap<tm.size() && cap<1u<<27) cap*=2;
    head.assign(cap,none);link.resize(tm.size());
    for(Id i=0;i<tm.size();++i) if(tm[i].app()) {
        Id &h=bucket(tm[i].a,tm[i].b);
        link[i]=h;h=i;
    }
}
static Id app(Id t,Id a,Id b) {
    Id &h=bucket(a,b);
    for(Id i=h;i!=none;i=link[i]) if(tm[i].a==a && tm[i].b==b) {
        check(tm[i].ty==t);return i;
    }
    check(tm.size()<low-2);
    tm.push_back({t,a,b});
    link.push_back(h);
    return h=tm.size()-1;
}
static Id binary(Id example,Id x,Id y) {
    auto u=tm[example],v=tm[u.a];
    return app(u.ty,app(v.ty,v.a,x),y);
}
static bool op(Id g,string_view name) {
    return tm[g].app() && tm[tm[g].a].app() && named(tm[tm[g].a].a,name);
}
static Id lhs(Id g) { return tm[tm[g].a].b; }
static Id rhs(Id g) { return tm[g].b; }
static Id root(Id g) { return tm[tm[g].a].a; }
static Id fresh(Id ty,string_view name) {
    names.push_back(name);
    link.push_back(none);
    tm.push_back({ty,var,Id(names.size()-1)});
    return tm.size()-1;
}

struct Sym { Id eq,rev,refl,template_id=none,x=none,y=none,hits=0; };
static std::unordered_map<Id,Sym> sym;
static Id reverse_proof(Id i) {
    if(rule[i]!='P') return none;
    Id j=pr[i].l;
    if(rule[j]!='E' || rule[pr[j].l]!='E') return none;
    Id k=pr[j].l;
    Id src=pr[k].r;
    Id x=goal(src),y=goal(i);
    if(!op(x,"=") || !op(y,"=") || root(x)!=root(y) || lhs(x)!=rhs(y) || rhs(x)!=lhs(y))
        return none;
    if(rule[pr[k].l]!='R' || pr[pr[k].l].aux!=root(x) ||
       rule[pr[i].r]!='R' || rule[pr[j].r]!='R') return none;
    return src;
}
static void prove_sym(Sym &t,Id xy) {
    Id x=t.x=fresh(tm[lhs(xy)].ty,"htSymX"), y=t.y=fresh(tm[lhs(xy)].ty,"htSymY");
    Id a=binary(xy,x,y),b=binary(xy,y,x);
    auto direction=[&](Id v, Id p, Id q) {
        // p is v=w, q is w=v. Apply (=) to p, then apply both
        // functions to v and transport reflexivity across the result.
        Id h=add('U',none,none,p,{p,p});
        Id vv=binary(xy,v,v);
        Id r=add('R',none,none,v,{vv});
        Id f=add('E',t.refl,h,none,{p,binary(t.eq,tm[p].a,tm[q].a)});
        Id e=add('E',f,r,none,{p,binary(t.rev,vv,q)});
        return add('P',e,r,none,{p,q});
    };
    Id l=direction(y,b,a),r=direction(x,a,b);
    t.template_id=add('Z',l,r,none,{binary(t.rev,a,b)});
}
static void symmetry(const vector<Id> &refs,const vector<unsigned char> &live) {
    Id count=0,groups=0;
    for(Id i=0;i<size();++i) if(live[i]) {
        Id j=reverse_proof(i);
        if(j==none || refs[pr[i].l]!=1 || refs[pr[pr[i].l].l]!=1) continue;
        Id k=pr[pr[i].l].l, eq=root(goal(j));
        auto &t=sym.try_emplace(eq,Sym{goal(k),goal(pr[i].l),pr[k].l}).first->second;
        ++t.hits;
    }
    for(Id i=0;i<size();++i) if(live[i]) {
        Id j=reverse_proof(i);
        if(j==none || refs[pr[i].l]!=1 || refs[pr[pr[i].l].l]!=1) continue;
        Id p=goal(j);
        auto &t=sym.at(root(p));
        if(t.hits<14) continue;
        if(t.template_id==none) {prove_sym(t,p);++groups;}
        Id s=add('S',t.template_id,none,bind(t.x,lhs(p),t.y,rhs(p)),{binary(t.rev,p,goal(i))});
        pr[i].l=s;pr[i].r=j;
        ++count;
    }
    fprintf(stderr,"symmetry %u instances %u lemmas\n",count,groups);
}

// If the right premise of MP is supplied by instantiating a closed
// implication theorem, derive the corresponding open theorem once.
// A Z step discharges hypotheses modulo alpha. If the names differ
// and equality is still possible, keep the old proof instead.
static bool could_agree(Id x,Id y,int depth=8) {
    if(x==y) return true;
    auto u=tm[x],v=tm[y];
    if(u.ty!=v.ty) return false;
    if(!depth) return true;
    if(u.atom() || v.atom()) return u.a==var && v.a==var;
    if(u.lambda()!=v.lambda()) return false;
    return (u.lambda() || could_agree(u.a,v.a,depth-1)) && could_agree(u.b,v.b,depth-1);
}
static bool ambiguous(Id a,Id g) {
    for(Id t=pr[a].first;t+1<pr[a+1].first;++t)
        if(cell[t]!=g && could_agree(cell[t],g)) return true;
    return false;
}
struct MP { Id instance=none; };
static void modus(const vector<Id> &refs,const vector<unsigned char> &live) {
    std::unordered_map<Id,MP> saved;
    Id count=0,direct=0;
    for(Id i=0;i<size();++i) {
        if(!live[i] || rule[i]!='P') continue;
        Id k=pr[i].l,j=pr[i].r;
        if(k>=i || j>=i || rule[j]!='S' || refs[j]!=1 || len(j)!=1) continue;
        Id source=pr[j].l,imp=goal(j);
        if(source>=j) continue;
        Id pattern=goal(source);
        if(len(source)!=1 || !op(imp,"==>") || !op(pattern,"==>") ||
           rhs(imp)!=goal(i) || root(pattern)!=root(imp)) continue;
        Id a=none,m=k;
        if(rule[k]=='P' && refs[k]==1 && pr[k].l<k && rule[pr[k].l]=='Z') {
            Id z=pr[k].l;
            if(refs[z]!=1 || pr[z].l!=pr[k].r) continue;
            a=pr[z].l;m=pr[z].r;
            if(a>=z || m>=z || goal(a)!=lhs(imp) || len(a)!=len(i) || ambiguous(a,rhs(imp))) continue;
        } else if(len(i)!=2 || cell[pr[i].first]!=lhs(imp)) continue;
        if(rule[m]!='S' || refs[m]!=1) continue;
        Id base=pr[m].l;
        if(base>=m) continue;
        Id g=goal(base);
        if(len(base)!=2 || !op(g,"=") || !op(lhs(g),"==>") || rhs(lhs(g))!=rhs(g) ||
           root(lhs(g))!=root(pattern)) continue;
        Id p=lhs(lhs(g)),q=rhs(g);
        if(p==q || tm[p].a!=var || tm[q].a!=var || cell[pr[base].first]!=p) continue;
        Id &lemma=saved[source].instance;
        if(lemma==none) {
            Id s=add('S',base,none,bind(p,lhs(pattern),q,rhs(pattern)),
                     {lhs(pattern),binary(g,pattern,rhs(pattern))});
            lemma=add('P',s,source,none,{lhs(pattern),rhs(pattern)});
        }
        Id subst=pr[j].aux;
        if(a==none) {
            pr[i]={lemma,none,subst,pr[i].first};
            rule[i]='S';
            ++direct;
        } else {
            Id h=add('S',lemma,none,subst,{lhs(imp),rhs(imp)});
            Id start=extra_cell.size();
            for(Id t=pr[a].first;t+1<pr[a+1].first;++t)
                if(cell[t]!=rhs(imp)) extra_cell.push_back(cell[t]);
            Id z=add('Z',a,h,none,{binary(g,lhs(imp),rhs(imp))});
            extra[z&low].proof.first=start;
            pr[i].l=z;
            pr[i].r=a;
        }
        ++count;
    }
    fprintf(stderr,"modus ponens %u instances (%u direct) %zu lemmas\n",count,direct,saved.size());
}
static void apply() {
    auto refs=uses();
    auto live=reachable();
    index_apps();
    symmetry(refs,live);
    modus(refs,live);
}
}
