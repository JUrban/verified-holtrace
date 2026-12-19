// Count original bytes and declarations that are private to intermediate
// sequents. Keep all inference records, their explicit inputs and every
// other sequent. Reachability includes both children of every retained term.
#include "implicit.hpp"

static void footprint(const char *path, const char *family, const char *out) {
    using Mask=uint16_t;
    static constexpr const char *families[]={
        "E","EF","V","Bs","BsV","EFVBs","EFVBsP","STs",
        "EFVBsPZ","EFVBPZUR","EFVBsPZSTUR"
    };
    constexpr size_t n=sizeof families/sizeof *families;
    // Bit n represents the unchanged input.
    static_assert(n<15);
    constexpr Mask all=(1u<<(n+1))-1;
    Mask masks[256]={};
    for (size_t i=0;i<n;++i)
        for (const char *p=families[i];*p;++p)
            masks[(unsigned char)*p]|=Mask(1u<<i);
    // Exclusive edges only. Uses also counts A witnesses and exports.
    std::vector<Mask> omit(proofs.size());
    for (Id i=0;i<proofs.size();++i)
        for (Id j:{proofs[i].left,proofs[i].right})
            if (j!=none && uses[j]==1) omit[j]=masks[rule[i]]&masks[rule[j]];
    check(!omit.back());
    std::vector<Proof>().swap(proofs);
    std::vector<unsigned char>().swap(uses);

    struct Node {Id l,r,len;};
    struct Count {uint64_t claims=0,cells=0,claim_bytes=0,nodes=0,node_bytes=0;};
    std::vector<Node> graph;
    graph.reserve(terms);
    std::vector<Mask> live(terms);
    Count histogram[all+1]={};
    File f(path);
    Id thms=0,tys=0;
    line=1;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        ++line;
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && endp-p<INT32_MAX);
        cur=p+1;
        Id bytes=Id(endp+1-p);
        auto keep=[&]() {live[index_arg(graph.size())]=all;};
        switch (*p) {
        case 'a': case 'b':
            ++tys;
            break;
        case 'c': case 'd':
            graph.push_back({none,none,bytes});
            break;
        case 'e': case 'f': {
            index_arg(tys);
            Id l=index_arg(graph.size()), r=index_arg(graph.size());
            check(cur==endp);
            graph.push_back({l,r,bytes});
            break;
        }
        case 'X': case 'R': case 'B': case 'U': case 'F': case 'C':
            keep();
            break;
        case 'A':
            index_arg(tys);
            keep();
            break;
        case 'S':
            index_arg(thms);
            while (cur<endp) keep();
            break;
        case 't': {
            check(thms<omit.size());
            Mask remove=omit[thms];
            Id a=start[thms],b=start[thms+1];
            for (Id k=a;k<b;++k) live[cells[k]]|=all^remove;
            Count &h=histogram[remove];
            ++h.claims;
            h.cells+=b-a;
            h.claim_bytes+=bytes;
            ++thms;
            break;
        }
        default:
            check(strchr("EVPZTD/",*p) && *p);
        }
    }
    check(tys==types && graph.size()==terms && thms==omit.size());
    // Declarations have topological order. One reverse pass computes
    // transitive closure for every experiment independently.
    for (Id i=terms;i--;) {
        Node a=graph[i];
        if (a.l!=none) {
            live[a.l]|=live[i];
            live[a.r]|=live[i];
        }
        Count &h=histogram[all^live[i]];
        ++h.nodes;
        h.node_bytes+=a.len;
    }
    // Unused terms even before the experiment are not a saving.
    const Count &unused=histogram[all];
    printf(",\"unused_terms\":%lu,\"unused_bytes\":%lu,\"private\":{",
           unused.nodes,unused.node_bytes);
    for (size_t i=0;i<n;++i) {
        Count total;
        for (size_t m=0;m<=all;++m) if (m&(1u<<i)) {
            const Count &h=histogram[m];
            total.claims+=h.claims;
            total.cells+=h.cells;
            total.claim_bytes+=h.claim_bytes;
            total.nodes+=h.nodes;
            total.node_bytes+=h.node_bytes;
        }
        check(total.nodes>=unused.nodes && total.node_bytes>=unused.node_bytes);
        printf("%s\"%s\":{\"claims\":%lu,\"cells\":%lu,\"claim_bytes\":%lu,"
               "\"terms\":%lu,\"term_bytes\":%lu}",i?",":"",families[i],
               total.claims,total.cells,total.claim_bytes,
               total.nodes-unused.nodes,total.node_bytes-unused.node_bytes);
    }
    printf("}");
    if (out) {
        Mask bit=0;
        for (size_t i=0;i<n;++i) if (!strcmp(families[i],family)) {
            check(strspn(family,"EFVBPZUR")==strlen(family));
            bit=1u<<i;
        }
        check(bit);
        std::vector<Node>().swap(graph);
        pack(f,out,bit,omit,live);
    }
}
