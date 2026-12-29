// Hash-cons complete named sequents, including the exact hypothesis
// sequence. Recheck equality on collisions, then keep the earliest proof.
namespace native {
static void merge_equal() {
    Id cap=1024;
    while(cap<size() && cap<high) cap*=2;
    vector<Id> buckets(cap,none), next(size()), canon(size());
    Id n=0,counts[256]={};
    for(Id i=0;i<size();++i) {
        auto &q=pr[i];
        if(q.l!=none) q.l=canon[q.l];
        if(q.r!=none) q.r=canon[q.r];
        canon[i]=i;
        Id h=0;
        for(Id j=q.first;j<pr[i+1].first;++j) h=(h+cell[j])*0x9e3779b9u;
        Id &first=buckets[(h^(h>>16))&(cap-1)];
        for(Id j=first;j!=none;j=next[j]) {
            if(len(i)!=len(j) || goal(i)!=goal(j)) continue;
            if(std::equal(cell.begin()+q.first,cell.begin()+pr[i+1].first,cell.begin()+pr[j].first)) {
                canon[i]=j;++n;++counts[rule[i]];break;
            }
        }
        if(canon[i]==i) {next[i]=first;first=i;}
    }
    fprintf(stderr,"%u repeated sequents",n);
    for(Id k=0;k<256;k++) if(counts[k]) fprintf(stderr," %c %u",k,counts[k]);
    fputc('\n',stderr);
}
}
