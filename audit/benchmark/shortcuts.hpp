// Conservative local replacements. Both their operands and the original
// named conclusion are retained in the emitted proof.
namespace native {
static bool named(Id i,string_view s) {
    return tm[i].a==con && names[tm[i].b]==s;
}
static bool assumption(Id i,Id t) {
    for(Id j=pr[i].first;j+1<pr[i+1].first;++j)
        if(cell[j]==t) return true;
    return false;
}
static void shortcuts() {
    auto refs=uses();
    vector<Id> prior(tm.size(),none);
    Id truth=none,eqt=0,via=0,gen=0;
    for(Id i=0;i<size();++i) {
        auto [l,r,aux,f]=pr[i];
        Id g=goal(i);
        auto u=tm[g];
        if(named(g,"T") && len(i)==1) truth=i;
        if(!mandatory(rule[i]) && l!=none && (!refs[l] || refs[l]==1 || (r!=none && refs[r]==1))) {
            if(u.app() && tm[u.a].app() && named(tm[u.a].a,"=")) {
                Id x=tm[u.a].b,y=u.b;
                // EQT_INTRO can use deduction antisymmetry with TRUTH.
                if(r!=none && goal(r)==x && truth!=none && goal(truth)==y &&
                   len(i)==len(r) && !assumption(r,y)) {
                    pr[i]={r,truth,none,f};rule[i]='Z';++eqt;
                } else if(len(i)==1 && prior[x]!=none && prior[y]!=none) {
                    pr[i]={prior[x],prior[y],none,f};rule[i]='Z';++via;
                }
            }
            // If a beta instance specializes a closed, previously proved
            // open body, apply the substitution directly to that body.
            if(rule[i]=='P' && len(i)==1 && rule[l]=='S' && rule[pr[l].l]=='B') {
                Id body=tm[goal(pr[l].l)].b;
                if(prior[body]!=none) {
                    pr[i]={prior[body],none,pr[l].aux,f};
                    rule[i]='S';++gen;
                }
            }
        }
        if(len(i)==1 && prior[g]==none) prior[g]=i;
    }
    fprintf(stderr,"truth %u two closed proofs %u specialized bodies %u\n",eqt,via,gen);
}
}
