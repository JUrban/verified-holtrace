// Estimate which free variables compete with a binder for a bit in
// the checker's projection masks. This influences term numbering only.
namespace native::palette {
// Each summary has at most six (multiplicity, variable) pairs.
// The variable number uses 20 bits. Saturate counts at 4095 and
// propagate only the most frequent variables through each node.
constexpr Id width=6, bits=20, mask=(1u<<bits)-1;
struct Summary {
    Id items[width]={};
    void merge(const Summary &r) {
        for(Id x:r.items) {
            if(!x) break;
            Id i=0;
            while(i<width && items[i] && (items[i]&mask)!=(x&mask)) ++i;
            if(i==width) {
                i=width-1;
                if(items[i]>=x) continue;
            } else if(items[i]) {
                Id n=std::min((items[i]>>bits)+(x>>bits),4095u);
                x=(x&mask)|(n<<bits);
            }
            while(i && items[i-1]<x) {items[i]=items[i-1];--i;}
            items[i]=x;
        }
    }
};
using Edge=std::pair<Id,Id>;
constexpr Id colors=~(0x11111111u|(1u<<15));
static void plan(Writer &w,bool sparse) {
    vector<Id> vars;
    vector<vector<Edge>> graph;
    {
        vector<Summary> free(tm.size());
        for(Id i=0;i<tm.size();++i) {
            auto t=tm[i];
            auto &m=free[i];
            if(t.a==con) continue;
            if(t.a==var) {
                check(vars.size()<=mask);
                m.items[0]=(1u<<bits)|Id(vars.size());
                vars.push_back(i);graph.emplace_back();
            } else if(t.app()) {
                m=free[t.a];m.merge(free[t.b]);
            } else {
                Id x=free[t.left()].items[0]&mask,k=0;
                for(Id b:free[t.b].items) {
                    if(!b) break;
                    Id y=b&mask;
                    if(x==y) continue;
                    m.items[k++]=b;
                    graph[x].emplace_back(y,b>>bits);
                    graph[y].emplace_back(x,b>>bits);
                }
            }
        }
    }
    vector<std::pair<uint64_t,Id>> order;
    for(Id i=0;i<vars.size();i++) if(!graph[i].empty()) {
        uint64_t weight=0;
        for(auto p:graph[i]) weight+=p.second;
        order.emplace_back(weight,i);
    }
    std::sort(order.rbegin(),order.rend());
    vector<Id> placed(vars.size());
    uint64_t spills=0;
    for(auto [weight,i]:order) {
        std::array<uint64_t,32> cost{};
        Id available=colors;
        for(auto [j,n]:graph[i]) if(placed[j]) {
            Id bit=placed[j];
            available&=~bit;
            cost[__builtin_ctz(bit)]+=n;
        }
        if(!available) {
            uint64_t best=UINT64_MAX;
            for(Id m=colors;m;m&=m-1) {
                Id bit=m&-m;
                auto n=cost[__builtin_ctz(bit)];
                if(n<best) {best=n;available=0;}
                if(n==best) available|=bit;
            }
            spills+=best;
        }
        // Only a singleton needs to be fixed before emission. Choose
        // a preferred position for high-degree variables first.
        if(sparse ? weight>=2048 : (weight>=32 || graph[i].size()>=16)) {
            Id shift=(i*0x9e3779b9u)>>27;
            Id after=available&(~0u<<shift);
            if(after) available=after;
            available&=-available;
        }
        w.positions[vars[i]]=available;
        if(!(available&(available-1))) placed[i]=available;
    }
    fprintf(stderr,"palette %zu variables %zu constrained %lu conflict weight\n",
            vars.size(),order.size(),spills);
}
}
