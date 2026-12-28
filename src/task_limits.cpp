// Best-effort diagnostics for the file-task adapter, only after rejection.
// Count the work needed for a *successful* traversal of the source. A bad
// candidate can also fail earlier. No result here can authorize a proof.
#include "task_trace.hpp"
#include <cstdio>
#define _Static_assert static_assert
#include "opaque.h"
#undef _Static_assert

namespace {
using U = uint64_t;
constexpr U frames = HT_TASK_FRAMES;
#ifdef HT_LONG_WALK
constexpr U t_visits = UINT64_MAX, sf_visits = UINT64_MAX;
#else
constexpr U t_visits = 1<<26, sf_visits = 1<<24;
#endif
constexpr U type_bit = U(1)<<32;
constexpr U mask = (U(1)<<31)-1;

struct Node {
    U tag,a,b;
    Node(const ht_pool &p,U id) {
        task::require(id && id<=p.used && p.used<=p.capacity,"missing graph node");
        U k=p.records[id-1].key;
        tag=k>>62; a=(k>>31)&mask; b=k&mask;
    }
};

U plus(U x,U y) { return x>UINT64_MAX-y ? UINT64_MAX : x+y; }
struct Work { U visits,peak; };

// One fixed substitution, binder or definition per walk. Repeated nodes
// cost one lookup here but contribute at every occurrence in the engine.
// A type ID and a term ID with the same number are unrelated.
struct Walk {
    const ht_declarations &d;
    const ht_projection &p;
    const char mode;
    const U arg;
    std::unordered_map<U,Work> done;
    Walk(const ht_inst &st,char m,U a=0):
        d(st.core.rules.decl),p(st.projection),mode(m),arg(a) {}

    Work count(U root) {
        std::vector<U> todo{root};
        while (!todo.empty()) {
            U key=todo.back(), id=key&mask;
            if (done.count(key)) { todo.pop_back(); continue; }
            // Bound the optional diagnostic even on a malformed file.
            task::require(todo.size()+done.size()<2000000,"large diagnostic");
            bool ty=key&type_bit, named=mode=='F' || mode=='C';
            Node n(ty ? d.types : named ? d.terms : p.pool,id);
            // Visit the right child first while the left one is pending.
            U right=0,left=0,cost=1;
            if (ty) {
                if (n.tag==2) { right=type_bit|n.b; left=type_bit|n.a; }
            } else if (mode=='P') {
                // close.S recurses on both branches. Each mask hit, even
                // the final free leaf, needs a frame.
                if (!(p.masks[id]&arg)) cost=0;
                else if (n.tag>=2) { right=n.b; if (n.tag==2) left=n.a; }
            } else if (mode=='T') {
                if (n.tag>=2) { right=n.b; left=n.tag==3 ? type_bit|n.a : n.a; }
                else if (n.tag==1) right=type_bit|n.b;
                else if (n.a) right=type_bit|Node(d.terms,n.a).b;
            } else if (mode=='C') {
                // seal.S visits both binder and body, then a leave marker.
                if (n.tag==3) { right=n.a; left=n.b; cost=2; }
                else if (n.tag==2) { right=n.b; left=n.a; }
                else right=type_bit|n.b;
            } else if (mode=='F' || (p.masks[id]&arg)) {
                if (n.tag==2) { right=n.b; left=n.a; }
                else if (n.tag==3 && (mode!='F' || n.a!=arg)) right=n.b;
            }
            if (right && !done.count(right)) { todo.push_back(right); continue; }
            if (left && !done.count(left)) { todo.push_back(left); continue; }
            Work a=left ? done.at(left) : Work{};
            Work b=right ? done.at(right) : Work{};
            U peak=mode=='P' ? cost+std::max(a.peak,b.peak)
                                 : std::max(a.peak,b.peak+bool(left))+(cost==2);
            done.emplace(key,Work{plus(cost,plus(a.visits,b.visits)),peak});
            todo.pop_back();
        }
        return done.at(root);
    }
};

void explain(const ht_inst &s,U tag,const uint8_t *data,size_t size,
             const ht_pin *next,file_result &result) {
    auto &c=s.core;
    auto &r=c.rules;
    auto &d=r.decl;
    auto &p=s.projection;
    auto report=[&](const char *what,Work w,U pending,U visits) {
        if (w.peak<=pending && w.visits<=visits) return false;
        result.retry_large = w.peak>pending && w.peak<=pending/frames*65536 &&
                             w.visits<=visits;
        char budget[64]="";
        if (visits!=UINT64_MAX)
            std::snprintf(budget,sizeof budget,", limit %lu",visits);
        std::snprintf(result.diagnosis,sizeof result.diagnosis,
            "at claim %lu, %s exceeds %s limit (source needs %lu pending entries, limit %lu, "
            "%s%lu visits%s). Other errors may also be present.",
            r.nthms+1,what,w.peak>pending ? "stack" : "visit",w.peak,pending,
            w.visits==UINT64_MAX ? "at least " : "",w.visits,budget);
        return true;
    };
    auto slot=[&](U i) {
        task::require(i<d.tms.used && d.tms.used<=d.tms.capacity,"missing term");
        return d.tms.words[i]>>32;
    };
    auto projected=[&](U id) {
        task::require(id && id<=p.filled && id<=d.terms.capacity,"unprojected term");
        return p.cache[id];
    };
    if (tag=='C' && next && next->name>=data && next->name<data+size) {
        auto start=next->name;
        while (start>data && start[-1]!='\n') --start;
        if (*start!='C' || start>=next->name) return;
        task::Cursor cursor{{reinterpret_cast<const char*>(start+1),size_t(next->name-start-1)}};
        Node eq(d.terms,slot(cursor.index(d.tms.used)));
        if (eq.tag!=2) return;
        Node lhs(d.terms,Node(d.terms,eq.a).b);
        Walk walk(s,'C');
        Work schema=walk.count(type_bit|lhs.b), rhs=walk.count(eq.b);
        report("C definition (seal)",{plus(schema.visits,rhs.visits),
            std::max(1+schema.peak,rhs.peak)},3*frames,1<<24);
        return;
    }
    if (tag!='t' || !r.pending || r.nthms>=c.limit) return;
    auto parent=[&](U i) {
        task::require(i<r.nthms,"missing parent");
        U a=c.ends[i],b=c.ends[i+1];
        task::require(a<b && b<=c.room,"missing parent cells");
        return std::make_pair(a,b);
    };
    if (r.pending=='F') {
        auto [a,b]=parent(r.right);
        Work total{};
        Walk w(s,'F',slot(r.left));
        for (;a<b-1;++a) {
            Work cell=w.count(slot(c.cells[a]));
            total={plus(total.visits,cell.visits),std::max(total.peak,cell.peak)};
        }
        if (report("F hypothesis scan",total,6*frames,sf_visits)) return;
    }
    if (p.filled<d.terms.used) {
        Node n(d.terms,p.filled+1);
        if (!p.fuel || p.pool.used==p.pool.capacity) {
            std::snprintf(result.diagnosis,sizeof result.diagnosis,
                "at claim %lu, projection %s exhausted",r.nthms+1,
                !p.fuel ? "visit budget" : "store");
        } else if (n.tag==3) {
            Work w=Walk(s,'P',1u<<(n.a%32)).count(projected(n.b));
            if (w.peak>frames) {
                result.retry_large = w.peak<=65536;
                std::snprintf(result.diagnosis,sizeof result.diagnosis,
                    "at claim %lu, binder projection needs %lu frames (stack limit %lu)",
                    r.nthms+1,w.peak,frames);
            }
        }
        return;
    }
    if (r.pending!='S' && r.pending!='T') return;
    bool types=r.pending=='T';
    auto [a,b]=parent(r.left);
    U bits=0;
    if (!types) {
        // sbind.S has replaced source slots by projected variable IDs.
        task::require(s.used<=s.capacity && !(s.used&1),"invalid substitution");
        for (U i=0;i<s.used;i+=2) {
            Node n(p.pool,s.ids[i]);
            task::require(!n.tag && n.a,"invalid variable");
            bits|=1u<<(n.a%32);
        }
    }
    Walk w(s,types ? 'T' : 'S',bits);
    for (;a<b;++a) {
        Work work=w.count(projected(slot(c.cells[a])));
        if (report(types ? "T (INST_TYPE)" : "S (INST)",work,6*frames,types ? t_visits : sf_visits))
            return;
    }
}
} // namespace

extern "C" void ht_report_limit(const ht_inst *s,uint64_t tag,const uint8_t *data,
                                size_t size,const ht_pin *next,file_result *result) {
    try {
        explain(*s,tag,data,size,next,*result);
    } catch (const std::exception &) {
        // A partial graph or failed allocation leaves the normal diagnosis.
        result->diagnosis[0]=0;
    }
}
