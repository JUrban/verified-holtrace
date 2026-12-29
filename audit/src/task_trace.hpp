// Untrusted HOLTrace 1 proposal and rejection diagnostics. Record offsets
// let us expand selected claims, their dependencies and X requests.
#pragma once
#include "task_term.hpp"
#include <cstring>
#include <string_view>
#include <unordered_map>

namespace task {
using Rows = std::vector<Words>;
using View = std::string_view;

inline void require_claim(bool present,const string &key) {
    if (!present)
        throw std::invalid_argument("missing C or D claim for "+label(key)+
            ". If pruning dropped it, try scripts/task-prune.py on the original trace.");
}

struct Cursor {
    View s;
    size_t number() {
        size_t n=0, len=0;
        for (char c:s) {
            unsigned d;
            if ('0'<=c && c<='9') d=c-'0';
            else if ('A'<=c && c<='V') d=c-'A'+10;
            else break;
            require(n<=(SIZE_MAX-d)/32,"index overflow");
            n=n*32+d;
            len++;
        }
        require(len && (len==1 || s.front()!='0'),"invalid base-32 index");
        s.remove_prefix(len);
        if (!s.empty() && s.front()==' ') s.remove_prefix(1);
        return n;
    }
    Id index(size_t count) {
        require(!s.empty(),"missing reference");
        size_t k=View("!@#$%^&*()").find(s.front());
        if (k!=View::npos) {
            s.remove_prefix(1);
            require(k<count,"short reference out of range");
            return count-1-k;
        }
        if (s.front()=='-') {
            s.remove_prefix(1);
            k=number();
            require(k && k<=count,"relative reference out of range");
            return count-k;
        }
        k=number();
        require(k<count,"absolute reference out of range");
        return k;
    }
    string field() {
        size_t k=s.find(']');
        require(k!=View::npos && k,"invalid A descriptor");
        string result(s.substr(0,k));
        s.remove_prefix(k+1);
        return result;
    }
    void done() const { require(s.empty(),"extra record operands"); }
};

class Trace {
    friend class Goals;
    friend class Echo;
    struct Definition {
        Symbols keys;
        Id claim=SIZE_MAX;
        size_t order=0;
        Id source=SIZE_MAX; // operand of C, or predicate of A
        std::vector<string> descriptor;
        Id representation=SIZE_MAX;
    };
    struct TypeLine { string name; std::vector<Id> args; };
    std::vector<const char *> types, terms;
    std::map<string,size_t> operators{{"ind",0}};
    const std::map<string,size_t> *renumber=nullptr;
    std::vector<Definition> defs;
    std::vector<Id> subsets;
    std::map<string,Id> owner;
    size_t expanded=0;
    Id goal=SIZE_MAX;
    View file;
    const char *end;

    Cursor payload(const char *p) const {
        const char *q=static_cast<const char *>(memchr(p,'\n',end-p));
        require(q && q!=p,"empty or unterminated record");
        return {View(p+1,q-p-1)};
    }
    void put(Words &ws,unsigned w) {
        // A shared DAG can have a vastly larger tree expansion.
        require(++expanded<=(1u<<27),"proposal exceeds 2^27 expanded words");
        ws.push_back(w);
    }
    void put_name(Words &ws, View s) {
        require(!s.empty(),"empty name");
        for (unsigned char c:s) {
            require(c>32 && c<127,"invalid name byte");
            put(ws,c);
        }
        ws.back()+=256;
    }
    TypeLine compound(Id i) const {
        require(*types[i]=='b',"expected a compound type");
        auto c=payload(types[i]);
        size_t n=c.number();
        require(n<c.s.size(),"bad arity");
        std::vector<Id> args;
        for (size_t j=0;j<n;j++) args.push_back(c.index(i));
        return {string(c.s),std::move(args)};
    }
    using Renaming=std::map<View,View>;
    void emit_type(Words &ws,Id i,unsigned depth=0,const Renaming *rename=nullptr) {
        require(depth<=256,"type nesting exceeds 256");
        if (*types[i]=='a') {
            put(ws,517);
            View name=payload(types[i]).s;
            if (rename) {
                auto it=rename->find(name);
                if (it!=rename->end()) name=it->second;
            }
            put_name(ws,name);
            return;
        }
        auto [name,args]=compound(i);
        if (name=="bool") {
            require(args.empty(),"bool arity");
            put(ws,516);
        } else if (name=="fun") {
            require(args.size()==2,"fun arity");
            put(ws,518);
            for (Id a:args) emit_type(ws,a,depth+1,rename);
        } else {
            const auto &numbers=renumber ? *renumber : operators;
            auto it=numbers.find(name);
            require(it!=numbers.end() && operators.count(name),"unknown type operator "+name);
            put(ws,518); put(ws,519); put(ws,518);
            for (size_t k=0;k<it->second;k++) { put(ws,518); put(ws,516); }
            put(ws,516);
            for (Id a:args) { put(ws,518); emit_type(ws,a,depth+1,rename); }
            put(ws,516);
        }
    }
    using Positions=std::vector<std::pair<Id,Id>>; // word offset and annotated type
    Words expand(Id root,Positions *positions=nullptr,const Renaming *rename=nullptr) {
        Words ws;
        std::vector<Id> todo{root};
        while (!todo.empty()) {
            Id i=todo.back();
            todo.pop_back();
            const char *p=terms.at(i);
            Cursor c=payload(p);
            Id type=c.index(std::lower_bound(types.begin(),types.end(),p)-types.begin());
            if (positions) positions->emplace_back(ws.size(),type);
            if (*p=='e' || *p=='f') {
                put(ws,*p=='e' ? 514 : 515);
                Id a=c.index(i);
                todo.push_back(c.index(i));
                todo.push_back(a);
                c.done();
            } else if (*p=='c' && (c.s=="=" || c.s=="@")) {
                auto f=compound(type);
                require(f.name=="fun" && f.args.size()==2,"bad equality or choice type");
                put(ws,c.s=="=" ? 513 : 520);
                emit_type(ws,f.args[c.s=="=" ? 0 : 1],0,rename);
            } else {
                put(ws,512);
                put(ws,*p=='c' ? 'c' : 'v');
                put_name(ws,c.s);
                emit_type(ws,type,0,rename);
            }
        }
        return ws;
    }
    Id define(Symbols keys,Id source) {
        Id i=defs.size();
        for (const auto &s:keys)
            require(owner.emplace(s,i).second,"duplicate declaration of "+label(s));
        defs.push_back({std::move(keys),SIZE_MAX,0,source,{}});
        return i;
    }
    void subset(Cursor c) {
        Id rep_type=c.index(types.size());
        Id source=c.index(terms.size());
        c.index(claims);
        require(!c.s.empty() && c.s.front()==']',"expected A descriptor");
        c.s.remove_prefix(1);
        string name=c.field(), abs=c.field(), rep=c.field();
        size_t k=name=="prod" ? 1 : name=="num" ? 2 : 2+operators.size();
        require(operators.emplace(name,k).second,"duplicate type operator");
        subsets.push_back(define({op(k),"c"+abs,"c"+rep},source));
        defs.back().representation=rep_type;
        defs.back().descriptor={name,abs,rep};
        while (!c.s.empty()) defs.back().descriptor.push_back(c.field());
    }
    // A cheap prefilter for locating theorems anywhere in a file. Ignore
    // types and variable names here. Never use a hash to decide equality.
    std::vector<uint32_t> shapes;
    std::vector<Id> requests,standard;
    // A label can refer to any earlier theorem. Only keep labelled slots,
    // without an extra table proportional to the number of claims.
    std::map<string,Id> exports;
    std::map<Id,Id> named;
    static Id conclusion(Cursor c,Id count) {
        Id root=c.index(count);
        return c.s.empty() ? root : SIZE_MAX;
    }
    void resolve_names(std::set<Id> &older) {
        if (older.empty()) return;
        Id count=0,slot=0;
        for (const char *p=file.data();p<end && !older.empty();) {
            Cursor c=payload(p);
            if (*p>='c' && *p<='f') count++;
            if (*p=='t') {
                if (*older.begin()==slot) {
                    named[slot]=conclusion(c,count);
                    older.erase(older.begin());
                }
                slot++;
            }
            p=c.s.data()+c.s.size()+1;
        }
    }
    std::unordered_map<uint32_t,std::vector<std::pair<Id,Id>>> candidates;
    uint32_t shape(char tag,Cursor c) const {
        c.index(types.size());
        if (tag=='d') return 1;
        if (tag=='c') return uint32_t(std::hash<View>{}(c.s));
        uint32_t a=shapes[c.index(terms.size())], b=shapes[c.index(terms.size())];
        c.done();
        return (a*0x85ebca6bu + b*0xc2b2ae35u) ^ uint32_t(tag);
    }
public:
    size_t line=0, claims=0;
    explicit Trace(View bytes):file(bytes),end(bytes.data()+bytes.size()) {}
    void print_type_names(std::ostream &o) const {
        std::map<Id,string> labels;
        for (const auto &[name,k]:operators) if (k) labels.emplace(k,name);
        for (const auto &[k,name]:labels) {
            o<<"untrusted trace name: type#"<<k<<" = ";
            if (std::all_of(name.begin(),name.end(),[](unsigned char c){ return c>32 && c<127; }))
                o<<std::quoted(name);
            else o<<"<invalid name>";
            o<<"\n";
        }
    }
    enum class Mode { proposal, goals, proof };
    void read(Mode mode=Mode::proposal,bool unpublish=false) {
        constexpr View magic="HOLTrace 1\n";
        line=1;
        require(file.substr(0,magic.size())==magic,"expected HOLTrace 1 header");
        char pending=0;
        Id def=SIZE_MAX, axiom=SIZE_MAX;
        Cursor last{};
        size_t last_count=0;
        std::set<Id> older;
        for (const char *p=file.data()+magic.size();p<end;) {
            ++line;
            const char *record=p;
            Cursor c=payload(record);
            char tag=*record;
            p=c.s.data()+c.s.size()+1;
            if (pending=='X' && tag!='t')
                throw std::invalid_argument("X must be followed immediately by t");
            if (tag=='a' || tag=='b') types.push_back(record);
            else if (tag>='c' && tag<='f') {
                if (mode==Mode::goals || !candidates.empty()) shapes.push_back(shape(tag,c));
                terms.push_back(record);
            } else if (tag=='t') {
                require(pending,"claim without an inference");
                ++claims;
                last=c;
                last_count=terms.size();
                if (mode==Mode::goals && pending=='X') {
                    require(c.index(terms.size())==axiom,"X claim must repeat the requested term");
                    c.done();
                }
                if (mode==Mode::proof && !candidates.empty()) {
                    Cursor claim=c;
                    Id root=claim.index(terms.size());
                    if (claim.s.empty()) {
                        auto it=candidates.find(shapes[root]);
                        if (it!=candidates.end()) it->second.emplace_back(root,claims-1);
                    }
                }
                if (pending=='C' || pending=='D') {
                    Id root=c.index(terms.size());
                    c.done();
                    if (defs[def].claim==SIZE_MAX) {
                        defs[def].claim=root;
                        defs[def].order=claims;
                    }
                }
                pending=0;
            } else if (tag=='/') {
                if (mode==Mode::proposal) continue;
                Id slot=c.index(claims);
                require(!c.s.empty() && exports.emplace(string(c.s),slot).second,
                        "empty or duplicate theorem label");
                if (slot==claims-1) named[slot]=conclusion(last,last_count);
                else if (!named.count(slot)) older.insert(slot);
            } else {
                require(View("RUBVEFPZSTCADX").find(tag)!=View::npos,"unsupported record");
                require(!pending || pending=='C' || (unpublish && (pending=='A' || pending=='D')),
                        pending=='A' || pending=='D' ?
                        "overlapping inferences after A/D. If pruning omitted a claim, use "
                        "build/holtrace-goals-large --stream or scripts/task-prune.py on the original trace." :
                        "overlapping inferences (one inference per claim)");
                pending=tag;
                if (tag=='C') {
                    Id source=c.index(terms.size());
                    require(!c.s.empty(),"missing definition name");
                    def=define({"c"+string(c.s)},source);
                } else if (tag=='A') {
                    subset(c);
                } else if (tag=='D') {
                    def=subsets[c.index(subsets.size())];
                    c.done();
                } else if (tag=='X') {
                    axiom=c.index(terms.size());
                    Words ax=expand(axiom);
                    c.done();
                    bool ok=false;
                    for (auto v:ht_standard)
                        if (v.count==ax.size() && std::equal(ax.begin(),ax.end(),v.words)) ok=true;
                    if (mode==Mode::goals) (ok ? standard : requests).push_back(axiom);
                    else require(ok,"X is outside the fixed eta, choice and infinity policy");
                }
            }
        }
        require(!pending || (unpublish && (pending=='C' || pending=='A' || pending=='D')),
                "unfinished inference at EOF");
        if (mode!=Mode::proposal) { resolve_names(older); return; }
        require(claims,"expected a final claim");
        goal=last.index(last_count);
        require(last.s.empty(),"last claim has hypotheses");
    }

    Rows propose() {
        std::map<string,size_t> arity;
        Rows rows{expand(goal)};
        Symbols needed=Formula(rows[0],arity).statement();
        for (auto v:ht_standard) {
            Symbols xs=Formula(Words(v.words,v.words+v.count),arity).statement();
            needed.insert(xs.begin(),xs.end());
        }
        // Keep D in claim order (possibly later than the corresponding A).
        std::map<size_t,Words> selected;
        while (!needed.empty()) {
            string key=*needed.begin();
            needed.erase(needed.begin());
            auto found=owner.find(key);
            if (found==owner.end()) continue; // reported by the task reviewer
            const auto &d=defs[found->second];
            if (selected.count(d.order)) continue;
            require_claim(d.claim!=SIZE_MAX,key);
            Words ws=expand(d.claim);
            Entry e=Formula(ws,arity).declaration();
            require(e.defines==d.keys,"declaration claim differs for "+label(key));
            needed.insert(e.uses.begin(),e.uses.end());
            selected.emplace(d.order,std::move(ws));
        }
        for (auto &item:selected) rows.push_back(std::move(item.second));
        return rows;
    }
};
} // namespace task
