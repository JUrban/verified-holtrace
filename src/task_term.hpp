// Runtime decoding for ht_expected_term (proof/expect_tokens.ml).
// The same decoded tree drives validation, dependency collection and display.
#pragma once
#include "file_task.h"
#include <algorithm>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace task {
using Words = std::vector<uint16_t>;
using std::string;
using Symbols = std::set<string>;  // c<name> or #<type operator number>
inline void require(bool ok, const char *what) {
    if (!ok) throw std::invalid_argument(what);
}
inline void require(bool ok, const string &what) {
    if (!ok) throw std::invalid_argument(what);
}
inline string op(size_t k) { return "#" + std::to_string(k); }
inline string label(const string &s) {
    if (s[0]=='c') return "constant " + s.substr(1);
    return "type" + s + (s=="#1" ? " (prod)" : s=="#2" ? " (num)" : "");
}
struct Entry {
    Symbols defines, uses;
};

// Type equality is structural. IDs are local to one formula.
using Id = size_t;
struct Type {
    string name;                         // bool, ->, 'var, #n
    std::vector<Id> args;
    bool operator<(const Type &b) const {
        return std::tie(name,args) < std::tie(b.name,b.args);
    }
};
struct Node {
    unsigned tag;
    string name;
    Id type, end;                        // exclusive preorder end
};
class Formula {
    friend class Goals;
    friend class GoalTree;
    friend class Echo;
    const uint16_t *p, *limit;
    std::map<string,size_t> &arities;
    std::map<Type,Id> intern;
    std::vector<Type> types;
    std::vector<Node> nodes;
    Symbols refs;
    Id boolean;

    Id add(Type t) {
        auto [i, fresh]=intern.emplace(t,types.size());
        if (fresh) types.push_back(std::move(t));
        return i->second;
    }
    Id arrow(Id a, Id b) { return add({"->",{a,b}}); }
    unsigned word() {
        require(p!=limit,"incomplete vector");
        return *p++;
    }
    string name() {
        string s;
        for (;;) {
            unsigned w=word(), c=w&255;
            require(w<512 && c>32 && c<127,"invalid name byte");
            s+=char(c);
            if (w>=256) return s;
        }
    }
    Id type(unsigned depth=0) {
        require(depth<=256,"type nesting exceeds 256");
        switch (word()) {
        case 516: return boolean;
        case 517: return add({"'"+name(),{}});
        case 518: break;
        default: throw std::invalid_argument("invalid type or raw Ind leaf");
        }
        if (p==limit || *p!=519) {
            Id a=type(depth+1);
            return arrow(a,type(depth+1));
        }
        // ht_tyapp = Fun Ind (Fun (ht_stamp k) (ht_tyargs args)).
        ++p;
        require(word()==518,"bad type operator");
        size_t k=0;
        while (p!=limit && *p==518) {
            ++p;
            require(word()==516,"bad operator stamp");
            ++k;
        }
        require(word()==516,"bad stamp terminator");
        Type t{op(k),{}};
        while (p!=limit && *p==518) {
            ++p;
            t.args.push_back(type(depth+1));
        }
        require(word()==516,"bad argument terminator");
        auto [i, fresh]=arities.emplace(t.name,t.args.size());
        require((fresh || i->second==t.args.size()) && (k || t.args.empty()),
                "inconsistent arity for "+label(t.name));
        if (k) refs.insert(t.name);
        return add(std::move(t));
    }
    Id left(Id i) const {
        require(nodes[i].tag==514,"expected application in declaration");
        return i+1;
    }
    Id right(Id i) const { return nodes[left(i)].end; }
    Id lhs(Id i) const {
        Id partial=left(i);
        require(nodes[left(partial)].tag==513,"expected defining equality");
        return right(partial);
    }
    bool constant(Id i) const {
        return nodes[i].tag==512 && nodes[i].name[0]=='c';
    }
    // A user variable is identified by BOTH spelling and type. Declarations
    // of the same variable may nest. A subset law has three extra r leaves.
    void closed(const std::set<Id> &exceptions={}) const {
        using Key=std::pair<string,Id>;
        std::multiset<Key> bound;
        std::vector<std::pair<Id,std::multiset<Key>::iterator>> scopes;
        for (Id i=0;i<nodes.size();i++) {
            while (!scopes.empty() && scopes.back().first==i) {
                bound.erase(scopes.back().second);
                scopes.pop_back();
            }
            const auto &n=nodes[i];
            if (n.tag==515) {
                const auto &v=nodes[++i];
                scopes.push_back({n.end,bound.emplace(v.name,v.type)});
            } else if (n.tag==512 && !constant(i) && !exceptions.count(i) &&
                       !bound.count({n.name,n.type})) {
                throw std::invalid_argument("free variable "+n.name.substr(1)+
                                            " (expected a closed term)");
            }
        }
    }
    void print_type(std::ostream &o, Id id) const {
        const auto &t=types[id];
        if (t.name[0]=='\'') { o<<"(tv "<<std::quoted(t.name.substr(1))<<")"; return; }
        if (!t.args.empty()) o<<"(";
        if (t.name=="#0") o<<"ind";
        else if (t.name[0]=='#') o<<"type"<<t.name;
        else o<<t.name;
        for (Id a:t.args) { o<<" "; print_type(o,a); }
        if (!t.args.empty()) o<<")";
    }
    // Display sugar only. Match NUMERAL (BIT0/BIT1 ... _0) by spelling.
    // Fall back to the full application for nonstandard or large arguments.
    bool numeral(std::ostream &o, Id i) const {
        uint64_t value=0;
        unsigned bit=0;
        while (nodes[i].tag==514 && bit<64) {
            const auto &f=nodes[left(i)].name;
            if (f=="cBIT1") value|=uint64_t(1)<<bit;
            else if (f!="cBIT0") return false;
            ++bit;
            i=right(i);
        }
        if (nodes[i].name!="c_0") return false;
        o<<value;
        return true;
    }

    static void identifier(std::ostream &o,const string &s) {
        string name=s.substr(1);
        if (name.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
                                   "0123456789_'")==string::npos &&
            !(name[0]>='0' && name[0]<='9'))
            o<<name;
        else o<<s[0]<<std::quoted(name);
    }
public:
    Formula(const Words &ws, std::map<string,size_t> &arity)
        :Formula(ws,arity,true) {}
private:
    // The A operand is a predicate. Echo checks its arrow type before
    // applying it to the variable in the representation law.
    Formula(const Words &ws, std::map<string,size_t> &arity,bool statement)
        :p(ws.data()),limit(p+ws.size()),arities(arity),boolean(add({"bool",{}})) {
        // Iterative even for very deep application spines. In reverse
        // preorder both children's types and subtree ends are already known.
        while (p!=limit) {
            Node n{word(),{},0,nodes.size()+1};
            if (n.tag==512) {
                n.name=name();
                require(n.name.size()>1 && (n.name[0]=='c' || n.name[0]=='v') &&
                        n.name!="c=" && n.name!="c@","invalid variable or constant");
                if (n.name[0]=='c') refs.insert(n.name);
                n.type=type();
            } else if (n.tag==513 || n.tag==520) {
                Id a=type();
                n.type=n.tag==513 ? arrow(a,arrow(a,boolean)) : arrow(arrow(a,boolean),a);
            } else require(n.tag==514 || n.tag==515,"invalid term token");
            nodes.push_back(std::move(n));
        }
        require(!nodes.empty(),"empty formula");
        for (Id i=nodes.size();i--;) {
            auto &n=nodes[i];
            if (n.tag!=514 && n.tag!=515) continue;
            require(i+1<nodes.size(),"missing first operand");
            const auto &a=nodes[i+1];
            require(a.end<nodes.size(),"missing second operand");
            const auto &b=nodes[a.end];
            n.end=b.end;
            if (n.tag==515) {
                require(a.tag==512 && !constant(i+1),"binder must be a user variable");
                n.type=arrow(a.type,b.type);
            } else {
                const auto &f=types[a.type];
                require(f.name=="->" && f.args[0]==b.type,"ill-typed application");
                n.type=f.args[1];
            }
        }
        require(nodes[0].end==nodes.size(),"trailing term tokens");
        if (statement) require(nodes[0].type==boolean,"expected a Boolean formula");
    }
public:
    Symbols statement() const { closed(); return refs; }

    Entry declaration() const {
        // Match exactly ht_defeq or SND(ht_bijections ...), see
        // proof/typed_pins.ml and proof/type_rules.ml. Simple typing
        // already forces all arrow domains, ranges and equality instances.
        Id l=lhs(0), b=right(0);
        Symbols keys;
        Id body;
        if (constant(l)) {
            keys.insert(nodes[l].name);
            body=b;
            closed();
        } else {
            // (p r) = (rep (abs r) = r)
            body=left(l);
            Id rep_app=lhs(b), rep=left(rep_app), abs_app=right(rep_app), abs=left(abs_app);
            require(constant(rep) && constant(abs) && nodes[rep].name!=nodes[abs].name,
                    "invalid subset conversions");
            std::set<Id> rs{right(l),right(abs_app),right(b)};
            for (Id r:rs)
                require(nodes[r].name=="vr" && nodes[r].type==nodes[right(l)].type,
                        "expected the same variable r in subset law");
            closed(rs);
            const auto &t=types[nodes[abs_app].type];
            require(t.name[0]=='#' && t.name!="#0","expected a new subset type");
            std::set<Id> vars;
            for (Id a:t.args)
                require(types[a].name[0]=='\'' && vars.insert(a).second,
                        "expected distinct type parameters");
            keys={t.name,nodes[abs].name,nodes[rep].name};
        }
        for (Id i=body;i<nodes[body].end;i++)
            require(!constant(i) || !keys.count(nodes[i].name),"recursive definition");
        Symbols uses=refs;
        for (const auto &s:keys) uses.erase(s);
        return {keys,uses};
    }
    void print(std::ostream &o) const {
        std::vector<Id> ends;
        for (Id i=0;i<nodes.size();i++) {
            const auto &n=nodes[i];
            if (i && nodes[i-1].tag!=514) o<<" ";
            if (n.tag==514 || n.tag==515) {
                o<<(n.tag==514 ? "(" : "(lambda");
                ends.push_back(n.end);
                if (n.tag==514) continue;
            } else {
                if (n.tag==512) o<<"("<<n.name[0]<<" "<<std::quoted(n.name.substr(1))<<" ";
                else o<<(n.tag==513 ? "(= " : "(@ ");
                print_type(o,n.tag==512 ? n.type : types[n.type].args[n.tag==513 ? 0 : 1]);
                o<<")";
            }
            while (!ends.empty() && ends.back()==i+1) { o<<")"; ends.pop_back(); }
        }
        o<<"\n";
    }

    // Fully parenthesize applications. No recursive descent on terms,
    // even on the large equation pins in the machine-proof tasks.
    void infix(std::ostream &o) const {
        static const Symbols binary{
            "c==>", "c/\\", "c\\/", "c+", "c-", "c*", "cEXP", "cDIV", "cMOD",
            "c<", "c<=", "c>", "c>=", "cIN", "cSUBSET", "cUNION", "cINTER"};
        struct Part { Id node; string text; };
        std::vector<Part> todo{{0,{}}};
        auto term=[&](Id i) { todo.push_back({i,{}}); };
        auto text=[&](string s) { todo.push_back({0,std::move(s)}); };
        while (!todo.empty()) {
            auto [i,s]=std::move(todo.back());
            todo.pop_back();
            if (!s.empty()) { o<<s; continue; }
            const auto &n=nodes[i];
            if (n.tag==512) { identifier(o,n.name); continue; }
            if (n.tag==513 || n.tag==520) { o<<(n.tag==513 ? "(=)" : "(@)"); continue; }
            Id binder=i;
            string prefix="\\";
            if (n.tag==514) {
                Id f=left(i), x=right(i);
                const auto &a=nodes[f];
                if (a.name=="cNUMERAL" && numeral(o,x)) continue;
                if (a.tag==514) {
                    const auto &op=nodes[left(f)];
                    if (op.tag==513 || binary.count(op.name)) {
                        o<<"(";
                        text(")"); term(x);
                        text(op.tag==513 ? " = " : " "+op.name.substr(1)+" ");
                        term(right(f));
                        continue;
                    }
                }
                if (nodes[x].tag==515 && (a.tag==520 || a.name=="c!" ||
                                           a.name=="c?" || a.name=="c?!")) {
                    prefix=a.tag==520 ? "@" : a.name.substr(1);
                    binder=x;
                } else {
                    o<<"(";
                    text(")"); term(x);
                    if (a.name=="c~") o<<"~";
                    else { text(" "); term(f); }
                    continue;
                }
            }
            const auto &v=nodes[binder+1];
            o<<"("<<prefix;
            identifier(o,v.name);
            o<<":";
            print_type(o,v.type);
            o<<". ";
            text(")"); term(binder+2);
        }
        o<<"\n";
    }
};
} // namespace task
