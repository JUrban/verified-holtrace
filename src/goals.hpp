// Read requests exclusively from the specification. Use the proof only
// to locate candidates, number type operators and order the required pins.
#pragma once
#include "goal_tree.hpp"
#include <sstream>

namespace task {
class Goals {
    Trace spec,proof;
    std::map<string,size_t> arity;
    std::map<string,Id> owner;

    static void read(Trace &t,Trace::Mode mode,const string &what) {
        try { t.read(mode); }
        catch (const std::invalid_argument &e) {
            throw std::invalid_argument(what+" line "+std::to_string(t.line)+": "+e.what());
        }
    }

    // Canonical key for candidate selection. Bind by (name,type) with
    // shadowing. Keep free names and every type, including vacuous binders.
    static string key(const Formula &f,std::vector<Id> *free=nullptr) {
        using Var=std::pair<string,Id>;
        std::map<Var,std::vector<Id>> scope;
        std::set<Var> seen;
        std::vector<std::pair<Id,Var>> ends;
        std::ostringstream s;
        for (Id i=0;i<f.nodes.size();i++) {
            while (!ends.empty() && ends.back().first==i) {
                scope[ends.back().second].pop_back();
                ends.pop_back();
            }
            const auto &n=f.nodes[i];
            s<<n.tag<<" ";
            if (n.tag==514) continue;
            if (n.tag==515) {
                const auto &v=f.nodes[++i];
                Var name{v.name,v.type};
                scope[name].push_back(i);
                ends.emplace_back(n.end,name);
                f.print_type(s,v.type);
            } else {
                if (n.tag==512) {
                    Var name{n.name,n.type};
                    auto &stack=scope[name];
                    if (!stack.empty()) s<<stack.back();
                    else {
                        s<<std::quoted(n.name);
                        if (free && n.name[0]=='v' && seen.insert(name).second)
                            free->push_back(i);
                    }
                }
                f.print_type(s,n.type);
            }
            s<<" ";
        }
        return s.str();
    }

    // In addition to typechecking the decoded task, check the redundant
    // HOLTrace annotations on all nodes of each selected specification row.
    Formula checked(Id root,Words &ws,Trace::Positions &pos) {
        ws=spec.expand(root,&pos);
        Formula f(ws,arity);
        for (Id i=0;i<pos.size();i++) {
            Words ty;
            spec.emit_type(ty,pos[i].second);
            f.p=ty.data();
            f.limit=f.p+ty.size();
            require(f.type()==f.nodes.at(i).type && f.p==f.limit,"wrong type annotation in goals");
        }
        f.p=f.limit=nullptr;
        return f;
    }

    // C claims change only the defined variable to a constant. For D
    // check the A predicate, type parameters and both conversion names.
    void check_source(const Trace::Definition &d,const Formula &f,
                      const Words &ws,const Trace::Positions &pos) {
        Id l=f.lhs(0);
        if (d.descriptor.empty()) {
            Words source=ws;
            source.at(pos.at(l).first+1)='v';
            require(source==spec.expand(d.source),"C operand differs from its claim in goals");
        } else {
            Id p=f.left(l), end=pos.at(f.nodes[p].end).first;
            Id rep_app=f.lhs(f.right(0)), abs_app=f.right(rep_app);
            const auto &t=f.types[f.nodes[abs_app].type];
            const auto &a=d.descriptor;
            require(Words(ws.begin()+pos[p].first,ws.begin()+end)==spec.expand(d.source) &&
                    f.nodes[f.left(abs_app)].name=="c"+a[1] &&
                    f.nodes[f.left(rep_app)].name=="c"+a[2] &&
                    t.name==op(proof.operators.at(a[0])) && t.args.size()+3==a.size(),
                    "A descriptor or predicate differs from D in goals");
            for (Id i=0;i<t.args.size();i++)
                require(f.types[t.args[i]].name=="'"+a[i+3],"wrong D parameter in goals");
        }
    }

    void pins(Rows &rows,Symbols needed) {
        // As with propose, pin the policy symbols present in the proof.
        // A short proof can end before the specification's full bootstrap.
        for (auto v:ht_standard) {
            auto refs=Formula(Words(v.words,v.words+v.count),arity).statement();
            for (const auto &k:refs) if (proof.owner.count(k)) needed.insert(k);
        }
        std::map<Id,Words> selected;
        while (!needed.empty()) {
            string key=*needed.begin();
            needed.erase(needed.begin());
            auto found=owner.find(key);
            if (found==owner.end()) continue; // Review guards missing dependencies
            const auto &d=spec.defs[found->second];
            auto actual=proof.owner.find(key);
            require(actual!=proof.owner.end(),"proof lacks "+label(key));
            const auto &target=proof.defs[actual->second];
            require(target.claim!=SIZE_MAX && d.claim!=SIZE_MAX,
                    "missing C or D claim for "+label(key));
            if (selected.count(target.order)) continue;
            Words row;
            Trace::Positions pos;
            Formula f=checked(d.claim,row,pos);
            auto entry=f.declaration();
            require(entry.defines==target.keys,"different declared symbols for "+label(key));
            for (const auto &k:entry.defines)
                require(owner.count(k) && owner.at(k)==found->second,"inconsistent pin for "+label(k));
            check_source(d,f,row,pos);
            needed.insert(entry.uses.begin(),entry.uses.end());
            selected.emplace(target.order,std::move(row));
        }
        for (auto &item:selected) rows.push_back(std::move(item.second));
    }

public:
    Goals(View goals,View alleged):spec(goals),proof(alleged) {}
    Rows build(string &suffix,std::vector<Id> &hits) {
        read(spec,Trace::Mode::goals,"goals");
        for (Id i:spec.standard) {
            Words ws;
            Trace::Positions pos;
            checked(i,ws,pos); // only well-typed standard X records are exempt
        }
        std::vector<uint32_t> shapes;
        for (Id i:spec.requests) {
            shapes.push_back(spec.shapes[i]);
            proof.candidates.try_emplace(shapes.back());
        }
        std::vector<uint32_t>().swap(spec.shapes);
        read(proof,Trace::Mode::proof,"proof");
        std::vector<uint32_t>().swap(proof.shapes);
        // Only names common to both traces can supply a type pin.
        // operator numbers are injective in each trace, even with prod
        // and num reserved. The image checks the actual introduction order.
        spec.renumber=&proof.operators;
        for (const auto &[name,id]:spec.owner) if (name[0]=='c') owner.emplace(name,id);
        for (const auto &[name,k]:spec.operators) {
            auto i=proof.operators.find(name);
            if (k && i!=proof.operators.end())
                require(owner.emplace(op(i->second),spec.owner.at(op(k))).second,"aliased types");
        }
        GoalTree tree(proof.claims,proof.operators);
        Symbols needed;
        struct Request { Words words; std::vector<Id> free; string wanted; };
        std::vector<Request> requests;
        std::map<string,Id> found;
        std::unordered_map<uint32_t,Id> next;
        for (Id root:spec.requests) {
            Request r;
            Trace::Positions pos;
            Formula f=checked(root,r.words,pos);
            needed.insert(f.refs.begin(),f.refs.end());
            r.wanted=key(f,&r.free);
            found.emplace(r.wanted,SIZE_MAX);
            requests.push_back(std::move(r));
        }
        for (const auto &r:requests) {
            auto shape=shapes[hits.size()];
            auto &list=proof.candidates.at(shape);
            Id &j=next[shape];
            Id &claim=found.at(r.wanted);
            while (claim==SIZE_MAX && j<list.size()) {
                auto [i,c]=list[j++];
                auto value=proof.expand(i);
                auto it=found.find(key(Formula(value,arity)));
                if (it!=found.end() && it->second==SIZE_MAX) it->second=c;
            }
            require(claim!=SIZE_MAX,"missing goal "+std::to_string(hits.size()+1)+
                    " (expected a claim without hypotheses)");
            hits.push_back(claim);
            tree.leaf(Formula(r.words,arity),r.free,claim);
        }
        Rows rows{tree.finish(suffix)};
        if (!spec.requests.empty()) pins(rows,std::move(needed));
        return rows;
    }
};
} // namespace task
