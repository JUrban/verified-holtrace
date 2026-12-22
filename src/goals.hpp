// Read requests exclusively from the specification. Use the proof only
// to locate candidates, number type operators, order the required pins
// and propose bijections of generated type-variable names.
#pragma once
#include "goal_tree.hpp"
#include <optional>
#include <sstream>

namespace task {
struct GoalHit {
    Id claim;
    Symbols labels;
};

struct GoalTask {
    Rows rows;
    std::vector<GoalHit> hits;
    string suffix;
    Symbols unconstrained;
};

inline string display_label(const string &name) {
    std::ostringstream s;
    s<<'"';
    for (unsigned char c:name) {
        if (c=='\\' || c=='"') s<<'\\'<<c;
        else if (c<32 || c>126) s<<"\\x"<<std::hex<<std::setw(2)<<std::setfill('0')<<unsigned(c);
        else s<<c;
    }
    return s.str()+'"';
}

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

    // Number type variables by first occurrence, consistently across the
    // whole formula. This permits a bijection, never a specialization.
    static string key(const Formula &f,std::vector<Id> *free=nullptr,
                      std::vector<string> *variables=nullptr) {
        using Var=std::pair<string,Id>;
        std::map<Var,std::vector<Id>> scope;
        std::set<Var> seen;
        std::vector<std::pair<Id,Var>> ends;
        std::ostringstream s;
        std::map<string,Id> vars;
        auto type=[&](auto &self,Id i)->void {
            const auto &t=f.types[i];
            s<<"(";
            if (t.name[0]=='\'') {
                auto [it,fresh]=vars.emplace(t.name,vars.size());
                if (fresh && variables) variables->push_back(t.name);
                s<<"'"<<it->second;
            } else {
                s<<t.name;
                for (Id a:t.args) self(self,a);
            }
            s<<")";
        };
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
                type(type,v.type);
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
                type(type,n.type);
            }
            s<<" ";
        }
        return s.str();
    }

    // Associate names with statements, not just with X slots. The exporter
    // may label an earlier proof of the same sequent. Compare in the goals
    // namespace first so unrelated labels need no type in the proof.
    std::vector<Symbols> goal_labels() {
        std::vector<Symbols> result(spec.requests.size());
        if (spec.exports.empty() || result.empty()) return result;
        std::map<string,size_t> local;
        std::map<string,std::vector<Id>> wanted;
        for (Id i=0;i<spec.requests.size();i++) {
            auto ws=spec.expand(spec.requests[i]);
            wanted[key(Formula(ws,local))].push_back(i);
        }
        for (const auto &[name,slot]:spec.exports) {
            Id root=spec.named.at(slot);
            if (root==SIZE_MAX || !proof.candidates.count(spec.shapes[root])) continue;
            auto ws=spec.expand(root);
            auto it=wanted.find(key(Formula(ws,local)));
            if (it!=wanted.end()) for (Id i:it->second) result[i].insert(name);
        }
        return result;
    }

    void check_labels(const Symbols &labels,const string &wanted) {
        for (const auto &name:labels) {
            auto it=proof.exports.find(name);
            if (it==proof.exports.end()) continue;
            Id root=proof.named.at(it->second);
            require(root!=SIZE_MAX && key(Formula(proof.expand(root),arity))==wanted,
                    "theorem label "+display_label(name)+" names a different sequent in the proof");
        }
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
            Words rep,declared;
            spec.emit_type(rep,pos.at(f.right(l)).second);
            spec.emit_type(declared,d.representation);
            require(rep==declared &&
                    Words(ws.begin()+pos[p].first,ws.begin()+end)==spec.expand(d.source) &&
                    f.nodes[f.left(abs_app)].name=="c"+a[1] &&
                    f.nodes[f.left(rep_app)].name=="c"+a[2] &&
                    t.name==op(proof.operators.at(a[0])) && t.args.size()+3==a.size(),
                    "A descriptor or predicate differs from D in goals");
            for (Id i=0;i<t.args.size();i++)
                require(f.types[t.args[i]].name=="'"+a[i+3],"wrong D parameter in goals");
        }
    }

    // Compare the declaration records themselves. Pruning can discard
    // the accompanying theorem. Follow only reachable node pairs, compare
    // types by spelling (independent of slot numbers), and ignore A's
    // witness proof index. It can be a different proof of nonemptiness.
    bool same_definition(const Trace::Definition &a,const Trace::Definition &b,
                         Trace::Renaming *rename=nullptr) const {
        // Generated type names are session counters. Require one consistent
        // bijection per declaration, including A's parameter order.
        Trace::Renaming forward,backward;
        auto invented=[](View x) {
            return x.size()>1 && x[0]=='?' && x.find_first_not_of("0123456789",1)==View::npos;
        };
        auto same_variable=[&](View x,View y) {
            if (!invented(x) || !invented(y)) return x==y;
            return forward.emplace(x,y).first->second==y && backward.emplace(y,x).first->second==x;
        };
        if (a.descriptor.size()!=b.descriptor.size()) return false;
        for (Id i=0;i<a.descriptor.size();i++) {
            const auto &x=a.descriptor[i], &y=b.descriptor[i];
            if (i<3 ? x!=y : !same_variable(x,y)) return false;
        }
        using Pair=std::pair<Id,Id>;
        std::vector<Pair> terms{{a.source,b.source}}, types;
        if (!a.descriptor.empty()) types.emplace_back(a.representation,b.representation);
        std::set<Pair> seen;
        while (!terms.empty()) {
            auto [i,j]=terms.back();
            terms.pop_back();
            if (!seen.emplace(i,j).second) continue;
            auto x=spec.terms[i], y=proof.terms[j];
            if (*x!=*y) return false;
            auto l=spec.payload(x), r=proof.payload(y);
            types.emplace_back(l.index(std::lower_bound(spec.types.begin(),spec.types.end(),x)-spec.types.begin()),
                               r.index(std::lower_bound(proof.types.begin(),proof.types.end(),y)-proof.types.begin()));
            if (*x=='e' || *x=='f') {
                for (int k=0;k<2;k++) terms.emplace_back(l.index(i),r.index(j));
                l.done();
                r.done();
            } else if (l.s!=r.s) return false;
        }
        seen.clear();
        while (!types.empty()) {
            auto [i,j]=types.back();
            types.pop_back();
            if (!seen.emplace(i,j).second) continue;
            auto x=spec.types[i], y=proof.types[j];
            if (*x!=*y) return false;
            if (*x=='a') {
                if (!same_variable(spec.payload(x).s,proof.payload(y).s)) return false;
            } else {
                auto l=spec.compound(i), r=proof.compound(j);
                if (l.name!=r.name || l.args.size()!=r.args.size()) return false;
                for (Id k=0;k<l.args.size();k++) types.emplace_back(l.args[k],r.args[k]);
            }
        }
        if (rename) for (auto [x,y]:forward) if (x!=y) rename->emplace(x,y);
        return true;
    }

    void pins(GoalTask &job,Symbols needed,bool allow_unrelated) {
        // Omitted policy symbols stay in Review::axiom_only for the
        // manifest absence check. A zero-request file leaves only the
        // symbols it did not specify unconstrained. Goal and definition
        // dependencies are always mandatory, even if also in the policy.
        for (auto v:ht_standard) {
            auto refs=Formula(Words(v.words,v.words+v.count),arity).statement();
            for (const auto &k:refs) {
                if (!owner.count(k) && spec.requests.empty()) job.unconstrained.insert(k);
                if (owner.count(k) && proof.owner.count(k)) needed.insert(k);
            }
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
            // Only a full match authorizes a spelling change. Re-encode
            // the specification itself, never the proof's proposed claim.
            // On mismatch the original exact pin stays in force.
            Trace::Renaming rename;
            if (same_definition(d,target,&rename) && !rename.empty())
                row=spec.expand(d.claim,nullptr,&rename);
            needed.insert(entry.uses.begin(),entry.uses.end());
            selected.emplace(target.order,std::move(row));
        }
        std::set<std::pair<Id,Id>> compared;
        for (const auto &[k,i]:owner) {
            auto it=proof.owner.find(k);
            if (it==proof.owner.end() || !compared.emplace(i,it->second).second) continue;
            const auto &a=spec.defs[i], &b=proof.defs[it->second];
            if (selected.count(b.order) || same_definition(a,b)) continue;
            string what=k[0]=='#' ? "type "+display_label(a.descriptor[0])
                                  : "constant "+display_label(k.substr(1));
            string issue="conflicting shared definition of "+what+
                " (check binder names and annotate inferred types)";
            require(allow_unrelated,issue);
            std::cerr<<"warning: "<<issue<<" allowed by --allow-unrelated-differences\n";
        }
        for (auto &item:selected) job.rows.push_back(std::move(item.second));
    }

public:
    Goals(View goals,View alleged):spec(goals),proof(alleged) {}
    GoalTask build(std::optional<Id> expected,bool allow_unrelated) {
        GoalTask job;
        auto &hits=job.hits;
        read(spec,Trace::Mode::goals,"goals");
        if (expected && *expected!=spec.requests.size())
            throw std::invalid_argument("expected "+std::to_string(*expected)+
                " requests, found "+std::to_string(spec.requests.size()));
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
        auto names=goal_labels();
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
        struct Request { Words words; std::vector<Id> free; string wanted; std::vector<string> vars; };
        struct Match { Id claim=SIZE_MAX, root=SIZE_MAX; std::vector<string> vars; };
        std::vector<Request> requests;
        std::map<string,Match> found;
        std::unordered_map<uint32_t,Id> next;
        for (Id root:spec.requests) {
            Request r;
            Trace::Positions pos;
            Formula f=checked(root,r.words,pos);
            needed.insert(f.refs.begin(),f.refs.end());
            r.wanted=key(f,&r.free,&r.vars);
            auto &labels=names[requests.size()];
            if (labels.empty())
                std::cerr<<"warning: goal "<<requests.size()+1<<" has no matching labelled theorem "
                         <<"in goals (CHEAT_TAC can request a subgoal without its assumptions)\n";
            check_labels(labels,r.wanted);
            found.try_emplace(r.wanted);
            requests.push_back(std::move(r));
        }
        for (const auto &r:requests) {
            auto shape=shapes[hits.size()];
            auto &list=proof.candidates.at(shape);
            Id &j=next[shape];
            const auto &match=found.at(r.wanted);
            while (match.claim==SIZE_MAX && j<list.size()) {
                auto [i,c]=list[j++];
                auto value=proof.expand(i);
                std::vector<string> vars;
                auto it=found.find(key(Formula(value,arity),nullptr,&vars));
                if (it!=found.end() && it->second.claim==SIZE_MAX)
                    it->second={c,i,std::move(vars)};
            }
            require(match.claim!=SIZE_MAX,"missing goal "+std::to_string(hits.size()+1)+
                    " (expected a claim without hypotheses)");
            Id claim=match.claim;
            auto &labels=names[hits.size()];
            hits.push_back({claim,std::move(labels)});
            if (match.vars!=r.vars)
                claim=tree.instantiate(claim,Formula(proof.expand(match.root),arity),match.vars,r.vars);
            tree.leaf(Formula(r.words,arity),r.free,claim);
        }
        job.rows.push_back(tree.finish(job.suffix));
        pins(job,std::move(needed),allow_unrelated);
        return job;
    }
};
} // namespace task
