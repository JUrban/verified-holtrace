// Optional search for witnesses. Only the two verified stages can accept.
// Each S uses an absolute theorem number and no substitution pairs. All
// type and term indices in the appendix are negative local distances.
#include "goals.hpp"
#include <cstdio>
#ifdef HT_GOALS
#include "anchors.h"
#endif

namespace task {
class Echo {
#ifdef HT_GOALS
    // HOLTrace numbers subset operators by introduction order. Suggest
    // a permutation as a prefix of unused type-variable rows. Each
    // swap acts on the result of all previous swaps, including when
    // the two traces introduce the same operators in a different order.
    static string swaps(const Trace &spec,const Trace &proof) {
        std::vector<std::pair<Id,Id>> moves;
        string out;
        for (const auto &[name,id]:spec.operators) {
            auto it=proof.operators.find(name);
#ifdef HT_SHEET
            if (it==proof.operators.end()) continue;
#endif
            require(it!=proof.operators.end(),"missing type operator "+name);
            Id from=id, to=it->second;
            for (auto [x,y]:moves)
                from=from==x ? y : from==y ? x : from;
            if (from==to) continue;
            moves.emplace_back(from,to);
            out+="a%"+GoalTree::number(from)+"-"+GoalTree::number(to)+"\n";
        }
        return out;
    }

    // Each probe starts with its own local type rows. Rebuild the
    // representation type last so b2-1-2 fun can refer to it by -2.
    // The verified reader and the streaming engine both check the rows.
    static string probe(const Trace &spec,const Trace::Definition &d) {
        string out;
        const auto &fields=d.descriptor;
        Id arity=fields.size()-3;
        for (Id i=0;i<arity;++i) out+="a"+fields[i+3]+"\n";
        std::map<Id,Id> seen;
        auto emit=[&](auto &visit,Id i,unsigned depth)->Id {
            require(depth<=256,"probe type nesting exceeds 256");
            auto it=seen.find(i);
            if (it!=seen.end()) return it->second;
            const char *row=spec.types.at(i);
            if (*row=='a') out+="a"+string(spec.payload(row).s)+"\n";
            else {
                auto [name,args]=spec.compound(i);
                for (Id &j:args) j=visit(visit,j,depth+1);
                out+="b"+GoalTree::number(args.size());
                for (Id j:args) out+="-"+GoalTree::number(seen.size()-j);
                out+=GoalTree::after_number(name)+"\n";
            }
            Id slot=seen.size();
            seen.emplace(i,slot);
            return slot;
        };
        emit(emit,d.representation,0);
        out+="b"+GoalTree::number(arity);
        for (Id i=0;i<arity;++i) out+="-"+GoalTree::number(seen.size()+arity-i);
        return out+GoalTree::after_number(fields[0])+"\nb2-1-2 fun\nc-1 "+fields[2]+"\n";
    }
#endif
public:
    Rows rows;
    string suffix;
    std::vector<struct vector> vectors;

    void propose(View gs,View bs) {
        Trace spec(gs), proof(bs);
        spec.read(Trace::Mode::goals,true);
        for (Id i:spec.requests) proof.candidates.try_emplace(spec.shapes.at(i));
#ifdef HT_INTRO
        proof.read(Trace::Mode::proof,true);
#else
        proof.read(Trace::Mode::proof);
#endif
        spec.renumber=&proof.operators;

        std::map<string,size_t> arity;
        std::map<string,std::pair<Id,Id>> found;
        std::vector<string> keys;
        for (Id i:spec.requests) {
            keys.push_back(Goals::key(Formula(spec.expand(i),arity)));
            found.emplace(keys.back(),std::make_pair(SIZE_MAX,SIZE_MAX));
        }
        GoalTree appendix(proof.operators);
#ifdef HT_GOALS
        appendix.bytes.insert(0,swaps(spec,proof));
#endif
        std::unordered_map<uint32_t,Id> cursor;
        for (size_t j=0;j<keys.size();++j) {
            auto shape=spec.shapes.at(spec.requests[j]);
            auto &list=proof.candidates.at(shape);
            auto &k=cursor[shape];
            auto &match=found.at(keys[j]);
            while (match.first==SIZE_MAX && k<list.size()) {
                auto candidate=list[k++];
                auto key=Goals::key(Formula(proof.expand(candidate.first),arity));
                auto it=found.find(key);
                if (it!=found.end() && it->second.first==SIZE_MAX) it->second=candidate;
            }
            require(match.first!=SIZE_MAX,"no witness for request "+std::to_string(j+1));
            appendix.import_term(Formula(proof.expand(match.first),arity),{});
            appendix.bytes+="S"+GoalTree::number(match.second)+"\nt!\n";
        }

        Symbols needed={"cT","c!","c/\\","c==>","c?","cF","c~","cONE_ONE","cONTO"};
#ifdef HT_GOALS
        // A copy suggests a spelling only. The reader checks binding and
        // the engine checks the exact original declaration and the copy.
        const Symbols basis=needed;
#endif
        for (const auto &[name,id]:spec.owner) if (name[0]=='c') needed.insert(name);
#ifdef HT_INTRO
        std::map<Id,Words> constants;
        std::set<Id> subsets;
        auto spelling=[&](const Words &eq) {
            // A marker proposes a spelling. It is not a request witness.
            GoalTree local(proof.operators);
            local.import_term(Formula(eq,arity),{});
            appendix.bytes+=local.bytes+"a#\n";
        };
        for (const auto &name:needed) {
            auto it=proof.owner.find(name);
#ifdef HT_SHEET
            // The verified reader independently computes the intersection
            // from both namespaces. This only selects comparison hints.
            if (it==proof.owner.end()) continue;
#else
            if (it==proof.owner.end() && basis.count(name) && !spec.owner.count(name)) continue;
#endif
            require(it!=proof.owner.end(),"missing declaration for "+name.substr(1));
            const auto &d=proof.defs.at(it->second);
            if (!d.descriptor.empty()) {
                subsets.insert(it->second);
                continue;
            }
            auto eq=proof.expand(d.source);
            auto other=spec.owner.find(name);
            bool copy=other!=spec.owner.end() &&
                      spec.expand(spec.defs.at(other->second).source)!=eq;
            if (!copy && basis.count(name)) {
                // The released vectors have a constant on the left.
                // The original C operand has the corresponding variable.
                auto claim=eq;
                auto v=std::find(claim.begin(),claim.end(),512);
                require(v!=claim.end() && v+1!=claim.end() && v[1]=='v',"bad C operand");
                v[1]='c';
                copy=true;
                for (auto vec:ht_required)
                    if (vec.count==claim.size() && std::equal(claim.begin(),claim.end(),vec.words))
                        copy=false;
            }
            if (copy) spelling(eq);
            constants.emplace(it->second,std::move(eq));
        }
        // Repeat the representation law after all answers. The engine
        // checks it against the directory installed by the original A.
        // The D index counts subset declarations only, starting at zero.
        string laws;
        Rows companions;
        for (Id i=0;i<proof.subsets.size();++i) if (subsets.count(proof.subsets[i])) {
            const auto &d=proof.defs.at(proof.subsets[i]);
            const auto &desc=d.descriptor;
            GoalTree local(proof.operators);
            auto predicate=proof.expand(d.source);
            Id pred=local.import_term(Formula(predicate,arity,false),{}).front();
            auto ty=local.types.at(local.nodes.at(pred).type);
            require(ty.name=="->" && ty.args.at(1)==local.boolean,"bad A predicate type");
            Id rep=ty.args.at(0);
            Type result{op(proof.operators.at(desc.at(0))),{}};
            for (Id j=3;j<desc.size();++j)
                result.args.push_back(local.add({"'"+desc[j],{}}));
            Id t=local.add(std::move(result));
            Id a=local.node(local.arrow(rep,t),512,"c"+desc[1]);
            Id r=local.node(local.arrow(t,rep),512,"c"+desc[2]);
            Id y=local.node(rep,512,"vr");
            Id lhs=local.app(pred,y);
            Id rhs=local.eq(local.app(r,local.app(a,y)),y);
            Id law=local.eq(lhs,rhs);
            local.leaves.push_back({0,law});
            string terms;
            auto eq=local.finish(terms);
            auto other=spec.owner.at("c"+desc[1]);
            if (spec.expand(spec.defs.at(other).source)!=predicate) spelling(eq);
            laws+="D"+GoalTree::number(i)+"\n"+terms+"t!\n";
            companions.push_back(std::move(eq));
        }
#else
        std::map<size_t,Id> pins;
        for (const auto &name:needed) {
            auto it=proof.owner.find(name);
            require(it!=proof.owner.end(),"missing declaration for "+name.substr(1));
            const auto &d=proof.defs.at(it->second);
            require(d.claim!=SIZE_MAX,"missing C or D claim for "+name.substr(1)+
                    " (see scripts/task-prune.py)");
#ifdef HT_GOALS
            if (!pins.count(d.order)) {
                auto other=spec.owner.find(name);
                bool copy=other!=spec.owner.end() &&
                          spec.expand(spec.defs.at(other->second).source)!=proof.expand(d.source);
                Words eq=proof.expand(d.claim);
                if (!copy && basis.count(name)) {
                    copy=true;
                    for (auto v:ht_required)
                        if (v.count==eq.size() && std::equal(eq.begin(),eq.end(),v.words)) copy=false;
                }
                if (copy) {
                    appendix.import_term(Formula(eq,arity),{});
                    appendix.bytes+="S"+GoalTree::number(d.order-1)+"\nt!\n";
                }
            }
#endif
            pins.emplace(d.order,d.claim);
        }
#endif
#ifdef HT_GOALS
        for (Id i:spec.subsets) {
            const auto &d=spec.defs.at(i);
            const string &name=d.descriptor.at(0);
#ifdef HT_SHEET
            if (!proof.operators.count(name)) continue;
#endif
            if (name!="prod" && name!="num") appendix.bytes+=probe(spec,d);
        }
#endif
        // A separate closed reflexivity comes last, including for zero
        // requests. The goals program never counts it as a witness.
        GoalTree end(0,proof.operators);
        string tail;
        rows.push_back(end.finish(tail));
        require(tail.size()>=4 && tail.substr(tail.size()-4)=="t-1\n","unexpected EOF claim");
        suffix=std::move(appendix.bytes);
#ifdef HT_INTRO
        suffix+=laws;
#endif
        suffix.append(tail,0,tail.size()-4);
        suffix+="t!\n";
#ifdef HT_INTRO
        for (auto &entry:constants) rows.push_back(std::move(entry.second));
        for (auto &law:companions) rows.push_back(std::move(law));
#else
        for (auto [order,i]:pins) rows.push_back(proof.expand(i));
#endif
        for (auto &row:rows) vectors.push_back({row.data(),row.size()});
    }
};
}

extern "C" const struct vector *ht_echo_propose(const uint8_t *gs,size_t g,
        const uint8_t *bs,size_t b,size_t *count,const char **suffix,size_t *size) {
    try {
        static task::Echo proposal;
        proposal.propose({reinterpret_cast<const char *>(gs),g},
                         {reinterpret_cast<const char *>(bs),b});
        *count=proposal.vectors.size();
        *suffix=proposal.suffix.data();
        *size=proposal.suffix.size();
        return proposal.vectors.data();
    } catch (const std::exception &e) {
        fprintf(stderr,"cannot propose answers: %s\n",e.what());
        return nullptr;
    }
}
