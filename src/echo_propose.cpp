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
        proof.read(Trace::Mode::proof);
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
#ifdef HT_GOALS
        for (Id i:spec.subsets) {
            const auto &d=spec.defs.at(i);
            const string &name=d.descriptor.at(0);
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
        suffix.append(tail,0,tail.size()-4);
        suffix+="t!\n";
        for (auto [order,i]:pins) rows.push_back(proof.expand(i));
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
