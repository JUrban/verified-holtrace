// Produce an ordinary HOLTrace suffix and the corresponding closed task.
// The source claim indices and optional type renamings are proof hints.
// Type/term references stay local to the suffix (negative distances).
#pragma once
#include "task_trace.hpp"

namespace task {
class GoalTree {
    friend class Echo;
    struct Term {
        Id type;
        unsigned tag;
        string name;
        Id a,b;
    };
    struct Proof { Id claim,term; };
    std::map<string,string> labels;
    std::map<Type,Id> intern;
    std::vector<Type> types;
    std::vector<Term> nodes;
    std::vector<Proof> leaves;
    Id count,boolean;
    Proof truth;
    string bytes;

    static string number(Id i) {
        string s;
        do {
            s+="0123456789ABCDEFGHIJKLMNOPQRSTUV"[i%32];
            i/=32;
        } while (i);
        return string(s.rbegin(),s.rend());
    }
    // HOLTrace uses a space only when the next field begins with a digit.
    static string after_number(const string &s) {
        return View("0123456789ABCDEFGHIJKLMNOPQRSTUV").find(s[0])==View::npos ? s : " "+s;
    }
    string ty(Id i) const { return "-"+number(types.size()-i); }
    string tm(Id i) const { return "-"+number(nodes.size()-i); }

    Id add(Type t) {
        auto [it,fresh]=intern.emplace(t,types.size());
        if (fresh) {
            if (t.name[0]=='\'') bytes+="a"+t.name.substr(1)+"\n";
            else {
                bytes+="b"+number(t.args.size());
                for (Id a:t.args) bytes+=ty(a);
                bytes+=after_number(labels.at(t.name))+"\n";
            }
            types.push_back(std::move(t));
        }
        return it->second;
    }
    Id arrow(Id a,Id b) { return add({"->",{a,b}}); }
    Id node(Id type,unsigned tag,string name={},Id a=0,Id b=0) {
        if (tag==514 || tag==515)
            bytes+=(tag==514 ? "e" : "f")+ty(type)+tm(a)+tm(b)+"\n";
        else {
            string s=tag==512 ? name.substr(1) : tag==513 ? "=" : "@";
            bytes+=(tag==512 && name[0]=='v' ? "d" : "c")+ty(type)+after_number(s)+"\n";
        }
        nodes.push_back({type,tag,std::move(name),a,b});
        return nodes.size()-1;
    }
    Id app(Id f,Id x) {
        const auto &t=types[nodes[f].type];
        require(t.name=="->" && t.args[0]==nodes[x].type,"ill-typed goal combination");
        return node(t.args[1],514,{},f,x);
    }
    Id abs(Id v,Id x) { return node(arrow(nodes[v].type,nodes[x].type),515,{},v,x); }
    Id eq(Id x,Id y) {
        Id t=nodes[x].type;
        return app(app(node(arrow(t,arrow(t,boolean)),513),x),y);
    }
    Proof step(const string &instruction,Id term) {
        bytes+=instruction+"\nt-"+number(nodes.size()-term)+"\n";
        return {count++,term};
    }
    Proof refl(Id x) {
        Id result=eq(x,x);
        return step("R-"+number(nodes.size()-x),result);
    }
    Proof abstract(Id v,Proof h,Id l,Id r) {
        Id result=eq(l,r);
        return step("F"+tm(v)+" "+number(h.claim),result);
    }
    Proof deduct(Proof p) {
        return step("Z"+number(p.claim)+" "+number(truth.claim),eq(p.term,truth.term));
    }
    Proof pair(Proof a,Proof b) {
        Proof x=deduct(a), y=deduct(b);
        Id f=node(arrow(boolean,arrow(boolean,boolean)),512,"vf");
        Proof h=refl(f);
        Id l=app(f,a.term), r=app(f,truth.term);
        h=step("E"+number(h.claim)+" "+number(x.claim),eq(l,r));
        l=app(l,b.term); r=app(r,truth.term);
        h=step("E"+number(h.claim)+" "+number(y.claim),eq(l,r));
        // abs appends records. Preserve the published (right first)
        // order independently of argument evaluation by the compiler.
        Id right=abs(f,r);
        Id left=abs(f,l);
        return abstract(f,h,left,right);
    }
    void put(Words &ws,unsigned w) const {
        require(ws.size()<(1u<<27),"combined goal exceeds 2^27 words");
        ws.push_back(w);
    }
    void put_name(Words &ws,View s) const {
        for (unsigned char c:s) put(ws,c);
        ws.back()+=256;
    }
    void pack(Words &ws,Id i,unsigned depth=0) const {
        require(depth<=256,"goal type nesting exceeds 256");
        const auto &t=types[i];
        if (t.name=="bool") put(ws,516);
        else if (t.name[0]=='\'') { put(ws,517); put_name(ws,View(t.name).substr(1)); }
        else if (t.name=="->") {
            put(ws,518);
            for (Id a:t.args) pack(ws,a,depth+1);
        } else {
            put(ws,518); put(ws,519); put(ws,518);
            Id k=std::stoull(t.name.substr(1));
            for (Id j=0;j<k;j++) { put(ws,518); put(ws,516); }
            put(ws,516);
            for (Id a:t.args) { put(ws,518); pack(ws,a,depth+1); }
            put(ws,516);
        }
    }
    explicit GoalTree(const std::map<string,Id> &operators):count(0),truth{} {
        labels={{"bool","bool"},{"->","fun"}};
        for (const auto &[name,k]:operators)
            require(labels.emplace(op(k),name).second,"duplicate type number");
        boolean=add({"bool",{}});
    }
public:
    GoalTree(Id claims,const std::map<string,Id> &operators):GoalTree(operators) {
        count=claims;
        Id p=node(boolean,512,"vp"), id=abs(p,p);
        truth=refl(id);
    }

private:
    std::vector<Id> import_term(const Formula &g,const std::map<string,string> &rename) {
        std::vector<Id> ts,ids(g.nodes.size());
        for (Type t:g.types) {
            auto it=rename.find(t.name);
            if (it!=rename.end()) t.name=it->second;
            for (Id &a:t.args) a=ts.at(a);
            ts.push_back(add(std::move(t)));
        }
        for (Id i=ids.size();i--;) {
            const auto &n=g.nodes[i];
            if (n.tag==514 || n.tag==515)
                ids[i]=node(ts[n.type],n.tag,{},ids[i+1],ids[g.nodes[i+1].end]);
            else ids[i]=node(ts[n.type],n.tag,n.name);
        }
        return ids;
    }

public:
    // Instantiate all changed type variables simultaneously. Retain the
    // proof's term binders for C's exact check of the T result. The next
    // EQ_MP step independently checks the formula from the goals file.
    Id instantiate(Id claim,const Formula &source,const std::vector<string> &from,
                   const std::vector<string> &to) {
        require(from.size()==to.size(),"inconsistent type renaming");
        std::map<string,string> rename;
        std::vector<std::pair<Id,Id>> pairs;
        for (Id i=0;i<from.size();i++) if (from[i]!=to[i]) {
            rename.emplace(from[i],to[i]);
            Id a=add({from[i],{}}), b=add({to[i],{}});
            pairs.emplace_back(a,b);
        }
        Id result=import_term(source,rename).front();
        string line="T"+number(claim);
        for (auto [a,b]:pairs) line+=ty(a)+ty(b);
        return step(line,result).claim;
    }

    void leaf(const Formula &g,const std::vector<Id> &free,Id claim) {
        auto ids=import_term(g,{});
        // EQ_MP on (g = g) checks its left side modulo alpha and gives
        // exactly g on the right, even for C's exact conclusion check.
        Proof rfl=refl(ids[0]);
        Proof h=step("P"+number(rfl.claim)+" "+number(claim),ids[0]);
        if (!free.empty()) {
            Id l=h.term,r=truth.term;
            h=deduct(h);
            for (Id i:free) {
                Id v=ids[i];
                l=abs(v,l); r=abs(v,r);
                h=abstract(v,h,l,r);
            }
        }
        leaves.push_back(h);
    }

    Words finish(string &suffix) {
        if (leaves.empty()) leaves.push_back(truth);
        while (leaves.size()>1) {
            std::vector<Proof> next;
            for (Id i=0;i<leaves.size();i+=2)
                next.push_back(i+1==leaves.size() ? leaves[i] : pair(leaves[i],leaves[i+1]));
            leaves.swap(next);
        }
        Words ws;
        std::vector<Id> todo{leaves.front().term};
        while (!todo.empty()) {
            const auto &n=nodes[todo.back()];
            todo.pop_back();
            put(ws,n.tag);
            if (n.tag==514 || n.tag==515) { todo.push_back(n.b); todo.push_back(n.a); }
            else if (n.tag==512) { put_name(ws,n.name); pack(ws,n.type); }
            else pack(ws,types[n.type].args[n.tag==513 ? 0 : 1]);
        }
        suffix=std::move(bytes);
        return ws;
    }
};
} // namespace task
