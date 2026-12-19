// An offline representation for rewriting a checked, single-goal HOLTrace 1
// file. IDs are local to the producer. No part of this is trusted.
#pragma once
#include "tracefile.hpp"
#include <algorithm>
#include <vector>
#include <string_view>
#include <string>
#include <unordered_map>
#include <cstring>
#include <array>
namespace native {
using std::vector;
using std::string_view;
constexpr Id high=1u<<31, low=high-1, con=none, var=none-1;
struct Node {
    Id ty,a,b;
    bool atom() const { return a>=var; }
    bool app() const { return a<high; }
    bool lambda() const { return a>=high && a<var; }
    Id left() const { return a&low; }
};
struct Proof {
    Id l=none,r=none,aux=none,first=0;
};
struct Extension { Id type,term; string_view name; };
static vector<Proof> pr;
static vector<unsigned char> rule;
static vector<Id> cell, args;
static vector<Node> tm;
static vector<string_view> names, types;
static vector<Extension> ext;
static vector<std::pair<Id,Id>> detached;
static string_view label;
static Id goal(Id i) {return cell[pr[i+1].first-1];}
static Id len(Id i) {return pr[i+1].first-pr[i].first;}
static Id size() {return rule.size();}
static string_view suffix() {
    check(cur<endp);
    string_view v(cur,endp-cur);
    cur=endp;
    return v;
}
static bool mandatory(char c) { return strchr("XCDA",c); }
static void load(const File &src) {
    check(!memcmp(src.data,"HOLTrace 1\n",11));
    for(Id i=0;i<10;i++) shortcut[(unsigned char)"!@#$%^&*()"[i]]=i+1;
    tm.reserve(src.size/16);
    pr.reserve(src.size/32);
    rule.reserve(src.size/32);
    cell.reserve(src.size/12);
    args.reserve(src.size/22);
    Proof q;
    char tag=0;
    line=1;
    for(const char *p=src.data+11;p<src.data+src.size;p=endp+1) {
        endp=(const char*)memchr(p,'\n',src.data+src.size-p);
        check(++line<INT32_MAX && endp && endp!=p && size()<low && tm.size()<low-2 &&
              types.size()<low && cell.size()<none && args.size()<none);
        cur=p+1;
        switch(*p) {
        case 'a': case 'b':
            types.emplace_back(p,endp+1-p);
            continue;
        case 'c': case 'd': {
            Id t=index_arg(types.size());
            tm.push_back({t,*p=='d'?var:con,Id(names.size())});
            names.push_back(suffix());
            continue;
        }
        case 'e': case 'f': {
            Id t=index_arg(types.size()),a=index_arg(tm.size()),b=index_arg(tm.size());
            tm.push_back({t,*p=='f'?a|high:a,b});
            break;
        }
        case '/':
            if(index_arg(size())==size()-1) label=suffix();
            continue;
        case 't':
            check(tag && cur<endp);
            q.first=cell.size();
            do cell.push_back(index_arg(tm.size())); while(cur<endp);
            pr.push_back(q);
            rule.push_back(tag);
            tag=0;
            label={};
            break;
        default: {
            if(tag) {
                check(tag=='C');
                detached.emplace_back(size(),q.aux);
            }
            q=Proof{};
            tag=*p;
            switch(tag) {
            case 'C': case 'A': {
                Id ty=tag=='A'?index_arg(types.size()):none;
                Id t=index_arg(tm.size());
                if(tag=='A') q.l=index_arg(size());
                q.aux=ext.size();
                ext.push_back({ty,t,suffix()});
                break;
            }
            case 'D': q.aux=ext.size(); ext.push_back({none,none,suffix()}); break;
            case 'E': case 'V': case 'Z': case 'P':
                q.l=index_arg(size());q.r=index_arg(size()); break;
            case 'S': case 'T':
                q.l=index_arg(size());q.aux=args.size();
                args.push_back(0);
                while(cur<endp) args.push_back(index_arg(tag=='S'?tm.size():types.size()));
                args[q.aux]=args.size()-q.aux-1;
                check(!(args[q.aux]%2));break;
            case 'X': case 'U': case 'R': case 'B': case 'F':
                q.aux=index_arg(tm.size());
                if(tag=='F') q.l=index_arg(size());
                break;
            default:check(false);
            }
        }
        }
        check(cur==endp);
    }
    check(!tag && !pr.empty() && cell.size()<none && !label.empty());
    pr.push_back({none,none,none,Id(cell.size())});
    fprintf(stderr,"read %zu types %zu terms %u claims %zu cells %zu args\n",
            types.size(),tm.size(),size(),cell.size(),args.size());
}
static vector<Id> uses() {
    vector<Id> refs(size());
    for(Id i=0;i<size();++i) {
        if(pr[i].l!=none) ++refs[pr[i].l];
        if(pr[i].r!=none) ++refs[pr[i].r];
        if(mandatory(rule[i]) || i==size()-1) ++refs[i];
    }
    return refs;
}
// A producer may insert small derivations before their first live use.
// Their references carry a high bit only in memory. All are emitted as
// ordinary records, with the same numbering scheme as the input proof.
struct Extra { Proof proof; Id limit; char tag; };
static vector<Extra> extra;
static vector<Id> extra_cell;
static void mark(vector<unsigned char> &live, vector<unsigned char> &seen, Id j,Id i) {
    if(j==none) return;
    if(j<high) {check(j<i);live[j]=1;return;}
    Id x=j&low;
    check(x<extra.size());
    if(seen[x]) return;
    seen[x]=1;
    auto q=extra[x].proof;
    mark(live,seen,q.l,i);
    mark(live,seen,q.r,i);
}
static vector<unsigned char> reachable() {
    vector<unsigned char> live(size()),seen(extra.size());
    live.back()=1;
    for(Id i=size();i--;) {
        if(mandatory(rule[i])) live[i]=1;
        if(!live[i]) continue;
        for(Id j:{pr[i].l,pr[i].r}) mark(live,seen,j,i);
    }
    return live;
}

// Buffered native writer. Emit types in the original order, terms on first
// use. Store the real claim after the instruction, even when it needs new
// declarations relying on a just-defined symbol.
struct Writer {
    FILE *out;
    char buf[1<<16];
    size_t used=0;
    bool digit=false, partition=false;
    Id nt=0,nn=0,nq=0,pads=0;
    vector<Id> id, th, inserted;
    std::unordered_map<Id,Id> positions;
    Writer(FILE *f,bool part):out(f),partition(part),id(tm.size(),none),th(size(),none),inserted(extra.size(),none){}
    void flush() {
        check(fwrite(buf,1,used,out)==used);
        used=0;
    }
    void ch(char c) {
        if(used==sizeof buf) flush();
        buf[used++]=c;
    }
    void bytes(string_view s) {
        if(used+s.size()>sizeof buf) {
            flush();
            check(fwrite(s.data(),1,s.size(),out)==s.size());
        } else {
            memcpy(buf+used,s.data(),s.size());used+=s.size();
        }
    }
    void start(char tag) {ch(tag);digit=false;}
    void tail(string_view s) {
        if(digit && PackedOutput::digit(s.front())) ch(' ');
        bytes(s);
    }
    static int width(Id i) {return i ? (36-__builtin_clz(i))/5 : 1;}
    void arg(Id i,Id base) {
        check(i<base);
        Id d=base-i;
        if(d<=10) { ch("!@#$%^&*()"[d-1]);digit=false;return; }
        if(width(d)<width(i)) {ch('-');i=d;}
        else if(digit) ch(' ');
        int shift=(width(i)-1)*5;
        do {
            ch("0123456789ABCDEFGHIJKLMNOPQRSTUV"[(i>>shift)&31]);
            shift-=5;
        } while(shift>=0);
        digit=true;
    }
    void type(Id t) {
        check(t<types.size());
        while(nt<=t) bytes(types[nt++]);
    }
    void pad(Id t,bool constant) {
        Id allowed=constant?0x11111111u:~(0x11111111u|(1u<<15));
        if(!positions.empty() && !constant) {
            auto it=positions.find(t);
            if(it!=positions.end()) allowed=it->second;
        }
        check(allowed);
        while(!(allowed&(1u<<((nn+1)&31)))) {
            start('d');arg(nt>=32?pads%32:0,nt);tail(nt>=32?"htPad":"htFresh");
            char s[20];int n=snprintf(s,sizeof s,"%u",nt>=32?pads/32:pads);
            bytes({s,size_t(n)});ch('\n');
            ++nn;++pads;
        }
    }
    void term(Id t) {
        if(id[t]!=none) return;
        auto u=tm[t];
        if(!u.atom()) {term(u.left());term(u.b);}
        type(u.ty);
        if(u.atom()) {
            if(partition) pad(t,u.a==con);
            start(u.a==con?'c':'d');arg(u.ty,nt);tail(names[u.b]);
        } else {
            start(u.app()?'e':'f');arg(u.ty,nt);
            arg(id[u.left()],nn);arg(id[u.b],nn);
        }
        ch('\n');id[t]=nn++;
    }
    void define(Id x,Id witness) {
        auto [ty,t,name]=ext[x];
        term(t);
        if(ty!=none) type(ty);
        start(ty==none?'C':'A');
        if(ty!=none) arg(ty,nt);
        arg(id[t],nn);
        if(ty!=none) arg(th[witness],nq);
        tail(name);ch('\n');
    }
    Id emit(Id j) {
        if(j==none || j<high) return j==none ? none : th[j];
        Id x=j&low;
        if(inserted[x]==none) {
            auto [q,limit,tag]=extra[x];
            inference(q,tag);
            for(Id i=q.first;i<limit;++i) term(extra_cell[i]);
            start('t');
            for(Id i=q.first;i<limit;++i) arg(id[extra_cell[i]],nn);
            ch('\n');inserted[x]=nq++;
        }
        return inserted[x];
    }
    void inference(Proof q,char c) {
        if(c=='A'||c=='C') {define(q.aux,q.l);return;}
        Id l=emit(q.l),r=emit(q.r);
        if(c=='S'||c=='T') {
            Id last=q.aux+args[q.aux];
            for(Id i=q.aux+1;i<=last;++i) {
                if(c=='S') term(args[i]); else type(args[i]);
            }
            start(c);arg(l,nq);
            for(Id i=q.aux+1;i<=last;++i) {
                if(c=='S') arg(id[args[i]],nn); else arg(args[i],nt);
            }
        } else if(c=='D') {start(c);tail(ext[q.aux].name);}
        else {
            if(q.aux!=none) term(q.aux);
            start(c);
            if(q.aux!=none) arg(id[q.aux],nn);
            if(q.l!=none) arg(l,nq);
            if(q.r!=none) arg(r,nq);
        }
        ch('\n');
    }
    void save() {
        auto live=reachable();
        bytes("HOLTrace 1\n");
        size_t d=0;
        for(Id i=0;i<size();++i) {
            while(d<detached.size() && detached[d].first==i) define(detached[d++].second,none);
            if(!live[i]) continue;
            inference(pr[i],rule[i]);
            for(Id j=pr[i].first;j<pr[i+1].first;++j) term(cell[j]);
            start('t');
            for(Id j=pr[i].first;j<pr[i+1].first;++j) arg(id[cell[j]],nn);
            ch('\n');th[i]=nq++;
        }
        check(d==detached.size() && th.back()==nq-1);
        start('/');arg(nq-1,nq);tail(label);ch('\n');
        flush();check(!fflush(out));
        fprintf(stderr,"wrote %u types %u terms (%u padding) %u claims\n",nt,nn,pads,nq);
    }
};
}
