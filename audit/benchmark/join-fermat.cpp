// Untrusted producer of a single HOLTrace 1 file from Fermat's cut traces.
// Always replay the output independently. It has no import mechanism.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Id = uint32_t;
using Key = uint64_t;
using std::string;
using std::vector;
template<class K, class V> using Map = std::unordered_map<K,V>;
static constexpr Id none = std::numeric_limits<Id>::max();
static constexpr char digits[] = "0123456789ABCDEFGHIJKLMNOPQRSTUV";
static constexpr char shortid[] = " !@#$%^&*()";
static const char *path;
static size_t lineno;

static void require(bool ok, const char *what) {
    if (!ok) {
        fprintf(stderr,"%s:%zu: %s\n",path,lineno,what);
        exit(1);
    }
}
static bool digit(char c) {
    return ('0' <= c && c <= '9') || ('A' <= c && c <= 'V');
}
struct Reader {
    const char *p;
    Id number(Id count = none) {
        switch (*p) {
            case '!': ++p; return count - 1;
            case '@': ++p; return count - 2;
            case '#': ++p; return count - 3;
            case '$': ++p; return count - 4;
            case '%': ++p; return count - 5;
            case '^': ++p; return count - 6;
            case '&': ++p; return count - 7;
            case '*': ++p; return count - 8;
            case '(': ++p; return count - 9;
            case ')': ++p; return count - 10;
        }
        bool neg = *p == '-';
        if (neg) ++p;
        require(digit(*p), "missing number");
        Id n = 0;
        do {
            require(n <= (none >> 5), "integer overflow");
            n = n * 32 + (*p <= '9' ? *p - '0' : *p - 'A' + 10);
        } while (digit(*++p));
        if (*p == ' ') ++p;
        return neg ? count - n : n;
    }
    template<class T> const T &get(const vector<T> &table) {
        Id i = number(table.size());
        require(i < table.size(), "bad reference");
        return table[i];
    }
    string name() {
        require(*p, "missing name");
        return string(p);
    }
    void end() { require(!*p, "extra data"); }
};
static Id width(Id n) {
    return 1 + (31 - __builtin_clz(n | 1)) / 5;
}
struct Writer {
    bool silent = false;
    string buf;
    bool separate;
    void start(char tag) {
        buf.clear();
        buf += tag;
        separate = false;
    }
    void number(Id i) {
        if (separate) buf += ' ';
        char tmp[7], *q = tmp + 7;
        do {
            *--q = digits[i & 31];
        } while ((i >>= 5));
        buf.append(q, tmp + 7);
        separate = true;
    }
    void ref(Id i, Id count) {
        require(i < count, "forward reference in output");
        Id delta = count - i;
        if (delta <= 10) {
            buf += shortid[delta];
            separate = false;
        } else if (width(delta) < width(i)) {
            buf += '-';
            separate = false;
            number(delta);
        } else number(i);
    }
    void name(const string &s) {
        if (separate && (digit(s.front()) || s.front() == ' ')) buf += ' ';
        buf += s;
    }
    void emit() {
        if (silent) return;
        buf += '\n';
        require(fwrite(buf.data(), 1, buf.size(), stdout) == buf.size(), "write failed");
    }
};

// Exact interning. The two high bits distinguish constant, variable,
// application and abstraction. Each field fits in 31 bits. Include the
// annotated result type as well, even for applications and abstractions.
struct Terms {
    vector<Key> keys;
    vector<Id> types, slots;
    Id size() const { return keys.size(); }
    void grow() {
        slots.assign(slots.empty() ? 65536 : 2 * slots.size(), 0);
        for (Id i = 0; i < size(); ++i) find(keys[i], types[i]) = i + 1;
    }
    Id &find(Key k, Id ty) {
        Key x = k ^ (Key(ty) * 0x9e3779b97f4a7c15ULL);
        x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
        x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
        Key mask = slots.size() - 1;
        for (Key j = (x ^ (x >> 31)) & mask;; j = (j+1) & mask) {
            Id &slot = slots[j];
            if (!slot || (keys[slot-1] == k && types[slot-1] == ty)) return slot;
        }
    }
    Id intern(char tag, Id ty, Id a, Id b) {
        require((a | b | size()) < (1u << 31), "term ID too large");
        Key key = (Key(tag-'c') << 62) | (Key(a) << 31) | b;
        if (keys.size()*5 >= slots.size()*4) grow();
        Id &slot = find(key,ty);
        if (!slot) {
            keys.push_back(key);
            types.push_back(ty);
            slot = size();
        }
        return slot-1;
    }
};

struct Claim {
    Id index = none;
    Id closed = none;  // conclusion ID if there are no hypotheses
};
struct Constant {
    Id equation;
    Claim claim;
};
struct Definition {
    string descriptor;
    Id type, predicate, index;
    Claim first, second;
};
struct Join {
    string goal = "FERMAT_LAST_THEOREM";
    Writer out;
    Terms terms;
    Map<string,Id> symbols, types;
    Map<string,Constant> constants;
    Map<string,Definition> definitions;
    Map<Id,Claim> visible;
    Id claims = 0, imports = 0, exports = 0, axioms = 0, redeclared = 0;
    Claim top;
    // In replacement mode the first file proves named, one-hypothesis
    // lemmas. Redirect uses only on an exact pair of named term IDs.
    struct Lemma { Claim claim; string name; bool used; };
    bool splice = false;
    Map<Key,Lemma> lemmas;
    static Key pair_key(const vector<Id> &seq) {
        return seq.size()==2 ? (Key(seq.front())<<32)|seq.back() : ~Key(0);
    }
    // In diagnostic mode compare every ordered theory update. Repeated
    // names still undergo the ordinary equation, type and predicate checks.
    vector<string> history;
    void update(char tag, const string &key) {
        if (out.silent) history.push_back(tag+key);
    }
    // Optional diagnostic sidecar. Offsets count input bytes across cuts.
    FILE *origins = nullptr;
    uint64_t position = 0;
    void record(uint64_t offset) {
        if (origins) require(fwrite(&offset,sizeof offset,1,origins) == 1, "origin write failed");
    }

    void segment(bool first, bool last) {
        std::ifstream input(path, std::ios::binary);
        string line;
        lineno = 1;
        require(getline(input,line) && line == "HOLTrace 1", "expected HOLTrace 1");
        position += line.size()+1;
        vector<Id> ty, tm;
        vector<Claim> th, publish;
        vector<Key> pairs;
        vector<Definition*> def;
        char pending = 0;
        Claim *save = nullptr, replace;
        Id expected = none;
        vector<Id> args;
        while (getline(input,line)) {
            ++lineno;
            uint64_t start = position;
            position += line.size()+1;
            require(!input.eof() && !line.empty() && line.find('\0') == string::npos, "bad record");
            char tag = line[0];
            // The upstream pruner can retain a constant without its
            // defining theorem. The next inference supersedes that C.
            if (splice && pending=='C' && tag>='A' && tag<='Z') {
                pending=0; save=nullptr; replace=Claim{}; expected=none;
            }
            Reader in{line.c_str()+1};
            out.start(tag);
            if (tag == 'a' || tag == 'b') {
                string key(1,tag);
                if (tag == 'b') {
                    require(digit(*in.p), "missing arity");
                    Id arity = in.number();
                    require(arity <= line.size(), "bad arity");
                    out.number(arity);
                    key.append(reinterpret_cast<const char*>(&arity),sizeof arity);
                    for (Id i=0; i<arity; ++i) {
                        Id arg = in.get(ty);
                        key.append(reinterpret_cast<const char*>(&arg),sizeof arg);
                        out.ref(arg,types.size());
                    }
                }
                string name = in.name();
                key += name;
                auto [it, fresh] = types.emplace(std::move(key), types.size());
                ty.push_back(it->second);
                if (fresh) { out.name(name); out.emit(); }
                continue;
            }
            if ('c' <= tag && tag <= 'f') {
                Id t = in.get(ty), a, b;
                Id n = terms.size();
                if (tag <= 'd') {
                    string name = in.name();
                    a = symbols.emplace(name,symbols.size()).first->second;
                    b = 0;
                    Id i = terms.intern(tag,t,a,b);
                    tm.push_back(i);
                    if (i == n) { out.ref(t,types.size()); out.name(name); out.emit(); }
                } else {
                    a = in.get(tm);
                    b = in.get(tm);
                    in.end();
                    Id i = terms.intern(tag,t,a,b);
                    tm.push_back(i);
                    if (i == n) {
                        out.ref(t,types.size()); out.ref(a,n); out.ref(b,n); out.emit();
                    }
                }
                continue;
            }
            if (tag == '/') {
                Id index = in.number(th.size());
                require(index < th.size(), "bad reference");
                Claim c = th[index];
                if (splice && first) {
                    string label = in.name();
                    require(!pending && label.rfind("NORM_",0)==0 &&
                            pairs[index] != ~Key(0), "invalid norm export");
                    require(lemmas.emplace(pairs[index],Lemma{c,label,false}).second,
                            "duplicate norm export");
                    continue;
                }
                require(!pending && c.closed != none, "open export");
                string name = in.name();
                if (out.silent) continue;
                if (name == goal) {
                    require(last && top.index == none, "unexpected final name");
                    top = c;
                } else {
                    require(name.rfind("HTL_",0) == 0, "unexpected segment name");
                    publish.push_back(c);
                    ++exports;
                }
                continue;
            }
            if (tag == 't') {
                require(pending, "claim without inference");
                args.clear();
                do { args.push_back(in.get(tm)); } while (*in.p);
                Id closed = args.size()==1 ? args.front() : none;
                require(expected == none || expected == closed, "wrong import or repeated claim");
                Claim c = replace;
                if (c.index == none) {
                    for (Id i:args) out.ref(i,terms.size());
                    out.emit();
                    record(start);
                    c = Claim{claims++,closed};
                }
                if (save) {
                    require(closed != none, "open definition or axiom");
                    *save = c;
                }
                if (splice && first) pairs.push_back(pair_key(args));
                if (splice && last && replace.index!=none)
                    fprintf(stderr,"coalesced %zu %c\n",th.size(),pending);
                if (splice && last && args.size()==2) {
                    auto it = lemmas.find(pair_key(args));
                    if (it != lemmas.end()) {
                        auto &lemma = it->second;
                        fprintf(stderr,"splice %s %zu %u\n",lemma.name.c_str(),
                                th.size(),lemma.claim.index);
                        lemma.used=true;
                        c=lemma.claim;
                    }
                }
                th.push_back(c);
                pending = 0;
                save = nullptr;
                replace = Claim{};
                expected = none;
                continue;
            }
            require(!pending, "missing claim");
            pending = tag;
            auto term = [&] { out.ref(in.get(tm),terms.size()); };
            auto theorem = [&] { out.ref(in.get(th).index,claims); };
            auto duplicate = [&](Claim c) {
                require(c.index != none && c.closed != none, "missing original theorem");
                replace = c;
                expected = c.closed;
                ++redeclared;
            };
            switch (tag) {
                case 'B': case 'R': case 'U': term(); break;
                case 'P': case 'E': case 'Z': case 'V': theorem(); theorem(); break;
                case 'F': term(); theorem(); break;
                case 'S': case 'T':
                    theorem();
                    while (*in.p) {
                        if (tag == 'S') { term(); term(); }
                        else for (int j=0; j<2; ++j) out.ref(in.get(ty),types.size());
                    }
                    break;
                case 'C': {
                    Id intro = in.get(tm);
                    string name = in.name();
                    update(tag,name);
                    auto [it, fresh] = constants.emplace(name, Constant{intro,{}});
                    if (fresh) {
                        out.ref(intro,terms.size()); out.name(name);
                        save = &it->second.claim;
                        out.emit();
                    } else {
                        require(it->second.equation == intro, "different constant definition");
                        duplicate(it->second.claim);
                    }
                    continue;
                }
                case 'A': {
                    Id rep = in.get(ty);
                    Id pred = in.get(tm);
                    Claim witness = in.get(th);
                    require(witness.closed != none, "open type witness");
                    string desc = in.name();
                    update(tag,desc);
                    auto end = desc.find(']',1);
                    require(desc[0]==']' && end!=string::npos && end>1, "bad type descriptor");
                    auto [it,fresh] = definitions.emplace(desc.substr(1,end-1),
                        Definition{desc,rep,pred,Id(definitions.size()),{},{}});
                    auto &d = it->second;
                    def.push_back(&d);
                    if (fresh) {
                        out.ref(rep,types.size()); out.ref(pred,terms.size());
                        out.ref(witness.index,claims); out.name(desc);
                        save = &d.first;
                        out.emit();
                    } else {
                        require(d.descriptor == desc && d.type == rep && d.predicate == pred,
                                "different type definition");
                        duplicate(d.first);
                    }
                    continue;
                }
                case 'D': {
                    Definition &d = *in.get(def);
                    update(tag,d.descriptor);
                    if (d.second.index == none) {
                        out.ref(d.index,definitions.size());
                        save = &d.second;
                    } else duplicate(d.second);
                    break;
                }
                case 'X': {
                    expected = in.get(tm);
                    if (out.silent) update(tag,std::to_string(expected));
                    if (first) {
                        // Only the independently replayed first segment can introduce X.
                        require(++axioms <= 3, "too many initial axioms");
                        auto [it,fresh] = visible.emplace(expected,Claim{});
                        require(fresh, "duplicate initial axiom");
                        save = &it->second;
                        out.ref(expected,terms.size());
                    } else {
                        auto it = visible.find(expected);
                        require(it != visible.end(), "unresolved import");
                        replace = it->second;
                        ++imports;
                    }
                    break;
                }
                default: require(false,"unexpected tag");
            }
            in.end();
            if (replace.index == none) out.emit();
        }
        require(input.eof() && !input.bad() && !pending, "incomplete segment");
        require(axioms == 3, "expected three initial axioms");
        for (auto c:publish) visible.emplace(c.closed,c);
        fprintf(stderr,"%s: %zu terms, %zu claims read, %u terms, %u claims retained overall\n",
                path,tm.size(),th.size(),terms.size(),claims);
    }
    void finish() {
        require(top.index != none, "missing top theorem");
        if (splice) {
            require(!lemmas.empty(), "no norm exports");
            for (const auto &item:lemmas)
                require(item.second.used, "unmatched norm export");
        }
        // The name can refer to an earlier claim. A zero-substitution INST
        // puts that checked sequent last so EOF and the named export agree.
        if (top.index != claims-1) {
            record(UINT64_MAX);  // synthetic final INST
            out.start('S'); out.ref(top.index,claims); out.emit();
            out.start('t'); out.ref(top.closed,terms.size()); out.emit();
            ++claims;
        }
        out.start('/'); out.ref(claims-1,claims); out.name(goal); out.emit();
        if (origins) require(!fclose(origins), "origin close failed");
        require(!fflush(stdout) && !ferror(stdout), "flush failed");
        fprintf(stderr,"types=%zu terms=%u claims=%u axioms=%u constants=%zu typedefs=%zu "
                       "exports=%u resolved=%u repeated_declaration_claims=%u\n",
                types.size(),terms.size(),claims,axioms,constants.size(),definitions.size(),
                exports,imports,redeclared);
    }
};

int main(int argc, char **argv) {
    path = argv[0];
    require(argc >= 2, "usage: join-fermat [--target NAME] seg.0001.50 ... > joined.50");
    Join join;
    if (string(argv[1]) == "--target") {
        require(argc >= 4, "expected a theorem name and at least one segment");
        join.goal = argv[2];
        require(!join.goal.empty() && join.goal.rfind("HTL_",0) != 0,
                "expected a nonempty target outside the HTL_ import namespace");
        argc -= 2;
        argv += 2;
    }
    if (string(argv[1]) == "--contexts") {
        require(argc >= 4, "expected at least two traces");
        join.out.silent = true;
        vector<string> original;
        for (int n=2; n<argc; ++n) {
            path = argv[n];
            join.history.clear();
            join.segment(n==2,n==argc-1);
            if (n==2) original = join.history;
            else require(join.history == original, "different theory updates");
        }
        printf("%u axioms, %zu constants, %zu type definitions\n",
               join.axioms,join.constants.size(),join.definitions.size());
        return 0;
    }
    if (string(argv[1]) == "--splice") {
        require(argc==4, "expected --splice lemmas main");
        join.splice=true;
        --argc; ++argv;
    } else if (string(argv[1]) == "--origins") {
        require(argc >= 4, "expected --origins output and segments");
        join.origins = fopen(argv[2], "wbx");
        require(join.origins, "cannot create origins file");
        argc -= 2;
        argv += 2;
    }
    std::ios::sync_with_stdio(false);
    setvbuf(stdout,nullptr,_IOFBF,1024*1024);
    fputs("HOLTrace 1\n",stdout);
    for (int n=1; n<argc; ++n) {
        path = argv[n];
        join.segment(n==1,n==argc-1);
    }
    join.finish();
}
