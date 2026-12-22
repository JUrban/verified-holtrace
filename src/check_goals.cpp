// Separate two-file interface. Never copy requests as proof axioms.
#include "task_call.hpp"
#include "goals.hpp"
#include <charconv>

int main(int argc,char **argv) {
    using namespace task;
    try {
        bool huge=false,show=false,allow_unrelated=false;
        std::optional<Id> expected;
        const char *output=nullptr;
        int i=1;
        for (;i<argc;i++) {
            if (View(argv[i])=="--huge-pages") huge=true;
            else if (View(argv[i])=="--show-task") show=true;
            else if (View(argv[i])=="--allow-unrelated-differences") allow_unrelated=true;
            else if (View(argv[i])=="--expect") {
                require(!expected && i+1<argc,"expected one --expect N");
                View s=argv[++i];
                Id n;
                auto result=std::from_chars(s.begin(),s.end(),n);
                require(result.ec==std::errc{} && result.ptr==s.end(),
                        "--expect requires a nonnegative decimal integer");
                expected=n;
            }
            else if (View(argv[i])=="--save-suffix" && !output && i+1<argc) output=argv[++i];
            else if (View(argv[i])=="--") { ++i; break; }
            else if (View(argv[i]).substr(0,2)=="--") throw std::invalid_argument("unknown option");
            else break;
        }
        if (argc-i!=2) {
            cerr<<"usage: "<<argv[0]<<" [--expect N] [--show-task] [--huge-pages] "
                <<"[--save-suffix NEW_FILE] [--allow-unrelated-differences] goals.50 allegedproof.50\n";
            return 2;
        }
        Mapping alleged(argv[argc-1]);
        string suffix;
        std::vector<GoalHit> hits;
        // Drop the search indexes before allocating checker arenas.
        Rows rows=Goals(Mapping(argv[argc-2]).bytes,alleged.bytes)
                      .build(suffix,hits,expected,allow_unrelated);
        Review review(rows,show ? Display::exact : Display::none);
        review.strict();
        string file;
        file.reserve(alleged.bytes.size()+suffix.size());
        file.append(alleged.bytes);
        file.append(suffix);
        int status=check(file,rows,review,huge,hits.empty(),false);
        if (status) return status;
        if (output) {
            FILE *f=fopen(output,"wbx");
            if (!f) io_error(output);
            bool ok=fwrite(suffix.data(),1,suffix.size(),f)==suffix.size();
            if (fclose(f) || !ok) io_error(output);
        }
        cout<<"accepted "<<hits.size()<<(hits.size()==1 ? " goal" : " goals")
            <<" with "<<rows.size()-1<<(rows.size()==2 ? " declaration check\n" : " declaration checks\n");
        for (Id j=0;j<hits.size();j++) {
            cout<<"goal "<<j+1<<" at proof claim "<<hits[j].claim+1;
            for (const auto &name:hits[j].labels) cout<<" "<<display_label(name);
            cout<<"\n";
        }
        return cout.flush() ? 0 : 111;
    } catch (const std::invalid_argument &e) {
        cerr<<"check: "<<e.what()<<"\n";
        return 2;
    } catch (const std::exception &e) {
        cerr<<"check: "<<e.what()<<"\n";
        return 111;
    }
}
