#include "native.hpp"
#include "shortcuts.hpp"
#include "pattern.hpp"
#include "schemes.hpp"
#include "lift.hpp"
#include "merge.hpp"
#include "palette.hpp"
using namespace native;
int main(int argc,char **argv) {
    if (argc<2) return 2;
    File src(argv[1]);
    load(src);
    if(argc==3 && (!strcmp(argv[2],"--palette") || !strcmp(argv[2],"--sparse"))) {
        Writer w(stdout,true);
        palette::plan(w,!strcmp(argv[2],"--sparse"));
        w.save();
        return 0;
    }
    bool part=false,matched=false,finished=false;
    for(int i=2;i<argc;++i) {
        if(!strcmp(argv[i],"--partition")) part=true;
        else if(!finished && !strcmp(argv[i],"--merge")) merge_equal();
        else if(!finished && !strcmp(argv[i],"--cuts")) shortcuts();
        else if(!finished && !matched && !strcmp(argv[i],"--match")) {pattern::apply();matched=true;}
        else if(i==2 && !strcmp(argv[i],"--lift")) {lift::apply();finished=true;}
        else if(!finished && !strcmp(argv[i],"--schemes")) {schemes::apply();finished=true;}
        else return 2;
    }
    Writer w(stdout,part);
    w.save();
}
