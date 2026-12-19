#include "native.hpp"
#include "shortcuts.hpp"
#include "pattern.hpp"
#include "schemes.hpp"
#include "lift.hpp"
using namespace native;
int main(int argc,char **argv) {
    if (argc<2) return 2;
    File src(argv[1]);
    load(src);
    bool part=false,matched=false,finished=false;
    for(int i=2;i<argc;++i) {
        if(!strcmp(argv[i],"--partition")) part=true;
        else if(!finished && !strcmp(argv[i],"--cuts")) shortcuts();
        else if(!finished && !matched && !strcmp(argv[i],"--match")) {pattern::apply();matched=true;}
        else if(i==2 && !strcmp(argv[i],"--lift")) {lift::apply();finished=true;}
        else if(!finished && !strcmp(argv[i],"--schemes")) {schemes::apply();finished=true;}
        else return 2;
    }
    Writer w(stdout,part);
    w.save();
}
