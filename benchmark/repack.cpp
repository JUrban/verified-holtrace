#include "native.hpp"
#include "shortcuts.hpp"
#include "pattern.hpp"
using namespace native;
int main(int argc,char **argv) {
    if (argc<2) return 2;
    File src(argv[1]);
    load(src);
    bool part=false;
    for(int i=2;i<argc;++i) {
        if(!strcmp(argv[i],"--partition")) part=true;
        else if(!strcmp(argv[i],"--cuts")) shortcuts();
        else if(!strcmp(argv[i],"--match")) pattern::apply();
        else return 2;
    }
    Writer w(stdout,part);
    w.save();
}
