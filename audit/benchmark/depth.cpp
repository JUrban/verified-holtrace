// Conservative bound on the depth of binder closure. Closing a variable
// replaces leaves and preserves both the Comb and Abs tree shape. Each
// uncached mask hit costs at most one frame on a single path.
#include "tracefile.hpp"
#include <vector>
#include <algorithm>
int main(int argc, char **argv) {
    if (argc!=2) return 2;
    File f(argv[1]);
    check(!memcmp(f.data,"HOLTrace 1\n",11));
    for (Id i=0;i<10;i++) shortcut[(unsigned char)"!@#$%^&*()"[i]]=i+1;
    std::vector<Id> depth;
    depth.reserve(f.size/16);
    Id types=0,claims=0,peak=0,body=0,at=0,over=0;
    line=1;
    for (const char *p=f.data+11;p<f.data+f.size;p=endp+1) {
        check(++line<INT32_MAX && depth.size()<INT32_MAX);
        endp=(const char *)memchr(p,'\n',f.data+f.size-p);
        check(endp && endp!=p && *p);
        cur=p+1;
        switch (*p) {
        case 'a': case 'b': ++types; break;
        case 't': ++claims; break;
        case 'c': case 'd': depth.push_back(1); break;
        case 'e': case 'f': {
            index_arg(types);
            Id a=index_arg(depth.size()), b=index_arg(depth.size());
            check(cur==endp);
            if (*p=='f') {
                if (depth[b]>body) {body=depth[b]; at=line;}
                if (depth[b]>1024) ++over;
            }
            Id h=1+std::max(depth[a],depth[b]);
            peak=std::max(h,peak);
            depth.push_back(h);
            break;
        }
        default: check(strchr("XRBUFPVZESTCAD/",*p));
        }
    }
    check(!depth.empty());
    printf("{\"bytes\":%zu,\"terms\":%zu,\"claims\":%u,\"term_depth\":%u,"
           "\"body_depth\":%u,\"line\":%u,\"over_1024\":%u}\n",
           f.size,depth.size(),claims,std::max(peak,1u),body,at,over);
}
