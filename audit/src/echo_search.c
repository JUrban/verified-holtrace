/* Companion of holtrace-goals. No checker is linked into this program. */
#define HT_SEARCH
#include "file_task.h"
#include "request_io.h"
#include "echo_standard.h"
#include "echo_hints.h"
#include "echo_filter.h"

int main(void) {
    struct input gs=map_input(0,"goals"), bs=map_input(3,"proof");
    if (close(0) || close(3)) error("search inputs");
    if (!gs.len || !bs.len) return 100;
    /* Supply a buffer before the filter so stdio needs no fstat. */
    static char buffer[16384];
    if (setvbuf(stdout,buffer,_IOFBF,sizeof(buffer)) || restrict_search()) return 111;
    size_t count=0, size=0;
    const char *suffix=NULL;
    const struct vector *rows=ht_echo_propose(gs.ptr,gs.len,bs.ptr,bs.len,&count,&suffix,&size);
    if (!rows || !count || !size) return 100;
    save("hint pipe",rows,count,suffix,size);
    return 0;
}
