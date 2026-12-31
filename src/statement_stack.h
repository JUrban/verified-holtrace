/* Choose a complete entry stub, reservation routine, relay and engine.
   Every entry uses the same private stack and the same two VM programs.
   The process stack supplies only a policy for how much work space to use. */
#include <sys/resource.h>

#define HT_ENGINE(frames, name) extern __typeof__(ht_scale_call) name;
#include "statement-engines.inc"
#undef HT_ENGINE

static __typeof__(ht_scale_call) *selected_call;

static int select_work_stack(int explain) {
    static const struct {
        unsigned frames;
        __typeof__(ht_scale_call) *entry;
    } engines[] = {
#define HT_ENGINE(frames, name) {frames, name},
#include "statement-engines.inc"
#undef HT_ENGINE
    };
    struct rlimit stack;
    if (getrlimit(RLIMIT_STACK,&stack)) error("stack limit");
    for (size_t i=0; i<sizeof(engines)/sizeof(*engines); ++i) {
        /* Seven saved words and the outer return address precede the
           536 fixed bytes and the 48-byte frames of the call contract. */
        size_t bytes=600+48*(size_t)engines[i].frames;
        if (stack.rlim_cur!=RLIM_INFINITY && bytes>stack.rlim_cur) continue;
        selected_call=engines[i].entry;
        if (explain) fprintf(stderr,"streaming work stack %u frames (%zu bytes)\n",
                             engines[i].frames,bytes);
        return 1;
    }
    fprintf(stderr,"stack limit too small for streaming (try ulimit -s 512 or higher)\n");
    return 0;
}
