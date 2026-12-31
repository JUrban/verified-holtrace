/* This adapter supplies only external data and one sparse mapping to
   the streaming stage. All the internal pointers are set in reserve.S. */
#include "typed.h"
#include "echo_standard.h"
#include "hint_scan.h"

extern const uint8_t ht_class_data[512];

struct descriptors {
    struct vector goal;
    const struct ht_pin *names;
    size_t count;
    struct vector axioms[3];
    const struct vector *pins;
    size_t required;
};
_Static_assert(sizeof(struct descriptors)==96 && offsetof(struct descriptors,axioms)==32 &&
               offsetof(struct descriptors,pins)==80,"input descriptor layout");
extern struct verdict ht_scale_call(const uint8_t *, uint64_t, void *, const struct call *,
                                    const struct descriptors *);
#ifdef HT_STACK_ARCHIVE
#include "statement_stack.h"
#endif

static const uint8_t *skip_index(const uint8_t *p, const uint8_t *q) {
    if (p<q && ht_class_data[256+*p]) return p+1;
    if (p<q && *p=='-') ++p;
    while (p<q && ht_class_data[*p]<32) ++p;
    if (p<q && *p==' ') ++p;
    return p;
}

/* Supply proposed name slices only. The streaming engine checks all
   rows, including the empty intro and claim fields. */
static int names(struct descriptors *d, const uint8_t *p, const uint8_t *end) {
    if (p==end || end[-1]!='\n') return 0;
    struct ht_pin *rows=NULL;
    size_t capacity=0, n=0;
    for (const uint8_t *q; p<end; p=next_declaration(q+1,end)) {
        q=memchr(p,'\n',end-p);
        if (!q) return 0;
        if (*p!='A' && *p!='C') continue;
        if (n+2>capacity) {
            if (capacity>SIZE_MAX/2/sizeof(*rows)) return 0;
            capacity=capacity ? 2*capacity : 64;
            rows=realloc(rows,capacity*sizeof(*rows));
            if (!rows) error("declaration names");
        }
        const uint8_t *r=skip_index(p+1,q);
        if (*p=='C') {
            rows[n++]=(struct ht_pin){.name=r,.size=q-r};
        } else {
            r=skip_index(skip_index(r,q),q);
            if (r==q || *r!=']') return 0;
            for (int i=0;i<3;i++) {
                const uint8_t *name=r+1;
                r=memchr(name,']',q-name);
                if (!r) return 0;
                if (i) rows[n++]=(struct ht_pin){.name=name,.size=r-name};
            }
        }
    }
    d->names=rows;
    d->count=n;
    return 1;
}

static int arena_check(const uint8_t *file, size_t length, int huge,
                       const struct vector *rows, size_t count, struct file_result *result) {
    struct descriptors d={
        .goal=rows[0],.axioms={ht_standard[0],ht_standard[1],ht_standard[2]},
        .pins=rows+1,.required=count-1
    };
    if (!names(&d,file,file+length)) {
        fprintf(stderr,"rejected: malformed declaration names or incomplete final record\n");
        return 100;
    }
#if defined(HT_INTRO) && !defined(HT_SHEET)
    // Both stages see the same name slices. The length of a zero-filled
    // descriptor tells the reader how many precede the task vectors.
    const size_t max_inputs=SIZE_MAX/sizeof(struct input);
    if (front.count>max_inputs-2 || d.count>max_inputs-2-front.count) return 111;
    struct input *inputs=calloc(front.count+2+d.count,sizeof(*inputs));
    uint8_t *padding=calloc(d.count+1,1);
    if (!inputs || !padding) error("name descriptors");
    inputs[0]=front.files[0];
    inputs[1]=front.files[1];
    inputs[2]=(struct input){padding,d.count};
    for (size_t j=0;j<d.count;j++)
        inputs[3+j]=(struct input){d.names[j].name,d.names[j].size};
    memcpy(inputs+3+d.count,front.files+2,(front.count-1)*sizeof(*inputs));
    front.files=inputs;
    front.count+=1+d.count;
#endif
    size_t bytes=UINT64_C(60)<<30;
    unsigned char *base=mmap(NULL,bytes,PROT_READ|PROT_WRITE,
                             MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);
    if (base==MAP_FAILED) error("60 GiB virtual checker arena");
    if (huge && madvise(base,bytes,MADV_HUGEPAGE)) perror("MADV_HUGEPAGE");
    called=1;
#ifdef HT_STACK_ARCHIVE
    answer=selected_call(file,length,base,&front,&d);
#else
    answer=ht_scale_call(file,length,base,&front,&d);
#endif
    memcpy(&result->claims,base+176,8);
    memcpy(&result->required,base+504,8);
#ifdef HT_TASK_LIMITS
    /* Optional diagnostic executable only. This branch cannot accept. */
    if (answer.accepted!=1) {
        uint64_t tag, remaining;
        memcpy(&tag,base+HT_LAST_TAG,8);
        memcpy(&remaining,base+HT_REMAINING,8);
        const struct ht_pin *next=remaining && remaining<=d.count ?
            d.names+(d.count-remaining) : NULL;
        ht_report_limit((const struct ht_inst *)base,tag,file,length,next,result);
    }
#endif
    return answer.accepted==1 ? 0 : 100;
}
