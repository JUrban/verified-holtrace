/* The first five declarations identify MONO_EXISTS. After those,
   suggest only names. The checker validates the suggestions byte for
   byte against each C record and checks that every row is consumed. */
#include <string.h>
static int hints(struct ht_expected *out, const unsigned char *data, size_t size) {
    enum { max_rows=8192 };
    _Static_assert(sizeof(ht_pins)/sizeof(*ht_pins)==5,"MONO_EXISTS basis");
    struct ht_pin *rows=allocate(max_rows,sizeof(*rows));
    memcpy(rows,ht_pins,sizeof(ht_pins));
    const unsigned char *end=data+size;
    size_t count=0;
    for (const unsigned char *p=data; p<end; ) {
        const unsigned char *q=memchr(p,'\n',end-p);
        if (!q) q=end;
        if (*p=='C') {
            if (count==max_rows) return 0;
            if (count>=5) {
                ++p;
                if (p<q && ht_class_data[256+*p]) ++p;
                else {
                    if (p<q && *p=='-') ++p;
                    while (p<q && ht_class_data[*p]<32) ++p;
                    if (p<q && *p==' ') ++p;
                }
                rows[count].name=p;
                rows[count].size=q-p;
            }
            ++count;
        }
        if (q==end) break;
        p=q+1;
    }
    out->next=rows;
    out->remaining=count;
    return count>=5;
}
