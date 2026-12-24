/* Find the next candidate spelling after a complete LF record.
   This is a launcher optimization. All names still go through the
   manifest check and each is matched to its actual declaration.
   At entry p[-1] is LF. Only the range [p-1,end) may be read. */
#ifndef HT_HINT_SCAN_H
#define HT_HINT_SCAN_H
#include <stdint.h>
#include <emmintrin.h>

static const uint8_t *next_declaration(const uint8_t *p, const uint8_t *end) {
    const __m128i lf=_mm_set1_epi8(10), letter=_mm_set1_epi8('A');
    const __m128i mask=_mm_set1_epi8(~2);
    while (end-p>=16) {
        __m128i prev=_mm_loadu_si128((const __m128i_u *)(p-1));
        __m128i next=_mm_loadu_si128((const __m128i_u *)p);
        /* Clearing bit 1 maps exactly A and C to A. */
        __m128i lines=_mm_cmpeq_epi8(prev,lf);
        __m128i tags=_mm_cmpeq_epi8(_mm_and_si128(next,mask),letter);
        unsigned hits=_mm_movemask_epi8(_mm_and_si128(lines,tags));
        if (hits) return p+__builtin_ctz(hits);
        p+=16;
    }
    while (p<end && !(p[-1]==10 && (*p=='A' || *p=='C'))) p++;
    return p;
}
#endif
