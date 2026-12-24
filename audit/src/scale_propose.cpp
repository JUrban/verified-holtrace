// Optional, untrusted. Read only the proof and propose the same words
// as "holtrace-task propose". No part of the goals file is read here.
#include "task_trace.hpp"
#include <cstdio>

extern "C" const struct vector *ht_suggest(const uint8_t *bs, size_t n, size_t *count) {
    try {
        static task::Rows rows;
        static std::vector<struct vector> vectors;
        task::Trace trace({reinterpret_cast<const char *>(bs),n});
        trace.read();
        rows=trace.propose();
        for (auto &row:rows) vectors.push_back({row.data(),row.size()});
        *count=rows.size();
        return vectors.data();
    } catch (const std::exception &e) {
        fprintf(stderr,"cannot propose comparison data: %s\n",e.what());
        return nullptr;
    }
}
