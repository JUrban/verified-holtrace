/* Interface to the separate file-task launcher, one call per process. */
#pragma once
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif
struct vector { const uint16_t *words; uint64_t count; };
extern const struct vector ht_standard[3];

struct file_result {
    uint64_t claims, required;
#ifdef HT_TASK_LIMITS
    char diagnosis[320];
    int retry_large;
#endif
};

#ifdef HT_TASK_LIMITS
struct ht_inst;
struct ht_pin;
extern void ht_report_limit(const struct ht_inst *, uint64_t, const uint8_t *,
                            size_t, const struct ht_pin *, struct file_result *);
#endif

int ht_file_check(const uint8_t *data, size_t size, int huge,
                  struct vector goal, const struct vector *pins, size_t count,
                  const char *const *absent, struct file_result *result);
#ifdef __cplusplus
}
#endif
