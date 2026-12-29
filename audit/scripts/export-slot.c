/* Cache hint for the optional HOLTrace producer, never linked to the checker.
   The collector may move the object. A hit always tests physical equality
   against a live OCaml reference, so a change of slot costs only a lookup. */
#include <caml/mlvalues.h>
#include <stdint.h>

CAMLprim value ht_export_slot(value v) {
    uint64_t bits = ((uint64_t)(uintnat)v >> 3) * UINT64_C(0x9e3779b97f4a7c15);
    return Val_long(bits >> (64-20));
}
