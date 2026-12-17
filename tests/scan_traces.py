"""Cross-check every numeric run reached by the real C parser on known valid traces."""
import os
from pathlib import Path
import subprocess
import sys

src = Path("build/holtrace-20261122")
code = (src / "holtrace-verify.c").read_text()


def inject(mark, replacement):
    global code
    if code.count(mark) != 1:
        raise ValueError(mark)
    code = code.replace(mark, replacement)


check_ids = os.getenv("CHECK_INDEX") == "1"
check_fetch = os.getenv("CHECK_FETCH") == "1"
if check_fetch:
    # Each absolute slot has a distinct, reproducible 64-bit value. Use
    # only the prefix initialized so far, regardless of the ID namespace.
    inject("static num subid(const char **s,num id)", """
struct fetch_result { uint64_t value, remaining; };
extern const unsigned char ht_class_data[512];
extern struct fetch_result ht_fetch32(const char *, uint64_t, const unsigned char *,
                                     uint64_t, const uint64_t *);
extern uint64_t ht_put64(uint64_t *, uint64_t, uint64_t, uint64_t);
static uint64_t *slots, used, capacity;
static unsigned long long crosschecks;

static uint64_t entry(uint64_t i) { return i * UINT64_C(0x9e3779b97f4a7c15); }

static num subid(const char **s,num id)""")
    inject("  num result = subid_core(s,id);", """
  const char *start = *s;
  num result = subid_core(s,id);
  if (id >= 0) {
    if (result < 0 || result >= id || id > 1000000000) abort();
    if (capacity < (uint64_t)id) {
      capacity = 2 * (uint64_t)id;
      slots = realloc(slots,capacity*sizeof *slots);
      if (!slots) abort();
    }
    while (used < (uint64_t)id) {
      if (ht_put64(slots,used,capacity,entry(used)) != used+1) abort();
      ++used;
    }
    uint64_t n = (uint64_t)(in_buf + in_bytes - start);
    struct fetch_result got = ht_fetch32(start,n,ht_class_data,id,slots);
    if (got.value != entry(result) ||
        got.remaining != n - (uint64_t)(*s-start)) abort();
    ++crosschecks;
  }""")
    inject("  verify();", '  verify();\n  printf("%llu arena lookups matched\\n",crosschecks);')
    sample = None
    files = ["-Lbuild", "-l:fetch.so", "-l:arena.so", "-Wl,-rpath,$ORIGIN"]
elif check_ids:
    inject("static num subid(const char **s,num id)", """
struct index_result { uint64_t distance, remaining; };
extern const unsigned char ht_class_data[512];
extern struct index_result ht_index32(const char *, uint64_t, const unsigned char *, uint64_t);
static unsigned long long crosschecks;

static num subid(const char **s,num id)""")
    inject("  num result = subid_core(s,id);", """
  const char *start = *s;
  num result = subid_core(s,id);
  if (id >= 0) {
    uint64_t n = (uint64_t)(in_buf + in_bytes - start);
    struct index_result got = ht_index32(start,n,ht_class_data,id);
    if (got.distance != (uint64_t)(id-1-result) ||
        got.remaining != n - (uint64_t)(*s-start)) abort();
    ++crosschecks;
  }""")
    inject("  verify();", '  verify();\n  printf("%llu references matched\\n",crosschecks);')
    sample = None
    files = ["build/index.o", "src/classes.S"]
else:
    files = ["build/scan.o", "src/digits.S"]
    inject("static num subid_core", """
    struct scan_result { uint64_t acc, remaining; };
    extern const unsigned char ht_digit_data[256];
    extern struct scan_result ht_scan32(const char *, uint64_t, const unsigned char *);
    static unsigned long long crosschecks;

    static num subid_core""")
    inject("  num result = 0;\n  for (;;) {", """
      const char *start_digit = t;
      num result = 0;
      for (;;) {""")
    inject("  if (*t == ' ') ++t;", """
      uint64_t n = (uint64_t)(in_buf + in_bytes - start_digit);
      struct scan_result got = ht_scan32(start_digit,n,ht_digit_data);
      if (got.acc != (uint64_t)result || got.remaining != n - (uint64_t)(t-start_digit))
        abort();
      ++crosschecks;
      if (*t == ' ') ++t;""")
    inject("  verify();", '  verify();\n  printf("%llu magnitudes matched\\n",crosschecks);')
    sample = os.environ.get("SCAN_SAMPLE")
    if sample:
        if len(sys.argv) != 2:
            raise ValueError("one trace per sample")
        inject("  ++crosschecks;", """  ++crosschecks;
      if (fwrite(start_digit,1,t-start_digit,stdout) != (size_t)(t-start_digit)) abort();
      if (putchar(10) == EOF) abort();""")
        inject('printf("%llu magnitudes', 'fprintf(stderr,"%llu magnitudes')
exe = "build/" + ("fetch" if check_fetch else "index" if check_ids else "scan") + "-trace"
Path(exe + ".c").write_text(code)
subprocess.run(["gcc", "-O3", "-fwrapv", "-I", src, exe + ".c", src / "in.c",
                src / "maybesandbox.c", *files,
                "-o", exe], check=True)
for path in sys.argv[1:]:
    with open(path, "rb") as stream:
        print(path, flush=True)
        subprocess.run(["taskset", "-c", os.getenv("CPU", "18"), exe],
                       stdin=stream, stdout=open(sample, "wb") if sample else None, check=True)
