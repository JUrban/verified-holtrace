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
Path("build/scan-trace.c").write_text(code)
subprocess.run(["gcc", "-O3", "-fwrapv", "-I", src, "build/scan-trace.c", src / "in.c",
                src / "maybesandbox.c", "build/scan.o", "src/digits.S",
                "-o", "build/scan-trace"], check=True)
for path in sys.argv[1:]:
    with open(path, "rb") as stream:
        print(path, flush=True)
        subprocess.run(["taskset", "-c", os.getenv("CPU", "18"), "build/scan-trace"],
                       stdin=stream, stdout=open(sample, "wb") if sample else None, check=True)
