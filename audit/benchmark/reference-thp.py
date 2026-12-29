"""Secondary C baselines. Change page advice or reserve space for vector growth."""
import argparse
from pathlib import Path
import shutil
import subprocess
from run import digest

parser = argparse.ArgumentParser()
mode = parser.add_mutually_exclusive_group()
mode.add_argument("--reserve", action="store_true")
mode.add_argument("--snapshot", action="store_true",
                  help="reserve both large vectors and the C input snapshot")
args = parser.parse_args()
base = Path("build/holtrace-20261122")
variant = "snapshot" if args.snapshot else "reserve" if args.reserve else "thp"
out = Path(f"build/reference-{variant}")
out.mkdir(exist_ok=True)
if digest(base/"vector.h") != "e5c1c67e2d2192e84a1688a266969bf5cb6961c4f3a2b75f9cf852ab6dea52ef":
    raise ValueError("unexpected upstream vector implementation")
for name in ("Makefile", "holtrace-verify.c", "in.c", "in.h", "maybesandbox.c", "maybesandbox.h"):
    shutil.copyfile(base/name, out/name)
src = (base/"vector.h").read_text()
needle = "    if (!VECTOR_newdata) abort();"
if src.count(needle) != 1:
    raise ValueError("missing allocation check")
# Cover the allocation's pages before the existing memset. Keep both
# allocator metadata and user data in the same VMA for future mremap.
prefix = """
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>
#include <stdlib.h>

static void vector_advise(void *ptr, size_t bytes) {
    if (bytes < (1u << 27)) return;
    long page = sysconf(_SC_PAGESIZE);
    if (page <= 0) abort();
    uintptr_t offset = (uintptr_t) ptr % page;
    if (madvise((void *) ((uintptr_t)ptr-offset), bytes+offset, MADV_HUGEPAGE)) abort();
}
"""
if args.reserve or args.snapshot:
    grow = "reallocarray(VECTOR_v->VECTOR_data,VECTOR_n,sizeof(X))"
    release = "free(VECTOR_v->VECTOR_data)"
    if src.count(grow) != 1 or src.count(release) != 1:
        raise ValueError("unexpected vector growth or release")
    used = "VECTOR_v->VECTOR_data,VECTOR_v->VECTOR_allocated*sizeof(X)"
    src = src.replace(grow, f"vector_grow({used},VECTOR_n*sizeof(X))")
    src = src.replace(release, f"vector_release({used})")
    prefix = Path("benchmark/reserve.h").read_text()
    if args.snapshot:
        # Keep in_init and its fstat, read loop, growth arithmetic and
        # trailing memset. Only substitute the two allocation calls.
        if digest(base/"in.c") != "1f64b33fded1b9d9943ed5f1bc66d4dbd9f5d62d5d94632943858a4b240e2c69":
            raise ValueError("unexpected upstream input snapshot")
        inp = (base/"in.c").read_text()
        for old, new in [("in_buf = malloc(in_alloc);", "in_buf = vector_grow(NULL,0,in_alloc);"),
                         ("in_buf = realloc(in_buf,newalloc);",
                          "in_buf = vector_grow(in_buf,in_alloc,newalloc);")]:
            if inp.count(old) != 1:
                raise ValueError("input allocation site missing")
            inp = inp.replace(old, new)
        # in_init retains its snapshot through process exit.
        (out/"in.c").write_text(prefix.replace("static void vector_release",
                                                "static inline void vector_release") + inp)
else:
    src = src.replace(needle, needle + " " + chr(92) + "\n    vector_advise(VECTOR_newdata, VECTOR_n*sizeof(X));")
(out/"vector.h").write_text(prefix + src)
subprocess.run(["make", "-B", "DSECCOMP=", "LIBSECCOMP=", "holtrace-verify"], cwd=out, check=True)
print(digest(out/"holtrace-verify"))
