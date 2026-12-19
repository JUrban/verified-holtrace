"""Secondary baseline. Apply the same 128 MiB THP threshold to C vectors."""
from pathlib import Path
import shutil
import subprocess
from run import digest

base = Path("build/holtrace-20261122")
out = Path("build/reference-thp")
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
(out/"vector.h").write_text(prefix + src.replace(
    needle, needle + " " + chr(92) + "\n    vector_advise(VECTOR_newdata, VECTOR_n*sizeof(X));"))
subprocess.run(["make", "-B", "DSECCOMP=", "LIBSECCOMP=", "holtrace-verify"], cwd=out, check=True)
print(digest(out/"holtrace-verify"))
