"""Extract records from accepted inputs. Native little-endian uint32 on x86."""
from pathlib import Path
import subprocess
import sys

upstream = Path("build/holtrace-20261122")
source = (upstream / "holtrace-verify.c").read_text()
for anchor, code in [
    ('#include <stdio.h>', '#include <string.h>\n#include <stdio.h>'),
    ('static char lastinftag;', Path("benchmark/projection/extract.c").read_text() + '\nstatic char lastinftag;'),
    ('  vector_term_ptr_empty(&infhyp);', '  emit_claim(lastinftag,hypstart,hypstop,conclusion);\n  vector_term_ptr_empty(&infhyp);'),
    ('  verify();\n', '  verify();\n  emit_terms();\n'),
]:
    if source.count(anchor) != 1:
        raise ValueError(f"source mismatch at {anchor}")
    source = source.replace(anchor, code)

Path("build/projection_extract.c").write_text(source)
subprocess.run(["gcc", "-O3", "-fwrapv", "-Wall", "-Wextra", "-I", upstream,
                "-o", "build/projection_extract", "build/projection_extract.c",
                upstream / "in.o", upstream / "maybesandbox.o"], check=True)
for path in map(Path, sys.argv[1:]):
    out = Path("build") / (path.name + ".proj")
    with path.open("rb") as fi, out.with_suffix(".tmp").open("wb") as fo:
        subprocess.run(["build/projection_extract"], stdin=fi, stdout=fo, check=True)
    out.with_suffix(".tmp").replace(out)
