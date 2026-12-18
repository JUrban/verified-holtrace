"""Extract records from accepted inputs. Native little-endian uint32 on x86."""
from pathlib import Path
import subprocess
import sys

upstream = Path("build/holtrace-20261122")
source = (upstream / "holtrace-verify.c").read_text()
inst = sys.argv[1:2] == ["--inst"]
stem = "build/inst_extract" if inst else "build/projection_extract"
edits = [
    ('#include <stdio.h>', '#include <string.h>\n#include <stdio.h>'),
    ('static char lastinftag;', Path("benchmark/projection/extract.c").read_text() + '\nstatic char lastinftag;'),
    ('  vector_term_ptr_empty(&infhyp);', '  emit_claim(lastinftag,hypstart,hypstop,conclusion);\n  vector_term_ptr_empty(&infhyp);'),
    ('  verify();\n', '  verify();\n  emit_terms();\n'),
]
if inst:
    edits += [
        ("static num tag_S_th;", "static vector_num inst_pairs;\nstatic num tag_S_th;"),
        ("    type_ptr fromtype;\n    if (!term_is_var(from,",
         "    vector_num_append(&inst_pairs,from.pos); vector_num_append(&inst_pairs,to.pos);\n"
         "    type_ptr fromtype;\n    if (!term_is_var(from,"),
        ("    if (!type_is_tyvar(from))", "    vector_num_append(&inst_pairs,from.pos); "
         "vector_num_append(&inst_pairs,to.pos);\n    if (!type_is_tyvar(from))"),
        ("static void emit_claim(", Path("benchmark/projection/operands.c").read_text() + "\nstatic void emit_claim("),
        ("    num a = 0, b = 0;", "    save_operands(tag);\n    num a = 0, b = 0;"),
        ("    if (fflush(stdout)", "    emit_operands(types,ht,mask);\n    if (fflush(stdout)"),
    ]
for anchor, code in edits:
    if source.count(anchor) != 1:
        raise ValueError(f"source mismatch at {anchor}")
    source = source.replace(anchor, code)

Path(stem + ".c").write_text(source)
subprocess.run(["gcc", "-O3", "-fwrapv", "-Wall", "-Wextra", "-I", upstream,
                "-o", stem, stem + ".c",
                upstream / "in.o", upstream / "maybesandbox.o"], check=True)
for path in map(Path, sys.argv[2 if inst else 1:]):
    out = Path("build") / (path.name + (".inst" if inst else ".proj"))
    tmp = out.with_name(out.name + ".tmp")
    with path.open("rb") as fi, tmp.open("wb") as fo:
        subprocess.run([stem], stdin=fi, stdout=fo, check=True)
    tmp.replace(out)
