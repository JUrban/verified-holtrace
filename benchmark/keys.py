"""Extract the two term IDs of each verified application declaration."""
import os
from pathlib import Path
import subprocess
import sys

src = Path("build/holtrace-20261122")
code = (src / "holtrace-verify.c").read_text()
mark = "  term_new_eval(outputtype,funterm,pointterm);"
assert code.count(mark) == 1
code = code.replace(mark, mark + """
  if (funterm.pos < 0 || funterm.pos > UINT32_MAX ||
      pointterm.pos < 0 || pointterm.pos > UINT32_MAX) abort();
  uint64_t key = ((uint64_t)funterm.pos << 32) | (uint64_t)pointterm.pos;
  if (fwrite(&key,sizeof key,1,stdout) != 1) abort();
""")
Path("build/keys.c").write_text(code)
subprocess.run(["gcc", "-O3", "-fwrapv", "-I", src, "build/keys.c", src / "in.c",
                src / "maybesandbox.c", "-o", "build/keys"], check=True)
with open(sys.argv[1], "rb") as stream, open(sys.argv[2], "wb") as out:
    subprocess.run(["taskset", "-c", os.getenv("CPU", "18"), "build/keys"],
                   stdin=stream, stdout=out, check=True)
