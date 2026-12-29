"""Instrument the pinned C parser in a separate build, without timing it."""
import json
from pathlib import Path
import os
import subprocess
import sys

src = Path("build/holtrace-20261122")
code = (src / "holtrace-verify.c").read_text()


def inject(old, new):
    global code
    if code.count(old) != 1:
        raise ValueError(f'expected unique pattern {old}')
    code = code.replace(old, new)


inject('static const num offset[128]', '''static unsigned long long histogram[256][3], tags[256];
static unsigned char current;
static const num offset[128]''')
inject('num o = offset[127&c];', '''num o = offset[127&c];
  if (id >= 0) ++histogram[current][o ? 0 : (c == '-' ? 1 : 2)];''')
inject('if (start) handleline(start,i);', '''if (start) {
        current = (unsigned char) in_buf[start];
        ++tags[current];
        handleline(start,i);
      }''')
inject('  verify();', '''  verify();
  for (int i = 0; i < 256; ++i) if (tags[i])
    printf("%c %llu %llu %llu %llu\\n", i, tags[i], histogram[i][0],
        histogram[i][1], histogram[i][2]);''')
Path("build/census.c").write_text(code)
subprocess.run(["gcc", "-O3", "-fwrapv", "-I", src, "build/census.c", src / "in.c",
                src / "maybesandbox.c", "-o", "build/census"], check=True)
result = {}
for path in sys.argv[1:]:
    with open(path, "rb") as stream:
        lines = subprocess.check_output(["taskset", "-c", os.getenv("CPU", "18"),
                                         "build/census"], stdin=stream, text=True)
    records = {}
    for line in lines.splitlines():
        tag, *counts = line.split()
        records[tag] = dict(zip(("lines", "short", "negative", "absolute"),
                                map(int, counts), strict=True))
    result[path] = records
print(json.dumps(result, indent=2))
