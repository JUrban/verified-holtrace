"""Recheck the exported scalar framer from the empty archive on one core."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from run import check_reference, digest, machine, run

info = machine()
source = "build/frame-identity.50"
elf = "build/check-framer-deep"
c = "build/holtrace-20261122/holtrace-verify"
image = digest(elf+".image")
if image != "f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99":
    raise ValueError("unexpected checker section")
if digest("build/deep-framer.tokens") != "584f1079471cfdb1d929cf4c6cfbe5fff00665a12653eb821d893799bb40f395":
    raise ValueError("unexpected target vector")
log = Path("build/frame-identity.log").read_bytes()
if not re.search(rb"^(?:# *)?FRAME_EXPORTED$",log,re.M):
    raise ValueError("incomplete export")
stages = {}
counts = [0]*8
data = hashlib.sha256()
with open(source,"rb") as f:
    for m in re.finditer(rb"^# *HT_STAGE (\w+) (\d+) ([\d.]+)$",log,re.M):
        name = m[1].decode()
        size = int(m[2])
        if size <= f.tell():
            raise ValueError("non-increasing stages")
        while f.tell() < size:
            block = f.read(min(size-f.tell(),8<<20))
            if not block:
                raise ValueError("truncated stage")
            if not block.endswith(b"\n"):
                block += f.readline()
            if f.tell()>size or not block.endswith(b"\n"):
                raise ValueError("stage inside a record")
            data.update(block)
            counts[0] += block.count(b"\n")
            for j, chars in enumerate((b"ab",b"cdef",b"t",b"A",b"/",b"X",b"C"),1):
                counts[j] += (block[0] in chars)+sum(block.count(b"\n"+bytes([op])) for op in chars)
        stages[name] = dict(bytes=size, cpu_s=float(m[3]), counts=counts.copy(),sha256=data.hexdigest())
    if list(stages) != ["core","x86","record","frame"]:
        raise ValueError("unexpected stage list")
    tail = f.read()
    if tail != b"/!HT_FRAME_SUBROUTINE\n":
        raise ValueError(f"expected a final named root, got {tail[:80]!r}")
    data.update(tail)
    counts[0] += 1
    counts[5] += 1

summary = json.loads(subprocess.check_output(["build/depth",source]))
lines, types, terms, claims, subsets, names, axioms, definitions = counts
if (terms,claims,axioms) != (summary["terms"],summary["claims"],3):
    raise ValueError("inconsistent totals")
report = dict(**info, file=source, source=data.hexdigest(),depth=summary,
              binary=elf,sha256=digest(elf),image=image, reference_sha256=digest(c),
              reference_image=check_reference(c,"original"), stages=stages, counts=counts)
# Inferences may include a constant introduction without a separate t.
# Inspect the count reported by C and compare all declaration/claim totals.
for program, typed, key in [(c,False,"reference"),(elf,True,"checker")]:
    verdict, stats = run(program,source,typed,faults=True,target="framer",
                         reference_verdict=None)
    if not typed:
        pattern = (rf"verified {summary['bytes']} bytes, {lines} lines, {types} types, "
                   rf"{terms} terms, \d+ infs, {claims} thms, {subsets} typedefs")
        if not re.fullmatch(pattern,verdict):
            raise ValueError(f"wrong C report {verdict}")
    report[key] = dict(verdict=verdict,**stats)
    print(verdict,file=sys.stderr,flush=True)
print(json.dumps(report,indent=2))
