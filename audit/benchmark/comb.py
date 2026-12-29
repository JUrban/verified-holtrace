"""Fresh single-core runs. Validate all three code ranges and the class table."""
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys


def digest(path):
    with open(path, "rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def output(*args, **kw):
    return subprocess.check_output(args, text=True, **kw)


cpu = os.getenv("CPU", "18")
sample = Path(sys.argv[1])
exe = "build/comb-bench"
symbols = output("nm", "-S", exe)
sections = output("objdump", "-h", exe)
base = int(next(line.split()[3] for line in sections.splitlines() if " .text " in line), 16)
output("objcopy","-O","binary","-j",".text",exe,"build/benchcomb.bin")
code = Path("build/benchcomb.bin").read_bytes()
result = dict(cpu=cpu, sample=digest(sample), exe=digest(exe), bins=2**24)
for fun, file in [("ht_bind","bind"), ("ht_apply","apply"), ("ht_comb32","comb")]:
    addr, size, _, _ = next(line.split() for line in symbols.splitlines()
                            if line.endswith(" T " + fun))
    offset = int(addr,16) - base
    binary = Path("build/raw" + file + ".bin")
    if code[offset:offset+int(size,16)] != binary.read_bytes():
        raise ValueError(f"{fun} identity")
    result[fun] = digest(binary)
output("objcopy","-O","binary","-j",".ht_classes",exe,"build/benchclasses.bin")
if Path("build/benchclasses.bin").read_bytes() != Path("build/combclasses.bin").read_bytes():
    raise ValueError("classification table mismatch")
result["classes"] = digest("build/benchclasses.bin")

names = ["intern", "typed", "payload"]
times = {name: [] for name in names}
signature = set()
for i in range(6):
    for mode in names[i%3:] + names[:i%3]:
        with sample.open("rb") as stream:
            n, size, count, checksum, wall = output("taskset","-c",cpu,exe,mode,
                                                   stdin=stream).split()
        signature.add((int(n),int(size),int(count),int(checksum)))
        if len(signature) != 1:
            raise ValueError("application count or ID sequence changed")
        times[mode].append(float(wall))
result["entries"],result["payload_bytes"],result["distinct"],result["checksum"] = signature.pop()
result.update(times=times, medians={k: statistics.median(v) for k,v in times.items()})
print(json.dumps(result, indent=2))
