"""The original and experimental input headers must be disjoint."""
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def check(program, data, ok):
    p = subprocess.run([f"build/{program}/holtrace-verify"], input=data,
                       capture_output=True)
    if p.returncode != (0 if ok else 100):
        raise SystemExit((program,p.returncode,p.stderr))
    return p.stderr


def reject(data):
    check("reference-implicit", data, False)


head = b"HOLTrace 1 implicit-1\naA\nd!x\n"
for tail in [b"I\n",b"IV!!\n",b"IR!\nIS!\n",b"IR!\nIT!\n",b"IR!\nIE!!\n",
             b"R!\nIR!\n",b"IX!\n",b"IR!\nt!\n",b"IR!\nIC!bad\n",b"IR!\nIV!!"]:
    reject(head+tail)
check("reference-implicit",head+b"IR!\nIV!!\n",True)
with tempfile.TemporaryDirectory(dir="build") as tmp:
    prime = Path("build/prime.50")
    reject(prime.read_bytes())
    for family in ("EF","EFVBPZUR"):
        path = Path(tmp)/family
        report = json.loads(subprocess.check_output(
            ["build/sequents",prime,"--implicit",family,path]))
        data = path.read_bytes()
        assert data.count(b"\nI") == report["private"][family]["claims"]
        check("holtrace-20261122",data,False)
        message = check("reference-implicit",data,True)
        assert b"91068 infs, 91068 thms, 6 typedefs" in message
        print(family, len(data), hashlib.sha256(data).hexdigest())
print("PASS: disjoint encodings, invalid implicit steps, both prime encodings")
