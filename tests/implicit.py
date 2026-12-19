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
# TRANS consumes an implicit REFL. Its explicit result survives the
# reset. Internal slots must stay invalid even if the same terms recur.
block = (b"HOLTrace 1 implicit-1\naA\nb0bool\nb2@!fun\nb2#!fun\nc!=\nd$x\n"
         b"e@@!\ne#!@\nIR#\nV!!\nt!\n")
check("reference-blocks",block+b"/!LIVE\n",True)
check("reference-blocks",block+b"/@OLD\n",False)
check("reference-blocks",block+b"V@@\nt!\n",False)
check("reference-blocks",block+b"IR#\nV!!\nt!\nV$$\nt!\n",False)
check("reference-blocks",block.replace(b"IR#\n", b"IR#\naB\n"),False)
check("reference-blocks",block+b"IR#\n",False)
check("reference-blocks",block+b"S@\nt!\n",False)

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
        ordered = subprocess.run(["build/blocks",path],capture_output=True,check=True)
        assert json.loads(ordered.stderr)["implicit"] == data.count(b"\nI")
        assert check("reference-blocks",ordered.stdout,True) == check(
            "reference-implicit",ordered.stdout,True)
        print(family, len(data), hashlib.sha256(data).hexdigest(), len(ordered.stdout))
print("PASS: disjoint encodings, invalid implicit steps, prime encodings and block reclamation")
