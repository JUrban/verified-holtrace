"""Exercise the actual callback-free three-rule binary."""
from pathlib import Path
import subprocess


def run(data, accepted):
    p = subprocess.run(["build/unary"], input=data, capture_output=True, timeout=5)
    want = (0, b"accepted |- (\\p:bool. p) p = p\n") if accepted else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (data[:120], p)


proof = Path("tests/unary.50").read_bytes()
prefix = proof.split(b"U&\n", 1)[0]
for data in [proof, prefix + b"B#\nt!\n", prefix + b"R&\nt%\n" * 10000 + b"B#\nt!\n"]:
    run(data, True)
    p = subprocess.run(["build/holtrace-20261122/holtrace-verify"],
                       input=data, capture_output=True, check=True)
    assert b"verified " in p.stdout + p.stderr
for i in range(len(proof)):
    run(proof[:i], False)
for replacement in (b"t&", b"t!!", b"t@", b"t!", b"t% "):
    run(proof.replace(b"t%", replacement), False)
for data in [proof + b"B#\n", proof + b"t!\n", proof.replace(b"d#p", b"d#q"),
             proof.replace(b"U&", b"U#"), proof.replace(b"B#", b"B&"),
             proof.replace(b"R&", b"R#"), proof.replace(b"t&&", b"t&")]:
    run(data, False)
for file in Path("tests").glob("*.50"):
    if file.name != "unary.50":
        run(file.read_bytes(), False)
print("PASS: callback-free U R B executable, exact EOF, truncations, malformed and unsupported claims")
