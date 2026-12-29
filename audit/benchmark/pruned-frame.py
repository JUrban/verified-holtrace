"""Recheck the pruned scalar reader proof with the released image."""
import json
from pathlib import Path
from statistics import median
import subprocess
from run import check_reference, digest, machine, run

info = machine()
source = "build/frame-laws.50"
raw = "build/frame-first-prune.50"
c, x = "build/holtrace-20261122/holtrace-verify", "build/check-pruned-frame"
target = "build/pruned-framer.tokens"
hashes = {
    x+".image": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
    target: "b9a16f7a51aba60e3f53b50e101de367543c7acaf79f7b861306508d8d7e7829",
    source: "d67d1a94725e86cd4f128b382833d7b5fe01af34026bb313ad775ef60ceecc33",
    raw: "b8871ab7d42ab59984a09210e8894e668be86dee47e2fb66eee588200e5e9863",
}
for path, expected in hashes.items():
    if digest(path) != expected:
        raise ValueError(f"unexpected {path}")
reference_image = check_reference(c, "original")
if digest("build/check-framer.image") != hashes[x+".image"]:
    raise ValueError("the two launchers must use the same checker image")
# The first pruning lacks some subset claims. The other control uses
# the unpruned task vector against the renumbered proof.
for binary, proof in ((x,raw), ("build/check-framer",source)):
    s = subprocess.run([binary, "framer", proof], capture_output=True)
    if s.returncode != 100 or s.stdout:
        raise ValueError("expected rejection")
with Path(raw).open("rb") as f:
    subprocess.run([c], stdin=f, check=True, capture_output=True)
depth = json.loads(subprocess.check_output(["build/depth", source]))
expected = "verified 51013096 bytes, 6547190 lines, 27070 types, 3079427 terms, 1720537 infs, 1720154 thms, 39 typedefs"
samples = []
for k in range(5):
    pair = {}
    for j in (k%2, 1-k%2):
        binary = (c,x)[j]
        verdict, stats = run(binary,source,bool(j),faults=True,target="framer",
                             reference_verdict=expected)
        pair[("reference","checker")[j]] = dict(verdict=verdict,**stats)
    samples.append(pair)
for path, expected in hashes.items():
    if digest(path) != expected:
        raise ValueError(f"changed {path}")
print(json.dumps(dict(**info, hashes=hashes, depth=depth, reference_image=reference_image,
                      binaries={p:digest(p) for p in (c,x)}, samples=samples,
                      median_s={k:median(s[k]["wall_s"] for s in samples)
                                for k in ("checker","reference")}), indent=2))
