"""Assemble the declaration-at-installation engine beside the published image.

The proof run uses these same two objects. The bytes are also asserted
literally by HOL Light, including the call and both relative jumps.
"""
from hashlib import sha256
import os
from pathlib import Path
import shlex
import shutil
import sys
import subprocess
import tempfile

BASE = "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f"
IMAGE = "f2b41c2d5838a168b634357fe2705e5e4c5ae2e062ed1cbbe440de0367a5f72e"
LARGE_BASE = "ef71d550ebcf61bcb249d5015b0b6bb0dfa4b6ce7c96dc486daa2685a866ee35"
LARGE_IMAGE = "1563c22318eb7b7a5abf77a304d3e5743e5b3fac7aa5ed34406e9616ff4e08db"
GATE = 640 + 114 + 18763
END = GATE + 6957


def assemble(root, proof=False, large=False):
    out = root/"build"
    source = "checker-large" if large and not proof else "verified-holtrace"
    dest = "intro-large" if large and not proof else "intro"
    body = (out/(source+".image")).read_bytes()
    if sha256(body).hexdigest() != (LARGE_BASE if large else BASE):
        raise ValueError("unexpected base checker")
    cc = shlex.split(os.environ.get("CC", "cc"))
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        (work/"build").mkdir()
        # The .incbin routines below the dispatch code are unchanged.
        # Extract their exact bytes even in an assembler-only checkout.
        parts = [("bijuse",350), ("bfull",746), ("ainstall",2589),
                 ("dread",5488), ("bijtheorem",5827)]
        for (name,start),stop in zip(parts, [p[1] for p in parts[1:]] + [6957]):
            (work/f"build/{name}.bin").write_bytes(body[GATE+start:GATE+stop])
        for obj, source in [("typedgate","typedgate"), ("anchor","intro_anchor")]:
            subprocess.run([*cc, "-DHT_INTRO", "-c", root/f"src/{source}.S", "-o", obj+".o"],
                           cwd=work, check=True)
            subprocess.run(["objcopy","-O","binary","-j",".text",obj+".o",obj+".bin"],
                           cwd=work, check=True)
        gate = (work/"typedgate.bin").read_bytes()
        anchor = (work/"anchor.bin").read_bytes()
        image = body[:GATE] + gate + anchor
        if len(gate) != 6957 or len(anchor) != 147 or gate[44:] != body[GATE+44:END]:
            raise ValueError("changed engine layout")
        if sha256(image).hexdigest() != (LARGE_IMAGE if large else IMAGE):
            raise ValueError("unexpected declaration checker")
        (out/(dest+".image")).write_bytes(image)
        (out/(dest+".bin")).write_bytes(image[640:])
        if proof:
            # Only in the disposable wide.py workspace.
            for obj in ["typedgate","anchor"]:
                for ext in [".o",".bin"]:
                    shutil.copyfile(work/(obj+ext),out/(obj+ext))
            (out/"typed.bin").write_bytes(image[640:])
            (out/"typed-start.image").write_bytes(image)


def anchors(root):
    # In the independent FLT fixture the two subset entries have an
    # application on the left. The other 24 are constant equations.
    lines = []
    for line in (root/"tests/anchors.tokens").read_text().splitlines():
        terms = line.split()
        if terms[:5] != ["514", "514", "513", "516", "514"]:
            i = terms.index("512") + 1
            if terms[i] != "99":
                raise ValueError("unexpected constant equation")
            terms[i] = "118"
        lines.append(" ".join(terms))
    (root/"build/intro-anchors.tokens").write_text("\n".join(lines)+"\n")


def prepare(root, large=False):
    """Apply the changes only to the private, fully specialised HOL tree."""
    assemble(root, proof=True, large=large)
    anchors(root)
    with (root/"scripts/intro.patch").open("rb") as patch:
        subprocess.run(["patch","-p1","--fuzz=0","--batch","--forward"],
                       cwd=root, stdin=patch, check=True)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--large"]):
        sys.exit("usage: intro.py [--large]")
    assemble(Path(__file__).resolve().parents[1], large=bool(sys.argv[1:]))
