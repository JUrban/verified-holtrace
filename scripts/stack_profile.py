"""Build a separate two-file checker with its own HOL Light replay.

All source substitutions are in a fresh directory. A profile is published
locally under its own name only after the combined proof and image checks.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import resource
import shutil
import subprocess
import tempfile

import deep
import intro
from wide import once, install


def expected(image, frames, long_walk):
    """Predict the image from the pinned small build, independently of assembly."""
    buf = bytearray(image)
    scale = deep.frame_scale(frames)
    # Offsets include the character tables. All stack operands are imm32.
    slots = {
        -49152: [7475, 7866, 9336, 10522, 18149, 18926, 19921, 24027, 24180],
        -24576: [18318, 20090],
        24576: [19057, 19088, 24311, 24342],
        3071: [19191, 24445],
        3072: [18245, 18357, 19043, 19256, 20017, 20129, 24120, 24297, 24510],
        6144: [7639, 7970, 9561, 9633, 9786, 10656],
        1024: [8210],
    }
    for old, positions in slots.items():
        new = 3072 * scale - 1 if old == 3071 else old * scale
        for i in positions:
            if int.from_bytes(buf[i:i+4], "little", signed=True) != old:
                raise ValueError(f"unexpected stack operand at {i}")
            buf[i:i+4] = new.to_bytes(4, "little", signed=True)
    if long_walk:
        for i in (7903, 9357, 9710, 10543):
            if buf[i:i+3] != b"\x48\xff\xcd":
                raise ValueError(f"unexpected visit operand at {i}")
            buf[i:i+3] = b"\x48\x89\xed"
    return bytes(buf)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frames", type=int)
    parser.add_argument("--long-walk", action="store_true")
    args = parser.parse_args()
    frames = args.frames
    deep.frame_scale(frames)
    label = str(frames) + ("-long" if args.long_walk else "")
    base = Path(__file__).resolve().parents[1]
    build = base / "build"
    root = Path(tempfile.mkdtemp(prefix=f"profile-{label}-", dir=build))
    print("Profile work directory", root, flush=True)
    for name in ("src", "tests", "proof", "scripts", "benchmark"):
        shutil.copytree(base/name, root/name, ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copy(base/"Makefile", root)
    out = root/"build"
    out.mkdir()
    for entry in ("local", "hol-light", "holtrace-20261122"):
        (out/entry).symlink_to(build/entry)
    shutil.copytree(build/"s2n-bignum", out/"s2n-bignum", symlinks=True)
    once(root/"scripts/deep.py", "LARGE_FRAMES = 65536", f"LARGE_FRAMES = {frames}")
    if args.long_walk:
        once(root/"scripts/deep.py", "LONG_PROFILE = False", "LONG_PROFILE = True")
    for name, old, large in (("verified-holtrace", intro.BASE, intro.LARGE_BASE),
                             ("intro", intro.IMAGE, intro.LARGE_IMAGE)):
        image = (build/(name+".image")).read_bytes()
        if sha256(image).hexdigest() != old:
            raise ValueError(f"wrong reference {name}")
        digest = sha256(expected(image, frames, args.long_walk)).hexdigest()
        once(root/"scripts/intro.py", large, digest)
        print(f"{name} expected SHA-256 {digest}", flush=True)

    # The synthetic unit tests call the individual assembly routines
    # directly. The resulting executable uses its own private stack.
    reserve = frames * 48 + 2**20
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < reserve + 2**20:
        resource.setrlimit(resource.RLIMIT_STACK, (reserve + 2**20, hard))
    subprocess.run(["make", "prove-goals-large"], cwd=root, check=True)
    subtree, = out.glob("wide28-*")
    subprocess.run(["make", "link-holtrace-goals-large",
                    f"SHEET_LARGE=-DHT_LARGE_STACK -DHT_STACK_BYTES={reserve}"],
                   cwd=root, check=True)
    if (out/"intro-large.image").read_bytes() != (subtree/"build/intro.image").read_bytes():
        raise ValueError("launcher image differs from proof input")
    subprocess.run(["python3", "tests/goals-profile.py", "build/holtrace-goals-large",
                    str(frames), *(["--long-walk"] if args.long_walk else [])],
                   cwd=root, check=True)
    dest = build/("holtrace-goals-"+label)
    install(out/"holtrace-goals-search", build/"holtrace-goals-search")
    install(out/"holtrace-goals-large", dest)
    print("Proved profile", dest, flush=True)


if __name__ == "__main__":
    main()
