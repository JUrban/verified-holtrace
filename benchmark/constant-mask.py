#!/usr/bin/env python3
"""Measure a change to projection. Only the leaf routine has a machine proof.

Build both normal images with make holtrace-goals holtrace-goals-small.
Run on known benchmark inputs only. The temporary binary is never installed.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "scripts"))
from intro import IMAGE, LARGE_IMAGE


def build(work, small):
    # The leaf at project+216 has its one-based named ID in ecx after
    # the first LEA. Replace five bytes (XOR and BTS) by a call.
    # This variant assumes a full typed context (not standalone projection).
    # ht_inst.projection = ctx+216. Named records point at qualified names,
    # whose first character is the low byte of a suffix key.
    name = "intro" if small else "intro-large"
    source = f"build/{name}.image"
    image = Path(source).read_bytes()
    leaf = 8048 + 227
    if sha256(image).hexdigest() != (IMAGE if small else LARGE_IMAGE):
        raise ValueError("unexpected baseline")
    if image[leaf:leaf+5] != bytes.fromhex("31 d2 0f ab ca"):
        raise ValueError("unexpected leaf")
    adapter = Path("src/scale_call.S").read_text()
    original = f'    .incbin "{source}"'
    assert adapter.count(original) == 1
    adapter = adapter.replace(original, f'''    .incbin "{source}",0,{leaf}
    call .Luser_mask
    .incbin "{source}",{leaf+5}''')
    adapter += """
.section .ht_scale,"ax",@progbits
#define HT_LEAF_INLINE
#include "variable_leaf.S"
"""
    src = work/"mask.S"
    src.write_text(adapter)
    exe = work/"unverified-mask"
    (work/"holtrace-goals-search").symlink_to(root/"build/holtrace-goals-search")
    subprocess.run(["cc", "-Isrc", "-DHT_RESERVE", "-DHT_INTRO", "-DHT_SHEET",
                    *([] if small else ["-DHT_LARGE_STACK"]), src,
                    f"build/sheet-{'small' if small else 'large'}-launch.o",
                    "build/sheet-runtime.o", "build/sheet-diagnostic.o", "-o", exe],
                   check=True)
    # Check that the isolated routine covered by HT_VARIABLE_LEAF really
    # occupies the end of this section in the experiment.
    section = work/"scale.bin"
    subprocess.run(["objcopy", "-O", "binary", "-j", ".ht_scale", exe, section], check=True)
    leaf_code = bytes.fromhex("4889d848c1e004498b040148c1e81f48c1e0044c8b9728ffffff"
                              "31d241807c02f06374030fabcac3")
    if not section.read_bytes().endswith(leaf_code):
        raise ValueError("unexpected variable leaf code")
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small", action="store_true")
    parser.add_argument("--pairs", type=int, default=0)
    parser.add_argument("--expect", type=int, required=True)
    parser.add_argument("goals", type=Path)
    parser.add_argument("proof", type=Path)
    args = parser.parse_args()
    if args.pairs < 0:
        parser.error("--pairs must be nonnegative")
    goals, proof = args.goals.resolve(), args.proof.resolve()
    os.chdir(root)
    with tempfile.TemporaryDirectory(dir=root/"build") as tmp:
        variant = build(Path(tmp), args.small)
        baseline = Path("build/holtrace-goals-" + ("small" if args.small else "large"))
        print("Experimental mask, no whole-checker proof. Frames", 1024 if args.small else 65536,
              "Proof", proof.name, flush=True)
        for i in range(args.pairs or 1):
            order = [baseline, variant] if args.pairs else [variant]
            if i % 2:
                order.reverse()
            for exe in order:
                print(exe.name, flush=True)
                subprocess.run(["/usr/bin/time", "-f", "real=%e user=%U sys=%S peak_kib=%M",
                                exe, "--stream", "--expect", str(args.expect), goals, proof],
                               check=True)


if __name__ == "__main__":
    main()
