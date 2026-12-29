"""Change one typed vector in a private launcher. Keep .ht_start and the input fixed."""
from array import array
import argparse
import hashlib
import json
import mmap
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile


def token(name):
    words = array("H", [512, *("c"+name).encode()])
    words[-1] += 256
    return words.tobytes()


def section(elf, work):
    out = work/"checker.image"
    subprocess.run(["objcopy", "-O", "binary", "-j", ".ht_start", elf, out], check=True)
    return hashlib.sha256(out.read_bytes()).hexdigest()


def test(args, work):
    report = json.loads(args.report.read_text())
    manifest = json.loads(args.prefix.with_suffix(".json").read_text())
    pinned = {v["symbols"][0]:v["pin"] for v in manifest["required"]}
    binary, source = map(Path, (report["binary"], report["file"]))
    for p, sha in ((source, report["source"]), (binary, report["sha256"]),
                   (args.prefix.with_suffix(".json"), report["task"]["manifest_sha256"])):
        with p.open("rb") as f:
            if hashlib.file_digest(f, "sha256").hexdigest() != sha:
                raise ValueError(f"unrecognized {p}")
    mutations = [
        ("x86", pinned["c:x86"], "RIP", "RSP"),
        ("bytes", pinned["c:ht_startup_mc" if report["theorem"] == "HT_START_TASK_MACHINE"
                         else "c:ht_frame_mc"], "BIT0", "BIT1"),
        ("goal", 0, "RAX", "RBX"),
    ]
    n = manifest["pins"]
    with binary.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        start = data.find(b"HTTASK01")
        if start < 0 or struct.unpack_from("<Q", data, start+8)[0] != n:
            raise ValueError("missing task blob")
        pos = start+16
        bounds = []
        for i in range(n+1):
            size, = struct.unpack_from("<Q", data, pos)
            bounds.append((pos+8, pos+8+2*size))
            pos = bounds[-1][1]
        if hashlib.sha256(data[start:pos]).hexdigest() != report["task"]["task_sha256"]:
            raise ValueError("wrong embedded task")
        for what, pin, old, new in mutations:
            lo, hi = bounds[pin]
            at = data.find(token(old), lo, hi)
            if at < 0 or (at-lo)%2 or len(token(old)) != len(token(new)):
                raise ValueError(f"expected a {what} occurrence of {old}")
            exe = work / f"changed-{what}"
            shutil.copyfile(binary, exe)
            with exe.open("r+b") as out:
                out.seek(at)
                out.write(token(new))
            exe.chmod(0o700)
            if section(exe, work) != report["image"]:
                raise ValueError("checker changed")
            p = subprocess.run([exe, "machine", source], capture_output=True, text=True,
                               env=dict(os.environ, HT_STATS="1"))
            required = re.search(r"^required=(\d+)$", p.stderr, re.M)
            if p.returncode != 100 or p.stdout or not required:
                raise ValueError((what, p.returncode, p.stdout, p.stderr))
            # The machine decrements the remaining count only on a match.
            pending = int(required[1])
            if pending != (n+1-pin if pin else 0):
                raise ValueError(f"unexpected progress for {what}: {p.stderr}")
            print(f"{what} vector {pin} word {(at-lo)//2}, {old} -> {new}, "
                  f"rejected with {pending} pins remaining", flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("report", type=Path)
    cli.add_argument("prefix", type=Path)
    with tempfile.TemporaryDirectory(dir="build") as scratch:
        test(cli.parse_args(), Path(scratch))
