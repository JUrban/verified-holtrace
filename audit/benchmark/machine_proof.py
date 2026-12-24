"""Check a pinned machine theorem with C and a proved .ht_start."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from run import check_reference, digest, machine

RELEASE = "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f"
DEEP = "f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99"
REFERENCE = "build/holtrace-20261122/holtrace-verify"


def image(elf):
    with tempfile.TemporaryDirectory() as tmp:
        section = Path(tmp)/"code"
        subprocess.run(["objcopy", "-O", "binary", "-j", ".ht_start", elf, section], check=True)
        return digest(section)


def task_info(prefix, framer):
    meta = prefix.with_suffix(".json")
    task = prefix.with_suffix(".task")
    data = json.loads(meta.read_text())
    rows = data["required"]
    if digest(task) != data["task_sha256"] or digest(prefix.with_suffix(".goal")) != data["goal_sha256"]:
        raise ValueError("unexpected task or conclusion")
    live = set(data["roots"])
    for i, row in reversed(list(enumerate(rows, 1))):
        if i not in live or row["pin"] != i or any(not 0 < j < i for j in row["uses"]):
            raise ValueError("unreachable pin or invalid dependency")
        live.update(row["uses"])
    symbols = {k for row in rows for k in row["symbols"]}
    required = {"c:"+s for s in ("read", "write", "x86", "decode", "eventually")}
    required.update({"c:ht_frame_mc", "c:ensures"} if framer else
                    {"c:hoare", "c:ht_start_entry", "c:ht_start_layout", "c:ht_task_check",
                     "c:ht_task_result", "c:ht_translate", "c:ht_startup_mc", "c:ht_typed_program"})
    if required - symbols:
        raise ValueError(f"missing pins {required-symbols}")
    with task.open("rb") as f:
        tag, n = struct.unpack("<8sQ", f.read(16))
        if tag != b"HTTASK01" or data["pins"] != n or live != set(range(1, n+1)):
            raise ValueError("unexpected pin set")
        for r in [data, *rows]:
            size, = struct.unpack("<Q", f.read(8))
            vec = f.read(2*size)
            if (size != r.get("words", data["goal_words"]) or len(vec) != 2*size or
                    hashlib.sha256(vec).hexdigest() != r["vector_sha256"]):
                raise ValueError("unexpected goal or pin encoding")
        if f.read(1):
            raise ValueError("trailing bytes in task")
    subsets = sum(r["symbols"][0].startswith("t:") for r in rows)
    return dict(pins=n, constants=n-subsets, subsets=subsets, declarations=data["declarations"],
                by_origin=Counter(r["source"].split("/")[0] for r in rows),
                manifest_sha256=digest(meta), task_sha256=data["task_sha256"], bytes=task.stat().st_size,
                goal_sha256=data["goal_sha256"], goal_words=data["goal_words"])


def measure(program, source, *args):
    with source.open("rb") as f:
        p = subprocess.run(["build/measure", program, "--latency", *args], stdin=f,
                           capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError((p.returncode, p.stdout, p.stderr))
    wall, faults, user, system, rss = p.stderr.split()
    print(p.stdout.strip(), file=sys.stderr, flush=True)
    return dict(verdict=p.stdout.strip(), wall_s=float(wall), minor_faults=int(faults),
                user_s=float(user), sys_s=float(system), rss_kib=int(rss))


def check(source, theorem, binary, prefix, framer, deep):
    host = machine()
    with source.open("rb") as f:
        end = f"/!{theorem}\n".encode()
        f.seek(-len(end), 2)
        if f.read() != end:
            raise ValueError("missing final theorem")
    task = task_info(prefix, framer)
    code = image(binary)
    if code != (DEEP if deep else RELEASE):
        raise ValueError(f"unexpected .ht_start {code}")
    result = dict(**host, theorem=theorem, file=str(source), source=digest(source),
                  depth=json.loads(subprocess.check_output(["build/depth", source])),
                  task=task, binary=str(binary), sha256=digest(binary), image=code,
                  reference_sha256=digest(REFERENCE), reference_image=check_reference(REFERENCE, "original"))
    result["reference"] = ref = measure(REFERENCE, source)
    match = re.fullmatch(r"verified (\d+) bytes, (\d+) lines, (\d+) types, (\d+) terms, "
                         r"(\d+) infs, (\d+) thms, (\d+) typedefs", ref["verdict"])
    size, lines, types, terms, infs, claims, subsets = map(int, match.groups())
    if (size, terms, claims) != tuple(result["depth"][k] for k in ("bytes", "terms", "claims")):
        raise ValueError("inconsistent C counts")
    result["counts"] = dict(lines=lines, types=types, terms=terms, inferences=infs,
                            claims=claims, subsets=subsets)
    result["checker"] = typed = measure(binary, source, "machine", source)
    if typed["verdict"] != f"accepted machine statement with {task['pins']} declaration checks":
        raise ValueError("unexpected x86 result")
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--framer", action="store_true")
    cli.add_argument("--deep", action="store_true")
    args = cli.parse_args()
    base = Path("build/self")
    if args.framer:
        base /= "test-framer"
        paths = (base/"pinned.50", "HT_FRAME_SUBROUTINE", base/"std/check-machine", base/"task")
    else:
        paths = (base/"machine-pruned.50", "HT_START_TASK_MACHINE", base/"check-machine", base/"machine")
    print(json.dumps(check(*paths, args.framer, args.deep), indent=2))
