"""Locate the rejection of the release certificate by the 48 KiB checker."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


def require(ok, message):
    if not ok:
        raise ValueError(message)


def test(work):
    data = json.loads(Path("benchmark/machine-export.json").read_text())
    manifest = json.loads(Path("benchmark/self/machine.json").read_text())
    proof = Path("build/self/machine-pruned.50")
    task = Path("build/self/machine.task")
    binary = work/"check-machine"
    for path, digest in [(proof, data["pruned_sha256"]), (task, data["task"])]:
        with path.open("rb") as f:
            require(hashlib.file_digest(f, "sha256").hexdigest() == digest, f"unexpected {path}")
    subprocess.run(["make", "-s", "build/seal.o", "link-machine-task",
                    f"MACHINE_DIR={work}", f"MACHINE_TASK={task}",
                    "MACHINE_CHECKER=build/verified-holtrace"], check=True)
    image = binary.with_suffix(".image").read_bytes()
    require(hashlib.sha256(image).hexdigest() == data["theorem_image"], "wrong checker")
    code = binary.with_suffix(".bin").read_bytes()
    subprocess.run(["objcopy", "-O", "binary", "-j", ".text", "build/seal.o", work/"seal.bin"], check=True)
    seal = (work/"seal.bin").read_bytes()
    require(code.count(seal) == 2 and seal[0x198:0x19b] == bytes.fromhex("31 c0 c3"), "unexpected ht_seal")
    # Break only at the failure return. Stopping at each compare is expensive.
    offset = code.index(seal)+0x198
    p = subprocess.run(["gdb", "-nx", "-batch", binary, "-ex", f"break *(ht_inference+{offset})",
                        "-ex", f"run machine {proof}",
                        "-ex", r'printf "SEAL %lu %lu %lu %lu\n", $r14, $r9, $rbp, $rcx',
                        "-ex", "continue", "-ex", r'printf "EXIT %d\n", $_exitcode'],
                       env=dict(os.environ, HT_STATS="1", LC_ALL="C"), check=True, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    regs = re.findall(r"^SEAL (\d+) (\d+) (\d+) (\d+)$", p.stdout, re.M)
    require(len(regs) == 1 and "EXIT 100\n" in p.stdout, p.stdout)
    pending, mode, budget, types = map(int, regs[0])
    require(pending == 3072 and budget > 0 and types < 3072, "unexpected rejection")
    left = int(re.search(r"^required=(\d+)$", p.stdout, re.M)[1])
    pin = manifest["required"][manifest["pins"]-left]
    require(pin["symbols"] == ["c:ht_dispatch_mc"], "unexpected declaration")
    return dict(image=data["theorem_image"], source=data["pruned_sha256"], task=data["task"],
                exit_code=100, offset_from_ht_inference=offset, seal_offset=0x198,
                pending_r14=pending, mode_r9=mode, budget_rbp=budget, types_rcx=types,
                remaining=left, pin=pin["pin"], symbol=pin["symbols"][0])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(test(Path(directory)), indent=2))
