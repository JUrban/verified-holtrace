#!/usr/bin/env python3
"""Build a separate typed driver with a 28-bit maximum table width.

Only dictionary array sizes, the low-bit mask and its encoding change
in HOL. Keep the 24-bit build and all instruction lengths intact.
"""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile


def once(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"{path}: expected exactly one instance of {old}")
    path.write_text(text.replace(old, new))


def specialize(root):
    once(root/"src/bind.S", "and $0xffffff,%eax", "and $0xfffffff,%eax")
    once(root/"src/bind.S", "2^24 initialized chain heads", "2^28 initialized chain heads")
    once(root/"src/bind.S", "32..55 of the product are masked by the low 24",
         "32..59 of the product are masked by the low 28")
    once(root/"Makefile", "-DHT_TYPED_DRIVER -o $@ src/typed_launch.c",
         "-DHT_TYPED_DRIVER -DHT_WIDE -o $@ src/typed_launch.c")
    once(root/"Makefile", "-DHT_TYPED_DRIVER -DHT_SAMPLE", "-DHT_TYPED_DRIVER -DHT_WIDE -DHT_SAMPLE")
    once(root/"Makefile", "-DHT_TYPED_DRIVER -DHT_MULTI", "-DHT_TYPED_DRIVER -DHT_WIDE -DHT_MULTI")
    # Keep other proof targets' launchers compatible with the new region size.
    once(root/"src/unary_launch.c", "allocate(1u<<24,sizeof(uint64_t))",
         "allocate(1u<<28,sizeof(uint64_t))")
    once(root/"src/unary_launch.c", "(mask-n)&0xffffffu", "(mask-n)&0xfffffffu")
    once(root/"proof/bind.ml", "0x25;0xff;0xff;0xff;0x00;", "0x25;0xff;0xff;0xff;0x0f;")
    for path in (root/"proof").glob("*.ml"):
        src = out = path.read_text()
        if path.name in ("bind.ml", "hash_mask.ml"):
            out = out.replace("16777215", "268435455")
        if path.name == "hash_mask.ml":
            out = out.replace("2 EXP 40 * 2 EXP 24", "2 EXP 36 * 2 EXP 24")
            out = out.replace("MIN 64 24 = 24", "MIN 64 28 = 28").replace("b <= 24", "b <= 28")
        # No changes to visit budgets or other 24-bit quantities.
        for line in src.splitlines():
            if "2 EXP 24" in line and path.name != "hash_mask.ml":
                if path.name == "startup_preserve.ml" and re.search(r"[id] < 2 EXP 24", line):
                    continue  # type head bounds, with and without the seeded bucket
                if not re.search(r"heads|tbl|ht_dict|ht_hash|8\s*\*", line):
                    raise ValueError(f"unclassified bound in {path}: {line}")
        out = re.sub(r"2 EXP 24\b", "2 EXP 28", out)
        if src != out:
            path.write_text(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prove", action="store_true")
    mode.add_argument("--compose", action="store_true")
    mode.add_argument("--profile", action="store_true")
    mode.add_argument("--filter", action="store_true")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--mask", action="store_true", help="use direct projection in the compact tree")
    parser.add_argument("--near", action="store_true", help="group term keys by their larger child")
    mode.add_argument("--thp", action="store_true", help="ask Linux for huge pages in the launcher")
    mode.add_argument("--multi", action="store_true")
    args = parser.parse_args()
    if args.near and not args.mask:
        parser.error("--near requires --mask")
    if args.mask and not args.compact:
        parser.error("--mask requires --compact")
    if args.compact and (args.filter or (args.profile and not args.near) or args.multi or args.prove):
        parser.error("--compact supports standalone build or --compose")
    base = Path(__file__).resolve().parents[1]
    build = base/"build"
    build.mkdir(exist_ok=True)
    root = Path(tempfile.mkdtemp(prefix="wide28-", dir=build))
    print(f"Wide build {root}", flush=True)
    shutil.copy(base/"Makefile", root)
    for name in ("src", "tests", "proof", "scripts", "benchmark"):
        shutil.copytree(base/name, root/name)
    specialize(root)
    if args.compact:
        import compact
        compact.specialize(root)
        if args.mask:
            import project_mask
            project_mask.specialize(root)
            if args.near:
                import neighbor
                neighbor.machine(root)
                neighbor.proof(root)
    if args.thp:
        once(root/"Makefile", "-DHT_WIDE -o $@ src/typed_launch.c",
             "-DHT_WIDE -DHT_THP -o $@ src/typed_launch.c")
    out = root/"build"
    out.mkdir()
    subprocess.run(["make", "-j2", "build/typed", "audit"], cwd=root, check=True)
    if args.filter:
        subprocess.run(["make", "build/try-filter"], cwd=root, check=True)
        for suffix in ("", ".bin", ".classes"):
            shutil.copy(out/("try-filter"+suffix), out/("typed"+suffix))
        if (build/"fermat-pruned.50").exists():
            (out/"fermat-pruned.50").symlink_to(build/"fermat-pruned.50")
            subprocess.run(["python3", "tests/anchors.py"], cwd=root, check=True)
    if (build/"prime.50").exists():
        (out/"prime.50").symlink_to(build/"prime.50")
        subprocess.run(["make", "test-typed"], cwd=root, check=True)
    else:
        subprocess.run(["python3", "tests/typed.py"], cwd=root, check=True)
    if args.multi:
        subprocess.run(["make", "build/typed-multi"], cwd=root, check=True)
        for suffix in ("", ".bin"):
            shutil.copy(out/("typed-multi"+suffix), build/("typed-multi"+suffix))
        return
    if args.profile and not args.near:
        subprocess.run(["make", "build/typed-profile"], cwd=root, check=True)
        with (build/"typed-wide-profile.json").open("w") as log:
            subprocess.run(["python3", "benchmark/typed-profile.py",
                            build/"fermat-pruned.50", "full"], cwd=root, stdout=log, check=True)
        return
    target = "typed-filter" if args.filter else "typed-wide"
    if args.compact:
        target = "typed-mask" if args.mask else "typed-compact"
        binder = (out/"bindcode.bin").read_bytes()
        core = (out/"typed.bin").read_bytes()
        count = 17 if args.mask else 18
        if args.near:
            target = "typed-near"
            count = 14
            pair = (out/"near.bin").read_bytes()
            if len(pair) != 115 or core.count(pair) != 3:
                raise ValueError("unexpected linked locality binder count")
        if len(binder) != 77 or core.count(binder) != count:
            raise ValueError("unexpected linked compact binder count")
    if args.thp:
        target += "-thp"
    for suffix in ("", ".bin", ".classes"):
        shutil.copy(out/("typed"+suffix), build/(target+suffix))
    if args.mask or (args.compact and args.compose):
        shutil.copy(out/"typed.bin", out/"typed-compact.bin")
        subprocess.run(["make", "link-start", "build/mask_project.bin", "build/near.o"], cwd=root, check=True)
        starter = target+"-start" if args.mask else "typed-start"
        for suffix in ("", ".bin", ".image"):
            shutil.copy(out/("typed-start"+suffix), build/(starter+suffix))
        if args.near:
            subprocess.run(["make", "link-start-base"], cwd=root, check=True)
            for suffix in ("", ".image"):
                shutil.copy(out/("typed-start-base"+suffix), build/("typed-near-base"+suffix))
            shutil.copy(out/"typed.bin", build/"typed-near-base.bin")
            if args.profile:
                subprocess.run(["make", "link-near-profile"], cwd=root, check=True)
                name = "typed-near-profile"
                size = os.environ.get("PROFILE_MIB", "full")
                if size != "full":
                    size = str(int(size))
                    name += "-"+size
                with (build/(name+".json")).open("w") as log:
                    subprocess.run(["python3", "benchmark/typed-profile.py",
                                    build/"fermat-pruned.50", size, "--near"], cwd=root,
                                   stdout=log, check=True)
                return
    if args.prove or args.compose:
        for directory in ("local", "hol-light", "holtrace-20261122"):
            (out/directory).symlink_to(build/directory)
        subprocess.run(["cp", "-R", "--reflink=auto", build/"s2n-bignum", out], check=True)
        if args.compose:
            subprocess.run(["make", "-j2", "check"], cwd=root, check=True)
            subprocess.run(["scripts/prove.sh", "typed"], cwd=root, check=True)
        else:
            subprocess.run(["make", "-j2", "prove-outer"], cwd=root, check=True)


if __name__ == "__main__":
    main()
