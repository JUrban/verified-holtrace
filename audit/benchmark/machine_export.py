"""Summarize fresh producer logs, image comparison, C check and pruning."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from run import digest
from machine_proof import RELEASE, DEEP, REFERENCE


def require(test, message):
    if not test:
        raise ValueError(message)


def timing(path):
    t = path.read_text()
    require("Exit status: 0" in t, str(path))
    elapsed = re.search(r"Elapsed .*?: ([\d.:]+)\n",t)[1].split(":")
    wall = sum(float(x)*60**i for i,x in enumerate(reversed(elapsed)))
    return dict(wall_s=round(wall,2), user_s=float(re.search(r"User time \(seconds\): ([\d.]+)",t)[1]),
                sys_s=float(re.search(r"System time \(seconds\): ([\d.]+)",t)[1]),
                rss_kib=int(re.search(r"Maximum resident set size \(kbytes\): (\d+)",t)[1]))


def session(directory, mode, image):
    log = (directory/f"{mode}.log").read_bytes()
    require(re.search(rb"^(?:# *)?MACHINE_CHECKED$",log,re.M) and
            re.search(rb"^val HT_START_TASK_MACHINE : thm =",log,re.M) and not
            re.search(rb"^(?:# *)?(?:Error|Exception)(?::| in)|Parse error|Unbound (value|module)",log,re.M),
            f"incomplete {mode} log")
    header = (directory/f"{mode}.make").read_text().splitlines()[0]
    tree = Path(header.removeprefix("Wide build "))
    require(digest(tree/"build/verified-holtrace.image") == digest(tree/"build/typed-start.image")
            == image, "wrong proof image")
    require(digest(tree/"hol/fusion.ml") == digest("build/hol-light/fusion.ml"), "modified kernel")
    h = hashlib.sha256()
    files = sorted((*tree.glob("proof/*.ml"), *tree.glob("build/outer-proof/*.ml")))
    for path in files:
        h.update(f"{digest(path)}  {path.relative_to(tree)}\n".encode())
    return dict(**timing(directory/f"{mode}.time"), marker="MACHINE_CHECKED",
                ml_files=len(files), ml_list_sha256=h.hexdigest(),
                theorem_source_sha256=digest(tree/"proof/self_entry.ml"),
                log_sha256=hashlib.sha256(log).hexdigest())


def collect(src, sig, image):
    report = json.loads((src/"check.json").read_text())
    for name in ("machine.task", "machine.json", "machine.goal"):
        require(digest(src/name) == digest(sig/name), f"mismatch {name}")
    signature = session(sig, "signature", image)
    export = session(src, "trace", image)
    require(export["ml_list_sha256"] == signature["ml_list_sha256"], "proof trees differ")
    raw = json.loads((src/"raw.depth").read_text())
    c = (src/"raw.c").read_text().strip()
    require(c.startswith(f"verified {raw['bytes']} bytes, ") and f"{raw['claims']} thms," in c,
            "inconsistent C verdict")
    root = last_record(src/"machine.50").splitlines()[-1].decode("ascii")
    require(root in ("/#HT_START_TASK_MACHINE","/!HT_START_TASK_MACHINE"), "wrong root")
    wall, faults, user, system, rss = (src/"raw.time").read_text().split()
    sha = digest(src/"machine-pruned.50")
    require(sha == report["source"] and digest(REFERENCE) == report["reference_sha256"], "file mismatch")
    entry = re.search(r"^ENTRY_CHECKED .*$",(src/"entry.log").read_text(), re.M)[0]
    controls = (src/"control.log").read_text().splitlines()
    require(len(controls)==3 and all("rejected" in v for v in controls), "incomplete controls")
    return dict(theorem=report["theorem"], theorem_image=image, checking_image=report["image"],
                task=report["task"]["task_sha256"], signature=signature, export=export, raw=raw,
                raw_root=root, raw_sha256=digest(src/"machine.50"), reference_sha256=digest(REFERENCE),
                reference=dict(verdict=c, wall_s=float(wall), minor_faults=int(faults),
                               user_s=float(user), sys_s=float(system), rss_kib=int(rss)),
                prune=timing(src/"prune.time"), pruned_sha256=sha, entry=entry, controls=controls,
                hol_light=subprocess.check_output(["git","-C","build/hol-light","rev-parse","HEAD"],text=True).strip(),
                s2n_bignum=subprocess.check_output(["git","-C","build/s2n-bignum","rev-parse","HEAD"],text=True).strip())


def last_record(path):
    with path.open("rb") as f:
        f.seek(-64, 2)
        return f.read()


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--deep", action="store_true")
    cli.add_argument("--signature", type=Path, default=Path("build/self"))
    cli.add_argument("--repeat", type=Path, help="directory with the second clean export")
    args = cli.parse_args()
    base = Path("build/self")
    result = collect(base, args.signature, DEEP if args.deep else RELEASE)
    if args.repeat:
        again = session(args.repeat, "trace", result["theorem_image"])
        require(again["ml_list_sha256"] == result["export"]["ml_list_sha256"], "different proof tree")
        repeated = {file: digest(args.repeat/file)
                    for file in ("machine.50", "machine-pruned.50", "machine.task", "machine.goal", "machine.json")}
        require(all(sha == digest(base/file) for file, sha in repeated.items()), "repeat differs")
        with subprocess.Popen(["zstd", "-q", "-12", "-T1", "-c", args.repeat/"machine-pruned.50"],
                              stdout=subprocess.PIPE) as zstd:
            compressed = hashlib.file_digest(zstd.stdout, "sha256").hexdigest()
            require(zstd.wait() == 0, "compression failed")
        release = "machine-deep" if args.deep else "machine"
        sums = {name:sha for sha,name in (s.split() for s in Path("benchmark/self/SHA256SUMS").read_text().splitlines())}
        require(compressed == sums[release+"-pruned.50.zst"], "repeat differs from published asset")
        repeated["machine-pruned.50.zst"] = compressed
        repo = ["git", "-C", str(args.repeat)]
        revision = subprocess.check_output(repo+["rev-parse","HEAD"], text=True).strip()
        require(not subprocess.check_output(repo+["status","--porcelain","--untracked-files=no"]),
                "modified checkout for repeated export")
        result["repeat"] = dict(**again, revision=revision, files=repeated)
    print(json.dumps(result, indent=2))
