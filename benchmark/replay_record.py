"""Record the evidence left by a clean make prove-checker run on Linux."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def record(log):
    # The outer log identifies the specific work directory even if several
    # builds coexist. Use stat birth, not the last metadata change (ctime).
    root = log.resolve().parents[1]
    build = root / "build"
    text = log.read_text()
    if not text.startswith("python3 scripts/wide.py --checker --compose\n"):
        raise ValueError("expected a checker composition run")
    work = Path(re.search(r"^Wide build (.+)$", text, re.M)[1])
    if work.parent != build or not text.rstrip().endswith("TYPED_CHECKED"):
        raise ValueError("wrong work directory or incomplete run")
    inner, = (work / "build").glob("typed*.log")
    hol = inner.read_text(errors="replace")
    if (re.search(r"(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)", hol, re.M)
            or not re.search(r"^(# *)?TYPED_CHECKED$", hol, re.M)):
        raise ValueError("failed HOL Light audit")
    names = re.findall(r"^val (HT_START_\w*?MACHINE) : thm =", hol, re.M)
    if not {"HT_START_TASK_MACHINE", "HT_START_MACHINE", "HT_START_ARITH_MACHINE",
            "HT_START_MODEL_MACHINE"}.issubset(names):
        raise ValueError("missing call theorems")
    elf = build / "verified-holtrace"
    image = elf.with_suffix(".image")
    if image.read_bytes() != (work / "build/typed-start.image").read_bytes():
        raise ValueError("wrong image")
    with tempfile.TemporaryDirectory() as temp:
        section = Path(temp) / "section"
        subprocess.run(["objcopy", "-O", "binary", "-j", ".ht_start", elf, section], check=True)
        if section.read_bytes() != image.read_bytes():
            raise ValueError("section mismatch")
    git = ["git", "-C", root]
    subprocess.run([*git, "diff", "--exit-code", "HEAD"], check=True)
    files = output(*git, "ls-files", "proof/*.ml").splitlines()
    start, end = map(int, output("stat", "-c", "%W %Y", inner).split())
    if not 0 < start <= end:
        raise ValueError("filesystem did not retain a usable birth timestamp")
    return dict(revision=output(*git, "rev-parse", "HEAD"),
                command="make prove-checker", marker="TYPED_CHECKED",
                observed_bindings=names,
                scope="All tracked proof/*.ml at the replay revision, including other builds",
                files=len(files), lines=sum((root / p).read_bytes().count(b"\n") for p in files),
                time_basis="Approximate wall interval from birth to last write of the HOL log, stat %W %Y",
                birth_utc=datetime.fromtimestamp(start, timezone.utc).isoformat(),
                last_write_utc=datetime.fromtimestamp(end, timezone.utc).isoformat(),
                interval_s=end - start, outer_log_sha256=digest(log), hol_log_sha256=digest(inner),
                elf_sha256=digest(elf), section_bytes=image.stat().st_size, section_sha256=digest(image))


if __name__ == "__main__":
    print(json.dumps(record(Path(sys.argv[1])), indent=2))
