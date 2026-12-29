"""Untrusted producer experiment. Check every retained candidate from scratch."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def transform(path, *args):
    with path.open("wb") as out:
        r = subprocess.run(args, stdout=out, stderr=subprocess.PIPE)
    if r.returncode:
        raise RuntimeError(f"{args[0]} failed: {r.stderr!r}")
    return json.loads(r.stderr)


def check_pruned(src, out, task, name, retained=None):
    tools = Path("build/holtrace-20261122")
    command = [tools/"holtrace-prune", name] if retained is None else ["build/retained", retained, name]
    with src.open("rb") as f, out.open("wb") as dest:
        subprocess.run(command, stdin=f, stdout=dest, check=True)
    return check_native(out, task)


def check_native(out, task):
    tools = Path("build/holtrace-20261122")
    with out.open("rb") as f:
        status = subprocess.run([tools/"holtrace-verify"], stdin=f,
                                capture_output=True, check=True)
    message = (status.stdout + status.stderr).decode().strip()
    verdict = subprocess.check_output(["build/verified-holtrace", "--huge-pages", task, out],
                                      text=True).strip()
    return report_native(out, task, message, verdict)


def report_native(out, task, message, verdict):
    match = re.fullmatch(r"verified (\d+) bytes, (\d+) lines, (\d+) types, (\d+) terms, "
                         r"(\d+) infs, (\d+) thms, (\d+) typedefs", message)
    if not match or int(match[1]) != out.stat().st_size:
        raise RuntimeError(message)
    context = "with 26 declaration checks" if task == "fermat" else "in trace context"
    if verdict != f"accepted {task} statement {context}":
        raise RuntimeError(verdict)
    return dict(sha256=sha(out), reference=message, checker=verdict,
                **dict(zip(("bytes","lines","types","terms","inferences","claims","subsets"),
                           map(int, match.groups()), strict=True)))


def prepare(task, src, tmp):
    slots, reps = tmp/"archive", tmp/"representatives"
    env = dict(os.environ, HT_ARCHIVE=str(slots))
    subprocess.run(["build/archive", "--huge-pages", task, src],
                   stdout=sys.stderr, check=True, env=env)
    stats = json.loads(subprocess.check_output(["build/sequents", src, slots, reps]))
    simple = tmp/"reflexive"
    changes = transform(simple, "build/shorten", src)
    if changes["claims"] != stats["claims"]:
        raise RuntimeError("claim counts differ")
    return simple, reps, stats, changes


def experiment(task, tmp, keep=None):
    if task == "prime":
        src = Path("build/prime.50")
        digest = "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631"
        name = "ONE_OR_PRIME"
    elif task == "fermat":
        src = Path("build/fermat-pruned.50")
        digest = "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36"
        name = "FERMAT_LAST_THEOREM"
    else:
        raise ValueError("use prime or fermat")
    if sha(src) != digest:
        raise RuntimeError("unrecognized trace")
    simple, reps, stats, changes = prepare(task, src, tmp)
    shared = tmp/"shared"
    report = dict(source=digest, image=sha(Path("build/archive.image")),
                  sequents=stats, rewrites=changes)
    report["reflexive"] = check_pruned(simple, tmp/"pruned", task, name)
    for mode, source in [("sharing",src), ("combined",simple)]:
        switch = transform(shared, "build/redirect", source, reps)
        report[mode] = dict(**switch, **check_pruned(shared, tmp/"pruned", task, name))
    if keep is not None:
        # The temporary directory and the destination are siblings under build.
        # Hard linking fails if the destination already exists.
        os.link(tmp/"pruned", keep)
    return report


if __name__ == "__main__":
    if sys.argv[1:] not in (["prime"], ["prime", "--keep"], ["fermat"], ["fermat", "--keep"]):
        raise SystemExit("use (prime | fermat) [--keep]")
    keep = Path(f"build/{sys.argv[1]}-shortened.50") if "--keep" in sys.argv else None
    with tempfile.TemporaryDirectory(dir="build") as directory:
        print(json.dumps(experiment(sys.argv[1], Path(directory), keep), indent=2))
