"""Exercise the Linux launcher's sparse tables without a large download."""
from pathlib import Path
import os
import re
import resource
import subprocess
import tempfile


def run(binary, proof, options):
    # A missing final newline makes the hint scan reject immediately
    # after allocation. No table pages need to be populated for this test.
    command = [binary, *options, "fermat", proof]
    trace = subprocess.run(["strace", "-qq", "-e", "trace=mmap,madvise", *command],
                           text=True, capture_output=True)
    if trace.returncode != 100 or trace.stdout:
        raise ValueError(trace)
    tables = []
    for line in trace.stderr.splitlines():
        match = re.match(r"mmap\(NULL, (\d+), PROT_READ\|PROT_WRITE, (.*), -1, 0\) = (0x[0-9a-f]+)", line)
        if match and int(match[1]) >= 128 << 20:
            if set(match[2].split("|")) != {"MAP_PRIVATE", "MAP_ANONYMOUS", "MAP_NORESERVE"}:
                raise ValueError(line)
            tables.append((match[3], match[1]))
    advice = re.findall(r"madvise\((0x[0-9a-f]+), (\d+), MADV_HUGEPAGE\)\s+= 0", trace.stderr)
    if not any(int(n) > 7 << 30 for _, n in tables) or advice != (tables if options else []):
        raise ValueError(trace.stderr)

    # RLIMIT_AS limits virtual space even with MAP_NORESERVE. Make sure
    # both input and table failures identify the request and fail closed.
    for limit, kind in [(256 << 20, "input"), (7 << 30, "checker tables")]:
        def restrict():
            resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

        p = subprocess.run(command, preexec_fn=restrict, env=dict(os.environ, LC_ALL="C"),
                           capture_output=True, text=True)
        error = re.fullmatch(rf"holtrace: mmap for {kind} failed for (\d+) bytes: Cannot allocate memory\n", p.stderr)
        if p.returncode != 111 or p.stdout or not error:
            raise ValueError(p)
        expected = proof.stat().st_size if kind == "input" else max(int(n) for _, n in tables)
        if int(error[1]) != expected:
            raise ValueError(p.stderr)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir="build") as directory:
        proof = Path(directory) / "missing-newline.50"
        with proof.open("wb") as stream:
            stream.truncate(482_293_734)  # size of the published release proof
        for options in ([], ["--huge-pages"]):
            run("build/verified-holtrace", proof, options)
    print("PASS: sparse tables, optional page advice and setup diagnostics")
