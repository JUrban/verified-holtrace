"""Cross the former adapter ceiling and check for a truncated suffix."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

BINARY = "build/eight-large"
SEGMENT = 900_601_949
LIMIT = 1 << 30
BETA = b"accepted |- (\\p:bool. p) p = p\n"


def make_input(f, size):
    header, body = Path("tests/eight.50").read_bytes().split(b"\n", 1)
    header += b"\n"
    pad = size - len(header) - len(body)
    # Unused type slots preserve all relative references within the fixture.
    types = b"b0bool\n"
    variable = b"aX\n"
    extra = next(i for i in range(len(types)) if (pad - len(variable)*i) % len(types) == 0)
    count = (pad - len(variable)*extra) // len(types)
    f.write(header)
    chunk = types * 65536
    for _ in range(count // 65536):
        f.write(chunk)
    f.write(types * (count % 65536) + variable * extra + body)
    assert f.tell() == size


def trial(f, expected, measure):
    f.seek(0)
    args = [BINARY]
    if measure:
        args = ["taskset", "-c", os.environ["CPU"], "build/measure"] + args
    p = subprocess.run(args, stdin=f, capture_output=True, timeout=180)
    assert (p.returncode, p.stdout) == (expected, BETA if expected == 0 else b""), p
    if measure:
        user, system, rss = p.stderr.split()
        return dict(status=expected, user_s=float(user), system_s=float(system), rss_kib=int(rss))
    assert not p.stderr


def main():
    measure = sys.argv[1:] == ["--segment"]
    size = SEGMENT if measure else (1 << 24) + 1
    with tempfile.TemporaryFile(dir="build") as f:
        make_input(f, size)
        if measure:
            f.seek(0)
            digest = hashlib.file_digest(f, "sha256").hexdigest()
        good = trial(f, 0, measure)
        f.seek(size - 2)
        f.write(b"@")  # change only the conclusion slot of the last claim
        bad = trial(f, 100, measure)
        if measure:
            f.truncate(LIMIT + 1)
            over = trial(f, 111, True)
            print(json.dumps(dict(bytes=size, input_sha256=digest, cpu=int(os.environ["CPU"]),
                                  binary_sha256=hashlib.sha256(Path(BINARY).read_bytes()).hexdigest(),
                                  good=good, bad=bad, oversized=over), indent=2))
        else:
            print("PASS: large adapter checks the final claim beyond 16 MiB")


if __name__ == "__main__":
    main()
