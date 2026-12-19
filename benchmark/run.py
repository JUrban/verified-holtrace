"""Fresh execs of a single-threaded checker on warm local files, Linux."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import time


def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def run(binary, path, typed, faults=False):
    with open(path, 'rb') as stream:
        start = time.monotonic_ns()
        command = ['build/measure', binary]
        if typed or faults:
            command.append('--latency')
        if typed:
            command.extend(['fermat', path])
        child = subprocess.run(command, stdin=stream, capture_output=True)
        verdict = child.stdout.decode().strip()
        accepted = (verdict == "accepted fermat statement with 26 declaration checks"
                    if typed else verdict.startswith("verified "))
        if child.returncode or not accepted:
            raise RuntimeError((child.returncode, verdict, child.stderr))
        elapsed = (time.monotonic_ns() - start) / 1e9
        user, system, rss = child.stderr.split()[-3:]
        result = dict(wall_s=elapsed, user_s=float(user), sys_s=float(system), rss_kib=int(rss))
        if typed or faults:
            result["minor_faults"] = int(child.stderr.split()[-4])
        return verdict, result


def bench(binary, path, typed):
    sha = digest(path)  # warm the file before timing
    records = []
    for i in range(5):
        records.append(run(binary, path, typed))
        if typed:
            print(path, i+1, records[-1], file=sys.stderr, flush=True)
    verdict, = {v for v, _ in records}
    results = [r for _, r in records]
    wall = [r["wall_s"] for r in results]
    return dict(file=path, size=Path(path).stat().st_size, sha256=sha, verdict=verdict,
                samples=results, median_s=statistics.median(wall),
                range_s=[min(wall), max(wall)])


def machine():
    cpu = int(os.environ.get("CPU", min(os.sched_getaffinity(0))))
    os.sched_setaffinity(0, {cpu})
    proc = Path('/proc/cpuinfo').read_text()
    return dict(cpu=cpu, model=re.search(r'model name\s*: (.*)', proc)[1],
                cores=len(set(re.findall(r'physical id\s*: (\d+).*?core id\s*: (\d+)', proc, re.S))),
                threads=proc.count('processor\t'), memory=Path('/proc/meminfo').read_text().splitlines()[0],
                os=platform.platform(), gcc=subprocess.check_output(['gcc', '--version'], text=True).splitlines()[0])


if __name__ == "__main__":
    typed = sys.argv[1] == "--typed"
    if typed:
        del sys.argv[1]
    binary = sys.argv[1]
    print(json.dumps(dict(**machine(), binary=binary, sha256=digest(binary),
                          inputs=[bench(binary, path, typed) for path in sys.argv[2:]]), indent=2))
