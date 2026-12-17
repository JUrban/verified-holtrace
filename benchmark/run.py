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
import tempfile
import time


def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def run(binary, path):
    with open(path, 'rb') as stream, tempfile.TemporaryFile() as output:
        start = time.monotonic_ns()
        child = subprocess.Popen([binary], stdin=stream, stdout=output,
                                 stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        verdict = output.read().decode().strip()
        if child.returncode or not verdict.startswith("verified "):
            raise RuntimeError((child.returncode, verdict))
        elapsed = (time.monotonic_ns() - start) / 1e9
        return verdict, dict(wall_s=elapsed, user_s=usage.ru_utime,
                             sys_s=usage.ru_stime, rss_kib=usage.ru_maxrss)


def bench(binary, path):
    sha = digest(path)  # warm the file before timing
    records = [run(binary, path) for _ in range(5)]
    verdict, = {v for v, _ in records}
    results = [r for _, r in records]
    wall = [r["wall_s"] for r in results]
    return dict(file=path, size=Path(path).stat().st_size, sha256=sha, verdict=verdict,
                samples=results, median_s=statistics.median(wall),
                range_s=[min(wall), max(wall)])


cpu = int(os.environ.get("CPU", min(os.sched_getaffinity(0))))
os.sched_setaffinity(0, [cpu])
proc = Path('/proc/cpuinfo').read_text()
binary = sys.argv[1]
print(json.dumps(dict(
    cpu=cpu, model=re.search(r'model name\s*: (.*)', proc)[1],
    cores=len(set(re.findall(r'physical id\s*: (\d+).*?core id\s*: (\d+)', proc, re.S))),
    threads=proc.count('processor\t'), memory=Path('/proc/meminfo').read_text().splitlines()[0],
    os=platform.platform(), gcc=subprocess.check_output(['gcc', '--version'], text=True).splitlines()[0],
    binary=binary, sha256=digest(binary),
    inputs=[bench(binary, path) for path in sys.argv[2:]]), indent=2))
