#!/usr/bin/env python3
"""Rotate the fixed task, two requests with saved hints, and automatic search."""
import hashlib
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
os.chdir(root)
cpu, = os.sched_getaffinity(0)  # pin the parent once with taskset -c N
proof = 'build/fermat-sparse.50'
goals = 'tests/fermat-goals.50'
fixed = 'build/verified-holtrace'
reader = 'build/holtrace-goals'


def describe(path):
    with open(path, 'rb') as f:
        return dict(bytes=os.fstat(f.fileno()).st_size,
                    sha256=hashlib.file_digest(f, 'sha256').hexdigest())


def measure(command):
    with tempfile.TemporaryFile() as output:
        start = time.monotonic()
        p = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(p.pid, 0)
        elapsed = time.monotonic() - start
        p.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        msg = output.read().decode().strip()
    expected = ('accepted fermat statement with 26 declaration checks'
                if command[0] == fixed else 'accepted 2 requests')
    if p.returncode or msg != expected:
        raise RuntimeError((command, p.returncode, msg))
    print(command[0], command[1], round(elapsed, 2), usage.ru_maxrss,
          file=sys.stderr, flush=True)
    return dict(seconds=round(elapsed, 4), user=usage.ru_utime, system=usage.ru_stime,
                rss_kib=usage.ru_maxrss, major=usage.ru_majflt, minor=usage.ru_minflt,
                output=msg)


def rotate(request, hints, flags):
    commands = {
        'fixed': [fixed, *flags, 'fermat', proof],
        'hints': [reader, *flags, '--expect', '2', '--hints', hints, request, proof],
        'search': [reader, *flags, '--expect', '2', request, proof],
    }
    names = list(commands)
    runs = []
    for i in range(len(names)):
        runs.append({k: measure(commands[k]) for k in names[i:]+names[:i]})
    medians = {k: statistics.median(r[k]['seconds'] for r in runs) for k in names}
    return dict(commands=commands, runs=runs, median_seconds=medians)


paths = [proof, goals, fixed, fixed+'.image', reader]
files = {p: describe(p) for p in paths}
if files[proof]['sha256'] != 'edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac':
    raise ValueError('expected the published proof')
with tempfile.TemporaryDirectory(dir='build') as d:
    request, hints = d+'/two.50', d+'/answers'
    Path(request).write_bytes(Path(goals).read_bytes() + b'b0bool\nc!T\nX!\nt!\n')
    # One untimed warmup produces the exact proposal used in the timed calls.
    command = [reader, '--expect', '2', '--save-hints', hints, request, proof]
    subprocess.run(command, check=True, stdout=sys.stderr)
    data = Path(hints).read_bytes()
    size, = struct.unpack_from('<Q', data, 16)
    appendix = data[-size:]
    numbers = [int(x[1:], 32)+1 for x in appendix.splitlines() if x.startswith(b'S')]
    if numbers != [52629112, 20]:
        raise ValueError(numbers)
    result = dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                  cpu=cpu, uname=os.uname().release, files=files,
                  system=next(s.split(': ', 1)[1] for s in Path('/proc/cpuinfo').read_text().splitlines()
                              if s.startswith('model name')),
                  conditions='Warm proof. Other jobs shared the host. Page advice does not guarantee coverage.',
                  warmup=command, request=describe(request), hints=describe(hints),
                  appendix=dict(bytes=size, sha256=hashlib.sha256(appendix).hexdigest(),
                                claims_one_based=numbers))
    for label, flags in [('ordinary', []), ('madv_hugepage', ['--huge-pages'])]:
        print(label, file=sys.stderr, flush=True)
        result[label] = rotate(request, hints, flags)
    print(json.dumps(result, indent=2).replace(d+'/', 'build/'))
