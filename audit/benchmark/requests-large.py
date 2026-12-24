#!/usr/bin/env python3
"""Compare the two byte-list paths with the published task on one core."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

root = Path(__file__).resolve().parents[1]
os.chdir(root)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--no-advice', action='store_true', help='omit --huge-pages on every call')
parser.add_argument('--bernstein', action='store_true', help='also time the public build/flt.50 file')
args = parser.parse_args()
flags = [] if args.no_advice else ['--huge-pages']
cpu, = os.sched_getaffinity(0)  # use taskset -c N
goals = 'tests/fermat-goals.50'
sparse = 'build/fermat-sparse.50'
pruned = 'build/fermat-pruned.50'
executables = ['build/verified-holtrace', 'build/requests-stream', 'build/requests-large']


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
    if p.returncode or (command[0] != executables[0] and msg != 'accepted 1 requests'):
        raise RuntimeError((command, p.returncode, msg))
    print(command[0], command[-1], round(elapsed, 2), usage.ru_maxrss, file=sys.stderr, flush=True)
    return dict(seconds=round(elapsed, 4), user=usage.ru_utime, system=usage.ru_stime,
                rss_kib=usage.ru_maxrss, major=usage.ru_majflt, minor=usage.ru_minflt,
                output=msg, exit=p.returncode)


def series(path, orders, hints):
    # The digest also reads the entire input once before timing.
    meta = describe(path)
    commands = [
        [executables[0], *flags, 'fermat', path],
        [executables[1], *flags, '--hints', hints, goals, path],
        [executables[2], *flags, goals, path],
    ]
    rows = []
    for order in orders:
        rows.append({j: measure(commands[j]) for j in order})
    stats = {}
    for j in sorted(rows[0]):
        stats[j] = dict(seconds=statistics.median(r[j]['seconds'] for r in rows),
                        ratio=round(statistics.median(r[j]['seconds']/r[0]['seconds'] for r in rows), 4))
    return dict(input=meta, commands={j: commands[j] for j in stats}, runs=rows, medians=stats)


with tempfile.TemporaryDirectory(dir='build') as d:
    hint = d + '/sparse.task'
    propose = ['build/holtrace-task', 'propose', sparse, '-o', hint]
    result = dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                  cpu=cpu, uname=list(os.uname())[2:],
                  system=next(s.split(':', 1)[1].strip()
                              for s in Path('/proc/cpuinfo').read_text().splitlines()
                              if s.startswith('model name')),
                  policy=('No huge page advice.' if args.no_advice else 'MADV_HUGEPAGE requested throughout.') +
                         ' Coverage not assumed. Other jobs may share the host.',
                  files={f: describe(f) for f in [goals, 'build/verified-holtrace.image', *executables]},
                  proposal=subprocess.check_output(propose, text=True).strip(),
                  proposal_command=propose, hints=describe(hint))
    if Path(hint).read_bytes() != Path('build/fermat.hints').read_bytes():
        raise RuntimeError('proof proposal differs from the published comparison data')
    result[sparse] = series(sparse, [(0, 1, 2), (1, 2, 0), (2, 0, 1)], hint)
    result[pruned] = series(pruned, [(0, 1), (1, 0)], hint)
    if args.bernstein:
        result['build/flt.50'] = series('build/flt.50', [(0, 1), (1, 0)], hint)
    print(json.dumps(result, indent=2).replace(hint, 'build/sparse.task'))
