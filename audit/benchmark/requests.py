#!/usr/bin/env python3
"""Exercise the raw-file x86 checker on stock-pruned HOL Light proofs.

Run make reference requests, then taskset -c CPU python3 benchmark/requests.py.
These are compatibility checks. The request examples are derived from the
proofs, so this does not independently identify their intended statements.
"""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


root = Path(__file__).resolve().parents[1]
os.chdir(root)
pruner = 'build/holtrace-20261122/holtrace-prune'
source = Path('build/prime.50').read_bytes()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def describe(data):
    records = Counter(line[:1].decode('ascii') for line in data.split(b'\n')[1:] if line)
    return dict(bytes=len(data), sha256=digest(data), records=dict(sorted(records.items())))


def prune(name, data):
    return subprocess.check_output([pruner, name], input=data)


def example(name):
    proof = prune(name, source)
    # All four derived theorems end in P, a hypothesis-free claim and a label.
    # Ask for that same conclusion by replacing just P with X and pruning
    # once more. INFINITY_AX already ends in a standard X.
    expected = int(name != 'INFINITY_AX')
    goals = proof
    if expected:
        lines = proof.splitlines(keepends=True)
        if (lines[-1] != f'/!{name}\n'.encode() or not lines[-2].startswith(b't')
                or len(lines[-2].split()) != 1 or not lines[-3].startswith(b'P')):
            raise ValueError(f'Unexpected last inference for {name}')
        lines[-3] = b'X' + lines[-2][1:]
        goals = prune(name, b''.join(lines))
    if name == 'MONO_EXISTS':
        for which, data in [('goals', goals), ('proof', proof)]:
            if data != Path(f'tests/mono-{which}.50').read_bytes():
                raise ValueError(f'MONO_EXISTS {which} fixture differs')
    with tempfile.TemporaryDirectory() as tmp:
        g, p, log = (Path(tmp) / s for s in ('goals.50', 'proof.50', 'time'))
        g.write_bytes(goals)
        p.write_bytes(proof)
        output = subprocess.check_output(
            ['/usr/bin/time', '-o', log, '-f', '%e %U %S %M', 'build/requests', g, p],
            text=True, env=dict(os.environ, LC_ALL='C'))
        if output != f'accepted {expected} requests\n':
            raise ValueError(output)
        wall, user, system, rss = log.read_text().split()
    return dict(name=name, goals=describe(goals), proof=describe(proof),
                verdict=output.strip(), elapsed_s=float(wall), user_s=float(user),
                system_s=float(system), peak_rss_kib=int(rss))


if digest(source) != 'dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631':
    raise ValueError('Unexpected prime.50')
results = dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
               cpu_affinity=sorted(os.sched_getaffinity(0)),
               processor=next(s.split(':', 1)[1].strip()
                              for s in Path('/proc/cpuinfo').read_text().splitlines()
                              if s.startswith('model name')),
               source_sha256=digest(source),
               image=subprocess.check_output(['python3', 'scripts/check-requests-image.py'],
                                             text=True).splitlines(),
               measurement='One run per file pair with the default limits, including startup.',
               runs=[example(n) for n in ('INFINITY_AX', 'MONO_EXISTS', 'EXCLUDED_MIDDLE',
                                          'PAIR_EXISTS_THM', 'NOT_SUC')])
print(json.dumps(results, indent=2))
