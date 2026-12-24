#!/usr/bin/env python3
"""Exercise the raw-file runtime on the cases from proof/request_examples.ml."""
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
exe = root / 'build' / {'--legacy': 'holtrace-goals-legacy', '--goals':'holtrace-goals', '--intro':'holtrace-goals-intro'}.get(
    sys.argv[1] if sys.argv[1:] else '', 'requests')
header = b'HOLTrace 1\n'


def read(name):
    return (root / 'tests' / (name + '.50')).read_bytes()


def change(data, old, new):
    return b'\n'.join(new if r == old else r for r in data.split(b'\n'))


def rebrand(data, name):
    for prefix in [b'd#', b'C!', b'c%']:
        data = change(data, prefix + b'T', prefix + name)
    return data


intro = b'A#@!]box]pack]unpack]A]'


def box(data, var):
    return change(change(data, b'aA', b'a'+var), intro, intro[:-2]+var+b']')


def poly(name, x):
    return (header + b'a'+name+b'\nb0bool\nb2 0 1fun\nb2 0 2fun\nc3=\nd0'+x+
            b'\ne2 0 1\ne1 2 1\n')


def test(name, count, *files, opts=()):
    with tempfile.TemporaryDirectory() as tmp:
        paths = []
        for i, contents in enumerate(files):
            path = Path(tmp) / f'{i}.50'
            path.write_bytes(contents)
            paths.append(path)
        res = subprocess.run([exe, *opts, *paths], capture_output=True, timeout=15)
        status = 100 if count is None else 0
        output = b'' if count is None else f'accepted {count} requests\n'.encode()
        if (res.returncode, res.stdout) != (status, output):
            raise AssertionError((name, status, output, res))
        print(name, count if count is not None else 'rejected')


first, later, goals = map(read, ['request-first', 'request-next', 'request-goals'])
omit, pruned, pack = map(read, ['omitted', 'pack-pruned', 'pack-goals'])
extra = change(pruned, intro, b'A#@!]other]wrap]unwrap]A]\n'+intro)
assumed = b'\n'.join(pruned.split(b'\n')[:10])+b'\ne%!#\nU!\nt!!\n'+intro+b'\n'
test('header', 0, header, header)
test('two', 2, read('goals'), read('truth'))
test('missing', None, read('goals'), header)
test('postulate-as-proof', None, read('goals'), read('goals'))
test('unterminated-X', None, header+b'X!\n', header)
test('open-type-renaming', 1, poly(b'B', b'x')+b'X3\nt3\n', first)
test('free-name', None, poly(b'B', b'y')+b'X3\nt3\n', first)
test('assumption', None, poly(b'A', b'x')+b'X3\nt3\n', poly(b'A', b'x')+b'U3\nt3 3\n')
test('alpha', 1, read('alpha')+b'X!\nt!\n', change(read('alpha'), b'd$x', b'd$z'))
test('S-capture', 1, read('scapture')+b'X9\nt9\n', read('scapture'))
test('T-capture', 1, read('tcapture')+b'XA\ntA\n', read('tcapture'))
test('S-hypotheses', 0, header, read('collapse'))
test('T-hypotheses', 0, header, read('tcollapse'))
test('linked-duplicates', 2, goals, first, later)
test('forward-import', None, goals, later, first)
test('self-import', None, goals, later)
test('missing-import', None, goals, first)
test('extra-inference', None, header, first+b'R1\n')
test('omitted-C', 1, omit+b'X!\nt!\n', omit)
test('basis-alpha', 0, header, change(omit, b'd%p', b'd%z'))
test('basis-wrong-name', None, header, rebrand(omit, b'F'))
test('shared-binder', 0 if exe.name.startswith('holtrace-goals') else None, rebrand(omit, b'foo'),
     change(rebrand(omit, b'foo'), b'd%p', b'd%q'))
test('axiom-shadow', None, header, rebrand(omit, b'ONTO'))
test('pruned-subset', 1, pack, pruned)
test('earlier-type', 1, pack, extra)
test('counter-renaming', 1, box(pack, b'?1'), box(pruned, b'?75'))
test('conflicting-type', None, pruned, change(pruned, intro, b'A#@!]box]pack]unwrap]A]'))
test('assumed-witness', None, header, assumed)
test('bad-witness', None, pack, change(pruned, intro, b'A#@#]box]pack]unpack]A]'))
test('empty', None, b'', b'')
test('no-fuel', None, header, header, opts=('--ticks', '0'))
test('limited-fuel', None, header, header, opts=('--ticks', '100'))
test('arena-exhaustion', None, header, header + b'\n' * 65536, opts=('--mib', '1'))

# The stock pruner reduces MONO_EXISTS to 302 claims covering all ten rules.
mono, proof = read('mono-goals'), read('mono-proof')
test('mono-exists', 1, mono, proof)
test('mono-changed-free-predicate', None, change(mono, b'd$P', b'd$R'), proof)
test('mono-cannot-use-request', None, mono, mono)
test('mono-last-inference-missing', None, mono, proof.replace(b'P!@\nt@\n/!MONO_EXISTS', b't@\n/!MONO_EXISTS'))

# Stock-pruned exports of two separate HOL sessions. No D claim survived.
# The two goals are proved in reverse order with different bound names and
# different type parameters. The prefix through COIN_EVAL proves only one.
coin, answers = read('requests-coin-goals'), read('requests-coin-proof')
test('coin-two', 2, coin, answers, opts=('--mib', '64'))
test('coin-missing-one', None, coin, answers.split(b'/!COIN_EVAL\n')[0])
test('coin-cannot-use-requests', None, coin, coin)

# The A record consumes the immediately preceding hypothesis-free witness.
# Prove it in the first file. In the second, import that exact claim with X
# in place of its last inference, leaving the theorem indices undisturbed.
before, after = answers.split(b'P!%\nt#\nA0-P!]htcoin]')
witness = before + b'P!%\nt#\n'
importing = before + b'X#\nt#\nA0-P!]htcoin]' + after
test('coin-import-witness', 2, coin, witness, importing, opts=('--mib', '64'))
test('coin-missing-witness', None, coin, importing)
test('coin-forward-witness', None, coin, importing, witness)
