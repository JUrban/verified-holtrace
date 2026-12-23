#!/usr/bin/env python3
"""The same native entry accepts both programs. Never retry a rejection."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
exe = root / 'build' / 'holtrace-goals'


def run(label, *args, status=0, count=0, diagnostic=b''):
    p = subprocess.run([exe, '--diagnose', *args], cwd=root, capture_output=True, timeout=30)
    expected = b'' if status else f'accepted {count} requests\n'.encode()
    if (p.returncode, p.stdout) != (status, expected) or diagnostic not in p.stderr:
        raise AssertionError((label, status, expected, diagnostic, p))
    print(label, f'{count} requests' if not status else f'exit {status}')


g = 'tests/goals.50'
p = 'tests/truth.50'
many = ['tests/request-goals.50','tests/request-first.50','tests/request-next.50']
run('short', '--expect', '2', g, p, count=2, diagnostic=b'general checker')
run('wrong count', '--expect', '3', g, p, status=100, diagnostic=b'checked 2')
run('linked proofs', '--expect', '2', *many, count=2, diagnostic=b'general checker')
run('cannot stream links', '--stream', *many, status=111)
run('conflicting routes', '--general', '--stream', g, p, status=111)
run('cannot use hints in general mode', '--general', '--hints', p, g, p, status=111)
run('no fallback for missing pins', '--stream', g, p, status=100, diagnostic=b'streaming checker')

with TemporaryDirectory() as d:
    gs, bs, hints = (Path(d)/x for x in ('goals.50','proof.50','answers'))
    base = (root/'tests/stream-proof.50').read_bytes()
    gs.write_bytes(b'HOLTrace 1\n')
    bs.write_bytes(base)
    run('same inputs, general', '--general', gs, bs, diagnostic=b'general checker')
    run('same inputs, stream', '--stream', gs, bs, diagnostic=b'streaming checker')
    # Keep the header-only specification fixed. A change of binder is
    # harmless. Collapsing the two quantified variables changes ONE_ONE.
    assert base.count(b'd!f\n') == base.count(b'd9x2\n') == 1
    renamed = base.replace(b'd!f\n', b'd!_2064\n')
    bs.write_bytes(renamed)
    run('renamed basis binders', '--stream', gs, bs)
    bs.write_bytes(renamed.replace(b'd9x2\n', b'd9x1\n'))
    run('changed basis meaning', '--stream', gs, bs, status=100,
        diagnostic=b'before either VM limit')
    bs.write_bytes(base)
    run('hints select stream', '--save-hints', hints, gs, bs, diagnostic=b'streaming checker')
    hints.write_bytes(hints.read_bytes()[:-1])
    run('no fallback on malformed hints', '--hints', hints, gs, bs, status=100)
    bs.write_bytes(base + b'b0bool\n'*20000)
    run('automatic stream', '--expect', '0', gs, bs, diagnostic=b'streaming checker')
    bs.write_bytes(bs.read_bytes() + b'X!\nt!\n')
    run('bad later axiom', gs, bs, status=100, diagnostic=b'streaming checker')
