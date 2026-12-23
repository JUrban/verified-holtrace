#!/usr/bin/env python3
"""Exercise both launchers, including lies in otherwise well-formed hints."""
from pathlib import Path
import struct
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
bin = root / 'build'
proof = (root / 'tests/stream-proof.50').read_bytes()
# Nine elementary HOL Light definitions, then |- T = T by reflexivity.
# Replace just that proof step by the corresponding request.
assert proof.count(b'\nR!\n') == 1 and proof.endswith(b'\nt!\n')
goals = proof.replace(b'\nR!\n', b'\n')[:-3] + b'X!\nt!\n'
header = b'HOLTrace 1\n'


def run(name, exe, count, spec=goals, trace=proof, hints=None, opts=(), message=b''):
    with tempfile.TemporaryDirectory() as tmp:
        g, b, t = [Path(tmp)/s for s in ['goals.50', 'proof.50', 'hints.task']]
        g.write_bytes(spec)
        b.write_bytes(trace)
        args = [bin / exe, *opts]
        if hints is not None:
            t.write_bytes(hints)
            args += ['--hints', t]
        r = subprocess.run([*args, g, b], timeout=30, capture_output=True)
        status, out = (100, b'') if count is None else (0, f'accepted {count} requests\n'.encode())
        if (r.returncode, r.stdout) != (status, out) or message not in r.stderr:
            raise AssertionError((name, status, out, message, r))
        print(name, 'rejected' if count is None else count)


with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)/'words.task'
    subprocess.run([bin/'holtrace-task', 'propose', root/'tests/stream-proof.50', '-o', path],
                   check=True, stdout=subprocess.DEVNULL)
    hints = path.read_bytes()
assert hints[:8] == b'HTTASK01' and struct.unpack_from('<Q', hints, 8)[0] == 9
chunks = []
i = 16
while i < len(hints):
    n, = struct.unpack_from('<Q', hints, i)
    j = i + 8 + 2*n
    chunks.append(hints[i:j])
    i = j
assert len(chunks) == 10 and i == len(hints)


def pack(rows):
    return b'HTTASK01' + struct.pack('<Q', len(rows)-1) + b''.join(rows)


def change(row):
    return row[:-1] + bytes([row[-1] ^ 1])


large = 'requests-large'
stream = 'requests-stream'
run('automatic', large, 1)
run('shared words', stream, 1, hints=hints)
run('two positions', stream, 2, spec=goals+b'X!\nt!\n', hints=hints)
run('incorrect goal', stream, None, spec=goals.replace(b'\nc!T\n', b'\nc!F\n'), hints=hints)
run('unanswered request', large, None, spec=goals+b'X#\nt#\n')
run('wrong proof', stream, None, trace=goals, hints=hints)
run('changed inference', stream, None, trace=proof.replace(b'\nR!\n', b'\nR@\n'), hints=hints)
run('changed source binder', stream, None, spec=goals.replace(b'd%p\n', b'd%q\n', 1), hints=hints)
run('changed proof binder', stream, None, trace=proof.replace(b'd%p\n', b'd%q\n', 1), hints=hints)
run('bad final byte', stream, None, trace=proof[:-1], hints=hints)
run('goal vector', stream, None, hints=pack([change(chunks[0]), *chunks[1:]]))
run('pin vector', stream, None, hints=pack([*chunks[:-1], change(chunks[-1])]))
run('missing pin', stream, None, hints=pack(chunks[:-1]))
run('shuffled pins', stream, None, hints=pack([chunks[0], chunks[2], chunks[1], *chunks[3:]]))
run('truncated hints', stream, None, hints=hints[:-1])
run('malformed hint length', stream, None, hints=hints[:16]+b'\xff'*8+hints[24:])
run('trailing hints', stream, None, hints=hints+b'\0')
run('empty spec', stream, None, spec=b'', hints=hints)
run('missing request', stream, None, spec=header, hints=hints)
run('bad header', stream, None, spec=goals[1:], hints=hints)
run('empty proof', stream, None, trace=b'', hints=hints, message=b'empty goals or proof')
run('preflight', stream, None, trace=proof[:-1], hints=hints, opts=['--diagnose'],
    message=b'expected a nonempty trace ending in LF')
# The request is independent of the proof. Only the proof stage should
# reject this pair. No large proof download is needed for this test.
run('Fermat with unrelated proof', stream, None,
    spec=(root/'tests/fermat-goals.50').read_bytes(), hints=(bin/'fermat.hints').read_bytes(),
    message=b'proof engine rejected after 10 claims')
# Even unused axioms must be checked. Alter the read-only caller data in
# a temporary copy. The tiny proof itself uses none of the three axioms.
with tempfile.TemporaryDirectory(dir=bin) as tmp:
    original = (bin/stream).read_bytes()
    bad = Path(tmp)/'altered'
    for i, line in enumerate((root/'tests/typed.tokens').read_text().splitlines()[-3:]):
        words = [int(w) for w in line.split()]
        row = struct.pack(f'<{len(words)}H', *words)
        assert original.count(row) == 1
        bad.write_bytes(original.replace(row, change(row)))
        bad.chmod(0o700)
        run(f'false axiom vector {i}', bad, None, hints=hints, opts=['--diagnose'],
            message=b'before either VM limit')
run('small checker reference', 'requests', 1)
run('small zero requests', 'requests', 0, spec=header)
for exe, data in [(stream, hints), ('requests', None)]:
    run('ticks '+exe, exe, None, hints=data, opts=['--diagnose', '--ticks', '0'],
        message=b'instruction budget')
    run('arena '+exe, exe, None, hints=data, spec=header+b'X!\n'*24000,
        opts=['--diagnose', '--mib', '1'], message=b'exhausted the arena')
    run('bad input '+exe, exe, None, hints=data, spec=goals[1:],
        opts=['--diagnose'], message=b'before either VM limit')
