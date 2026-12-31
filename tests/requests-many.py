#!/usr/bin/env python3
"""Exercise the native entry with no reliance on a successful search."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
target = {'--arena': 'requests-arena', '--legacy': 'holtrace-goals-legacy', '--goals': 'holtrace-goals', '--intro': 'holtrace-goals-intro'}
exe = root / 'build' / (target[sys.argv[1]] if sys.argv[1:] else 'requests-many')
header = b'HOLTrace 1\n'
truth = b'b0bool\nc!T\nR!\nb2!!fun\nb2@!fun\nc!=\ne@!@\ne#!#\nt!\n'
false = truth.replace(b'c!T', b'c!F')
base = (root / 'tests' / 'stream-proof.50').read_bytes()
assert base.endswith(truth)
basis = base[:-len(truth)]


def ask(step):
    return step.replace(b'R!\n', b'')[:-3] + b'X!\nt!\n'


# The last claim has a hypothesis. Neither request uses that claim.
proof = base + false + b'b0bool\nc!F\nU!\nt!!\n'
goals = basis + ask(false) + ask(truth)


def run(label, count=None, spec=goals, trace=proof, hints=None, options=(), reason=b''):
    with tempfile.TemporaryDirectory() as tmp:
        g, b, t = [Path(tmp)/s for s in ['goals.50', 'proof.50', 'hints']]
        g.write_bytes(spec)
        b.write_bytes(trace)
        args = [exe, *options]
        if hints is None:
            args += ['--save-hints', t]
        else:
            t.write_bytes(hints)
            args += ['--hints', t]
        r = subprocess.run([*args, g, b], timeout=30, capture_output=True)
        status, out = (100, b'') if count is None else (0, f'accepted {count} requests\n'.encode())
        if (r.returncode, r.stdout) != (status, out) or reason not in r.stderr:
            raise AssertionError((label, status, out, reason, r))
        print(label, 'rejected' if count is None else count)
        return t.read_bytes() if t.exists() else None


hints = run('distinct earlier goals in reverse order', 2, options=['--expect', '2'])
assert hints[:8] == b'HTECHO01'
n, size = struct.unpack_from('<QQ', hints, 8)
assert n == 10
tail = hints[-size:]
assert b'SA\nt!\n' in tail and b'S9\nt!\n' in tail


def change(old, new):
    assert old in tail
    appendix = tail.replace(old, new, 1)
    return hints[:16] + struct.pack('<Q', len(appendix)) + hints[24:-size] + appendix


run('saved hints', 2, hints=hints)
run('reuse both answers', 4, spec=goals+ask(truth)+ask(false), hints=hints)
run('count mismatch', hints=hints, options=['--expect','1'], reason=b'checked 2')
run('one middle claim', 1, spec=basis+ask(truth))
run('no requests', 0, spec=header, options=['--expect','0'])
run('no requests and unused witnesses', 0, spec=header, hints=hints)
run('absent answer', trace=base)
run('missing witness with supplied hints', trace=base, hints=hints)
run('open proof claim', hints=change(b'SA\n', b'SB\n'))
run('different proof claim', hints=change(b'SA\n', b'S9\n'))
run('out of range claim', hints=change(b'SA\n', b'SVVVVVV\n'))
run('malformed hint envelope', hints=hints[:-1])
run('wrong count of hint rows', hints=hints[:8]+struct.pack('<Q',11)+hints[16:])
run('bad comparison vector', hints=hints[:32]+bytes([hints[32]^1])+hints[33:])
run('bad pin', hints=hints[:-size-1]+bytes([hints[-size-1]^1])+tail)
run('extra unanswered X', spec=goals+b'b0bool\nc!F\nX!\nt!\n', hints=hints)
# The same p is reused in conjunction, where q would capture it.
run('conflicting definition', spec=goals.replace(b'd%p\n', b'd%q\n', 1), hints=hints)
renamed = goals.replace(b'd%p\n', b'd%z\n', 1)
run('binder with original hints', spec=renamed, hints=hints)
if exe.name.startswith('holtrace-goals'):
    alternate = run('binder with new hints', 2, spec=renamed)
    run('binder with saved hints', 2, spec=renamed, hints=alternate)
run('truncated proof', trace=proof[:-1], hints=hints)
run('unfinished inference', trace=proof+b'R!\n', hints=hints)
run('incorrect later inference', trace=proof.replace(b'U!\nt!!',b'R!\nt!!'), hints=hints)
run('VM time', hints=hints, options=['--diagnose','--ticks','1'], reason=b'budget')
run('VM space', spec=goals+ask(truth)*100, hints=hints, options=['--diagnose','--mib','1'], reason=b'arena')

if exe.name == 'holtrace-goals':
    # Keep both answers and the hints constant. Only the goals reader sees
    # the extra records after them. In goals.50 term 4 is p, 9 is the
    # defined constant T and C (12) is the next free slot.
    spec = (root / 'tests/goals.50').read_bytes()
    answer = (root / 'tests/truth.50').read_bytes()
    saved = run('reader baseline', 2, spec, answer)
    # Each pair of applications doubles the occurrences of x in f t t.
    # Re-checking the entire tree at every insertion exhausts 4 MiB.
    dag = b'd2f\nd0x\n' + b'e1 C!\ne0!@\n' * 20
    run('shared application tree', 2, spec+dag, answer, saved,
        options=['--mib', '4', '--ticks', '10000000'])
    for label, good, bad in [
        ('application result type', b'e0 2 4', b'e1 2 4'),
        ('application domain', b'e0 2 4', b'e0 2 2'),
        ('abstraction binder', b'f1 4 9', b'f1 9 9'),
        ('substitution variable', b'S0 4 9\ntB', b'S0 9 4\ntB'),
        ('claim after requests', b'R5\nt7', b'R5\nt9'),
    ]:
        run(label, 2, spec+good+b'\n', answer, saved)
        run(label, None, spec+bad+b'\n', answer, saved,
            options=['--diagnose'], reason=b'before either VM limit')

# Even a true new theorem by reflexivity is forbidden in place of a
# witness. Test these at the goals stage, before the proof engine runs.
for label, old, new in [
    ('introduced axiom', b'SA\n', b'X!\n'),
    ('invented proof', b'SA\n', b'R-4\n'),
    ('type substitution', b'SA\n', b'TA\n'),
    ('nonempty substitution', b'SA\n', b'SA-1-1\n'),
    ('facts after final reflexivity', b'R-4\nt!\n', b'R-4\nt!\nS9\nt!\n'),
    ('absolute type reference', b'b2-1-1fun', b'b2 0 0fun'),
    ('absolute term reference', b'e-2-1-2', b'e-2 0 1'),
    ('hypothesis in answer', b'SA\nt!', b'SA\nt!!'),
]:
    run(label, hints=change(old,new), options=['--diagnose'], reason=b'before either VM limit')
