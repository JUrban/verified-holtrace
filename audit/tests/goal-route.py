#!/usr/bin/env python3
"""The same native entry accepts both programs. Never retry a rejection."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
intro = '--legacy' not in sys.argv
exe = root / 'build' / ('holtrace-goals-legacy' if not intro else 'holtrace-goals-intro' if '--intro' in sys.argv else 'holtrace-goals')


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
if intro:
    run('absent basis symbols', '--stream', g, p, count=2, diagnostic=b'streaming checker')
else:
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
    # foo p q = p. Renaming p is harmless. Naming the inner binder p
    # as well gives the second projection. No axiom or request uses foo.
    foo = (b'b0bool\nb2!!fun\nb2@!fun\nb2!#fun\nb2@!fun\nc!=\nd#foo\ne@@!\n'
           b'd%p\nd%q\nf$!@\nf##!\ne%%!\nC!foo\nc#foo\ne@(!\ne%!$\nt!\n')
    renamed = foo.replace(b'd%p', b'd%z')
    capture = foo.replace(b'd%q', b'd%p')
    bs.write_bytes(base + foo)
    gs.write_bytes(b'HOLTrace 1\n' + renamed)
    run('renamed shared foo', '--general', gs, bs)
    run('renamed shared foo', '--save-hints', hints, gs, bs)
    gs.write_bytes(b'HOLTrace 1\n' + capture)
    run('inner binder captures p', '--general', gs, bs, status=100)
    run('capture with good hints', '--hints', hints, gs, bs, status=100)
    bs.write_bytes(base + capture)
    run('second projection by itself', '--stream', gs, bs)
    gs.write_bytes(b'HOLTrace 1\n')
    hints.unlink()
    bs.write_bytes(base)
    run('hints select stream', '--save-hints', hints, gs, bs, diagnostic=b'streaming checker')
    hints.write_bytes(hints.read_bytes()[:-1])
    run('no fallback on malformed hints', '--hints', hints, gs, bs, status=100)
    bs.write_bytes(base + b'b0bool\n'*20000)
    run('automatic stream', '--expect', '0', gs, bs, diagnostic=b'streaming checker')
    bs.write_bytes(bs.read_bytes() + b'X!\nt!\n')
    run('bad later axiom', gs, bs, status=100, diagnostic=b'streaming checker')

    # A real HOL Light export with two requests in reverse order.
    coin = (root/'tests/requests-coin-goals.50').read_bytes()
    answers = (root/'tests/stream-coin.50').read_bytes()
    gs.write_bytes(coin)
    bs.write_bytes(answers)
    hints.unlink()
    run('htcoin', '--stream', '--expect', '2', '--save-hints', hints, gs, bs, count=2)
    run('htcoin from saved hints', '--hints', hints, gs, bs, count=2)
    data = hints.read_bytes()
    three = b'b0htcoin\nb2-1-2 fun\nc-1 dest_htcoin\n'
    assert data.count(three) == 1
    # Keep the declaration vectors and the copies intact. Only the probe
    # is missing, or names the wrong constant.
    size = int.from_bytes(data[16:24], 'little')
    hints.write_bytes(data[:16] + (size-len(three)).to_bytes(8, 'little') +
                      data[24:].replace(three, b''))
    run('missing type probe', '--hints', hints, gs, bs, status=100,
        diagnostic=b'before either VM limit')
    hints.write_bytes(data.replace(three, three.replace(b'dest', b'fake')))
    run('wrong representation symbol', '--hints', hints, gs, bs, status=100,
        diagnostic=b'before either VM limit')
    # Reuse the same number and the same two constant names.
    hints.write_bytes(data)
    bs.write_bytes(answers.replace(b']htcoin]', b']htfake]').replace(b'b0htcoin', b'b0htfake'))
    run('wrong operator in proof', '--hints', hints, gs, bs, status=100,
        diagnostic=b'proof or appendix rejected')

    # A parameterised type. Make the four absolute references in box.50
    # relative so it can also follow the basis or another declaration.
    box = (root/'tests/box.50').read_bytes()
    part = box.split(b'\n', 1)[1].replace(b'e)3!', b'e)-B!').replace(b'e&2!', b'e&-F!')
    part = part.replace(b'b2 0!', b'b2-B!').replace(b'e0!', b'e-C!').split(b'/!BOX_REP')[0]
    bs.write_bytes(base + part)
    gs.write_bytes(box + b'X!\nt!\n')
    run('parameterised box', '--stream', '--expect', '1', gs, bs, count=1)
    assert box.count(b'd$x\n') == 1
    gs.write_bytes(box.replace(b'd$x\n', b'd$z\n') + b'X!\nt!\n')
    run('renamed subset predicate general', '--general', gs, bs, count=1)
    hints.unlink()
    run('renamed subset predicate', '--save-hints', hints, gs, bs, count=1)
    run('renamed subset from hints', '--hints', hints, gs, bs, count=1)
    gs.write_bytes(box)
    hints.unlink()
    run('zero requests still pin box', '--save-hints', hints, gs, bs)
    # The first entry matches every word of the original pin but its
    # name. The second has the right name but another representation.
    # There is no requested theorem whose copy might catch the swap.
    swapped = part.replace(b'box', b'bag') + part.replace(b'pack', b'wrap')
    bs.write_bytes(base + swapped)
    gs.write_bytes(b'HOLTrace 1\n')
    run('both operators are legitimate', '--stream', gs, bs)
    gs.write_bytes(box)
    run('wrong owner of box', '--hints', hints, gs, bs, status=100,
        diagnostic=b'proof or appendix rejected after 16 claims')

    # A pruned request can omit a type introduced earlier in the proof.
    # Keep both the representation and the operator name fixed.
    bag = part.replace(b'box', b'bag').replace(b'pack', b'wrap')
    jar = part.replace(b'box', b'jar').replace(b'pack', b'fill')
    bs.write_bytes(base + bag + part)
    gs.write_bytes(box + b'X!\nt!\n')
    hints.unlink()
    run('box shifted past bag', '--save-hints', hints, gs, bs, count=1)
    data = hints.read_bytes()
    size = int.from_bytes(data[16:24], 'little')
    assert data[-size:].startswith(b'a%3-4\n')
    run('shifted box from hints', '--hints', hints, gs, bs, count=1)
    for label, swap in [('identity', b'a%3-3'), ('wrong target', b'a%3-5')]:
        hints.write_bytes(data[:-size] + data[-size:].replace(b'a%3-4', swap, 1))
        run(label, '--hints', hints, gs, bs, status=100, diagnostic=b'before either VM limit')
    # Keep the correct box mapping and move just the distinguished ind.
    extra = b'a%0-7\n'
    hints.write_bytes(data[:16] + (size+len(extra)).to_bytes(8, 'little')
                      + data[24:-size] + extra + data[-size:])
    run('move ind', '--hints', hints, gs, bs, status=100, diagnostic=b'before either VM limit')
    # The right number is insufficient even when a transposition is
    # needed. Keep the requested representation name on a different type.
    hints.write_bytes(data)
    bs.write_bytes(base + part.replace(b'pack', b'wrap') + part.replace(b'box', b'bag'))
    run('wrong owner after shift', '--hints', hints, gs, bs, status=100)

    # A 3-cycle needs two interdependent swaps. One independent
    # substitution for each original number would conflate the types.
    gs.write_bytes(b'HOLTrace 1\n' + part + bag + jar + b'X!\nt!\n')
    bs.write_bytes(base + jar + part + bag)
    hints.unlink()
    run('three operators rotated', '--save-hints', hints, gs, bs, count=1)
    data = hints.read_bytes()
    size = int.from_bytes(data[16:24], 'little')
    a,b,rest = data[-size:].split(b'\n', 2)
    assert a.startswith(b'a%') and b.startswith(b'a%')
    hints.write_bytes(data[:-size] + b'\n'.join((b,a,rest)))
    run('wrong swap order', '--hints', hints, gs, bs, status=100)

    # A different type, variable and reflexivity at each position. The
    # table front is newest-first, but these addresses count from zero.
    def num(i):
        return (num(i//32) if i >= 32 else '') + '0123456789ABCDEFGHIJKLMNOPQRSTUV'[i % 32]

    records = ['HOLTrace 1', 'b0bool']
    for i in range(129):
        u, v, w = map(num, range(1+3*i, 4+3*i))
        eq, x, lhs, rhs = map(num, range(4*i, 4*i+4))
        records += [f'aA{i}', f'b2 {u} 0fun', f'b2 {u} {v}fun', f'c{w}=', f'd{u}x{i}',
                    f'e{v} {eq} {x}', f'e0 {lhs} {x}', f'R{x}', f't{rhs}']
    for i in [0, 1, 62, 63, 64, 65, 126, 127, 128]:
        records += [f'S{num(i)}', f't{num(4*i+3)}']
    table = ('\n'.join(records)+'\n').encode()
    gs.write_bytes(table)
    bs.write_bytes(base)
    run('block boundaries in goals', '--stream', gs, bs)
    gs.write_bytes(b'HOLTrace 1\n')
    bs.write_bytes(table)
    run('block boundaries in proof', '--general', gs, bs)
    bad = table + f'S{num(64)}\nt{num(4*63+3)}\n'.encode()
    bs.write_bytes(bad)
    run('neighbouring proof claim', '--general', gs, bs, status=100)
    bs.write_bytes(base)
    gs.write_bytes(bad)
    run('neighbouring goals claim', '--stream', gs, bs, status=100)

    # A linked proof reads the first, interior and last exports. No other
    # claim in this file can satisfy the import with the indicated name.
    later = Path(d)/'later.50'
    requests = Path(d)/'requests.50'
    def ask(i):
        return (root/'tests/request-first.50').read_bytes().replace(
            b'aA\n', f'aA{i}\n'.encode()).replace(
            b'd0x\n', f'd0x{i}\n'.encode()).replace(b'R1\n', b'X3\n')

    for count in (1, 2, 3, 7, 31, 63, 64, 65, 126, 127, 128, 129):
        bs.write_bytes(('\n'.join(records[:2 + 9*count])+'\n').encode())
        for i in sorted({0, count//2, count-1, count}):
            later.write_bytes(ask(i))
            requests.write_bytes(ask(i))
            run(f'export {i} of {count}', '--general', requests, bs, later,
                status=100 if i == count else 0, count=1)
