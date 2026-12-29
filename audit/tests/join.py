"""Translator regressions. None of these synthetic labels identifies FLT."""
from pathlib import Path
import struct
import subprocess
import tempfile

header = b"HOLTrace 1\nb0bool\n"
label = b"FERMAT_LAST_THEOREM\n"
base = header + b"d!p\nX!\nt!\nd!q\nX!\nt!\nd!r\nX!\nt!\n"
export = b"b2!!fun\nb2@!fun\nc!=\ne@!0\ne#!0\nR0\nt!\n/!HTL_1\n"
later = header + b"d!p\nb2!!fun\nb2@!fun\nc!=\ne@!0\ne#!0\nX!\nt!\nX0\nt0\n/@" + label


def run(*parts, error=None, target=None):
    command = ["build/join-fermat"]
    goal = label
    if target is not None:
        command.extend(["--target", target])
        goal = target.encode() + b"\n"
    with tempfile.TemporaryDirectory() as td:
        paths = []
        for i, contents in enumerate(parts):
            path = Path(td, str(i))
            path.write_bytes(contents)
            paths.append(path)
        result = subprocess.run([*command, *paths], capture_output=True, timeout=20)
        if not error:
            sidecar = Path(td, "positions")
            check = subprocess.run([*command, "--origins", sidecar, *paths],
                                   capture_output=True, check=True, timeout=20)
            assert result.stdout == check.stdout
            ids = [i for i, in struct.iter_unpack("=Q", sidecar.read_bytes())]
            assert len(ids) == check.stdout.count(b"\nt")
            src = b"".join(parts)
            if check.stdout.endswith(b"S$\nt^\n/!" + goal):
                assert ids.pop() == 2**64 - 1
            assert ids == sorted(set(ids)) and all(src[i-1:i+1] == b"\nt" for i in ids)
    if error:
        assert result.returncode == 1 and error in result.stderr, result.stderr
        return
    assert result.returncode == 0, result.stderr
    output = result.stdout
    assert output.count(b"\nX") == 3 and output.endswith(b"/!" + goal)
    assert b"HTL_" not in output
    subprocess.run(["build/holtrace-20261122/holtrace-verify"], input=output,
                   capture_output=True, check=True, timeout=20)
    return output


# The imported p=p is an earlier closed export. The exact conclusion,
# with a different local ID, must survive the later request for p.
joined = run(base + export, later)
assert joined == base + b"b2!!fun\nb2@!fun\nc!=\ne@!$\ne#!%\nR^\nt!\n" + b"/!" + label
different = run(base + export, later.replace(b"/@", b"/!"))
assert different.endswith(b"S$\nt^\n/!" + label)
other = later.replace(label, b"ANOTHER_THEOREM\n")
assert run(base + export, other, target="ANOTHER_THEOREM") == joined.replace(label, b"ANOTHER_THEOREM\n")
run(base + export, other, target="HTL_1", error=b"import namespace")
run(base + export, later, target="ANOTHER_THEOREM", error=b"unexpected segment name")
run(base, later, error=b"unresolved import")
run(base + export, later.replace(b"d!p", b"d!x"), error=b"unresolved import")
run(base + export, later.replace(b"X!\nt!", b"X!\nt0"), error=b"wrong import")
run(base + export, later.replace(b"X0", b"X-1G"), error=b"bad reference")
run(base + b"d!a\nX!\nt!\n", later, error=b"too many initial axioms")
run(base, error=b"missing top")
run(base + export, later[:-1], error=b"bad record")
run(base + b"/!HTL_1\n", later.replace(b"X!", b"X0"), error=b"wrong import")
run(base + b"U!\nt!!\n/!HTL_1\n", later, error=b"open export")
run(base + b"/!" + label, later, error=b"unexpected final name")

# Two copies of prime.50 exercise all opcodes including repeated type
# and constant definitions. The test label deliberately names ONE_OR_PRIME.
prime = b"".join(s for s in Path("build/prime.50").read_bytes().splitlines(True)
                 if not s.startswith(b"/"))
assert prime.count(b"\nX") == 3 and prime.count(b"\nA") == 6
again = prime + b"/!" + label
full = run(prime, again)
for tag in b"ACD":
    assert full.count(b"\n" + bytes([tag])) == prime.count(b"\n" + bytes([tag]))
run(prime, again.replace(b"]prod]ABS_prod]", b"]prod]ABS_bad]"),
    error=b"different type definition")
run(prime, again.replace(b"C!T\n", b"C@T\n", 1), error=b"different constant definition")
# Context comparison is independent of the export label. Reorder the
# axioms without changing the propositions or the number of declarations.
with tempfile.TemporaryDirectory() as td:
    left, right = Path(td)/"left", Path(td)/"right"
    left.write_bytes(base)
    right.write_bytes(base + export)
    cmd = ["build/join-fermat", "--contexts", left, right]
    assert subprocess.check_output(cmd, stderr=subprocess.PIPE) == b"3 axioms, 0 constants, 0 type definitions\n"
    right.write_bytes(base.replace(b"d!p", b"d!t").replace(b"d!q", b"d!p").replace(b"d!t", b"d!q"))
    result = subprocess.run(cmd, capture_output=True)
    assert result.returncode == 1 and b"different theory updates" in result.stderr
print("PASS: exact imports, closed exports, last goal, repeated C and A/D, all rule operands")
