"""Names are checked annotations, never an assertion of the goal."""
from pathlib import Path
import subprocess

pure = Path("tests/pure.50").read_bytes()
ten = Path("tests/ten.50").read_bytes()
accepted = b"accepted |- (\\p:bool. p) p = p\n"


def check(data, ok):
    p = subprocess.run(["build/exports"], input=data, capture_output=True, timeout=10)
    want = (0, accepted) if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (data[-150:], p)


check(pure, True)
check(ten, True)
check(ten + b"/!ALIAS\n/!OTHER\n/@ANOTHER\n/0 ZERO\n/-1 LAST\n", True)
# A suffix can get a name of its own even if the interner already saw it.
check(pure + b"/!PURE_BETA\n/!BETA\n/!A\n/!BET\n", True)
check(ten + b"/!A\n/!BETA\n/!HT_PURE_BETA\n", True)
check(ten + b"/!HT_PURE_BETA\n/@HT_PURE_BETA\n", False)
check(pure + b"/!HT_PURE_BETA\n", False)
check(pure + b"/@HT_PURE_BETA\n", False)
check(pure + b"/!A\n/!BETA\n/!A\n", False)
for line in (b"/", b"/!", b"/0 ", b"/C TOO_LATE", b"/-D TOO_EARLY",
             b"/00 PAD", b"/-0 ZERO", b"/G000000000000 OVERFLOW"):
    check(ten + line + b"\n", False)
check(ten.replace(b"R5\n", b"/!PREMATURE\nR5\n"), False)
check(ten.replace(b"T0 1 0\n", b"T0 1 0\n/!BEFORE_T_CLAIM\n"), True)
check(ten.replace(b"S!$!\n", b"S!$!\n/!BEFORE_S_CLAIM\n"), True)
check(ten + b"R!\n/!UNFINISHED\n", False)
check(pure[:-1], False)
check(pure.replace(b"V$!\nt!\n", b""), False)
check(Path("tests/tcapture.50").read_bytes() + b"/!HT_PURE_BETA\n", False)
print("PASS: named pure.50, reference bounds, suffixes, aliases, duplicates, pending rules and wrong goals")
