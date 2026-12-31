"""Differential checks of the goals-only relaxation, including fixed hints."""
from pathlib import Path
import argparse
import resource
import subprocess
import sys
import tempfile

from task_limits import HEADER, binder

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root/"scripts"))
from statement_stacks import ENGINES, audit

binary = root/"build/holtrace-statements"
strict = root/"build/holtrace-goals"


def read(name):
    return (root/f"tests/{name}.50").read_bytes()


def invoke(label, args, count, exe=binary, stack=None, message=b""):
    def set_stack():
        _, hard = resource.getrlimit(resource.RLIMIT_STACK)
        resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))

    p = subprocess.run([exe, "--diagnose", *args], cwd=root,
                       preexec_fn=set_stack if stack is not None else None,
                       capture_output=True, timeout=120)
    expected = (100, b"") if count is None else (0, f"accepted {count} requests\n".encode())
    if (p.returncode, p.stdout) != expected or message not in p.stderr:
        raise AssertionError((label, expected, message, p))
    print(label, "rejected" if count is None else f"accepted {count}")


def semantics(d):
    gs, bs = d/"goals", d/"proof"
    g, p = read("goals"), read("truth")
    bad = b"R5\nt9\n"
    header = HEADER.encode()

    def save(name, goals, proof, count):
        gs.write_bytes(goals)
        bs.write_bytes(proof)
        hints = d/name
        invoke("search "+name, ["--save-hints", hints, gs, bs], count)
        return hints

    def both(label, goals, proof, hints, count, compare=False):
        gs.write_bytes(goals)
        bs.write_bytes(proof)
        for mode, flags in [("general", ["--general"]), ("stream", ["--hints", hints])]:
            invoke(label+" "+mode, [*flags, gs, bs], count)
            if compare:
                invoke(label+" strict "+mode, [*flags, gs, bs], None, strict)

    h = save("ordinary", g, p, 2)
    both("ordinary", g, p, h, 2)
    both("false inference in goals", g+bad, p, h, 2, True)
    both("false inference in proof", g, p+bad, h, None)
    both("proof cannot postulate answer", g, g, h, None)
    both("malformed X after bad inference", g+bad+b"X\n", p, h, None)
    both("unproved X after bad inference", g+bad+b"d%z\nX!\nt!\n", p, h, None)
    both("unknown tag", g+b"W\n", p, h, None)
    both("empty record", g+b"\n", p, h, None)
    both("incomplete record", g+b"R5", p, h, None)
    both("missing declaration", g.replace(b"C!T\n", b""), p, h, None)
    dup = g+bad+b"X9\nt9\n"
    three = save("duplicate", dup, p, 3)
    both("all X even without final t", dup[:-3], p, three, 3)
    invoke("wrong count", ["--expect", "2", "--hints", three, gs, bs], None)
    invoke("explicit reader stop", ["--ticks", "1", "--hints", three, gs, bs], None,
           message=b"--ticks")

    h = save("empty", header, p, 0)
    both("zero requests", header+bad, p, h, 0, True)
    # Both files define foo, independently of any requests. The second
    # right hand side returns the inner variable, the first the outer one.
    first = header+(b"b0bool\nb2!!fun\nb2@!fun\nb2!#fun\nb2@!fun\nc!=\nd#foo\ne@@!\n"
                    b"d%p\nd%q\nf$!@\nf##!\ne%%!\nC!foo\n")
    h = save("unused", first, first, 0)
    both("shared C differs", first.replace(b"d%q", b"d%p"), first, h, None)
    pack, proof = read("pack-goals"), read("pack-pruned")
    h = save("subset", pack, proof, 1)
    both("no witness proof required in goals", pack.replace(b"R#\n", b"R!\n"), proof, h, 1, True)
    both("missing witness slot", pack.replace(b"t!\n", b"", 1), proof, h, None)
    both("wrong witness in proof", pack, proof.replace(b"R#\n", b"R!\n"), h, None)
    both("shared type differs", pack.replace(b"]unpack]", b"]unwrap]"), proof, h, None)
    coin, answers = read("requests-coin-goals"), read("requests-coin-proof")
    both("coin", coin, answers, save("coin", coin, answers, 2), 2)
    invoke("linked proofs", ["tests/request-goals.50", "tests/request-first.50",
                             "tests/request-next.50"], 2)


def stacks(d, deep):
    gs, bs = d/"goals", d/"proof"
    gs.write_text(HEADER)
    args = ["--stream", gs, bs]
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    for n in ENGINES:
        size = n*48+600
        if hard != resource.RLIM_INFINITY and hard < size:
            print("hard limit excludes", n)
            continue
        msg = f"work stack {n} frames".encode()
        bs.write_text(binder(n if deep else 10))
        invoke(f"{n} frames", args, 0, stack=size, message=msg)
        if deep:
            bs.write_text(binder(n+1))
            invoke(f"{n} frames plus one", args, None, stack=size, message=msg)
    invoke("below smallest stack", args, None, stack=min(ENGINES)*48+599,
           message=b"stack limit too small")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--boundaries", action="store_true", help="fill every selected work stack")
    args = parser.parse_args()
    audit(binary)
    with tempfile.TemporaryDirectory() as path:
        semantics(Path(path))
        stacks(Path(path), args.boundaries)
