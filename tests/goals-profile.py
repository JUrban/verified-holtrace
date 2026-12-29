"""Check the actual two-file launcher at both sides of each work limit."""
import argparse
from pathlib import Path
import resource
import subprocess
import tempfile

from task_limits import HEADER, binder, repeated


def small_stack():
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft == resource.RLIM_INFINITY or soft > 512*1024:
        resource.setrlimit(resource.RLIMIT_STACK, (512*1024, hard))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("frames", type=int)
    parser.add_argument("--long-decl", action="store_true")
    parser.add_argument("--long-walk", action="store_true")
    parser.add_argument("--visit-shift", type=int, choices=range(6), default=0)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        goals = Path(tmp)/"empty.50"
        proof = Path(tmp)/"proof.50"
        goals.write_text(HEADER)

        def check(text, ok):
            proof.write_text(text)
            p = subprocess.run([args.binary, "--stream", "--expect", "0", goals, proof],
                               capture_output=True, timeout=90, preexec_fn=small_stack)
            if p.returncode != (0 if ok else 100) or bool(p.stdout) != ok:
                raise RuntimeError(p)

        text = binder(args.frames)
        check(text, True)
        check(text[:-3]+"t0\n", False)
        check(binder(args.frames+1), False)
        print(f"PASS: {args.frames} binder frames, reject next frame and false conclusion")
        for rule, n in [("T", 24), ("S", 23), ("F", 23), ("C", 22)]:
            n += args.visit_shift
            check(repeated(n-1, rule), True)
            extended = args.long_decl if rule == "C" else args.long_walk
            check(repeated(n, rule), extended)
            print(f"PASS: {rule} visit boundary, larger example",
                  "accepted" if extended else "rejected")


if __name__ == "__main__":
    main()
