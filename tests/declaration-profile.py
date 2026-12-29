"""Check both sides of the three declaration cutoffs in the linked image."""
import argparse
import ctypes as c
from pathlib import Path
import subprocess
import tempfile


def routines(base, image, target):
    # The assembly wrappers save the callee-saved registers used by
    # these internal routines. Read out the very same bytes as the proof.
    data = image.read_bytes()
    sources = []
    (target/"build").mkdir()
    for name, copies in [("scheme", 2), ("seal", 2), ("mention", 1)]:
        path = target/"build"/(("raw" if copies == 2 else "")+name+".bin")
        subprocess.run(["objcopy", "-O", "binary", "-j", ".text", base/(name+".o"), path], check=True)
        if data.count(path.read_bytes()) != copies:
            raise RuntimeError(f"unexpected number of copies of {name} in the engine")
        sources.append(Path(__file__).resolve().with_name(name+".S"))
    lib = target/"routines.so"
    subprocess.run(["cc", "-shared", *sources, "-o", lib], cwd=target, check=True)
    obj = c.CDLL(str(lib))
    word = c.c_uint64
    for f, arrays in [(obj.test_scheme, 1), (obj.test_seal, 3), (obj.test_mention, 2)]:
        f.argtypes = [c.POINTER(word)]*arrays+[word, word]
        f.restype = word
    return obj


class Pool:
    def __init__(self):
        self.data = (c.c_uint64 * 512)()
        self.ids = {}

    def add(self, tag, a, b):
        key = tag << 62 | a << 31 | b
        if key not in self.ids:
            i = len(self.ids)
            self.data[2*i] = key
            self.ids[key] = i+1
        return self.ids[key]

    def fork(self, i, j):
        return self.add(2, i, j)


def check(lib, shift, extended):
    types, terms = Pool(), Pool()
    t = types.data
    names = (c.c_uint64 * 2)(ord("c"), 0)
    boolean = types.add(0, 0, 0)
    a, b = types.add(1, 1, 0), types.add(1, 2, 0)
    x, y = a, boolean
    for _ in range(22+shift):
        x, y = types.fork(x, x), types.fork(y, y)

    # These are standalone graph tests of the subroutines. A constant
    # leaf and the initial gather each cost one extra visit in seal.
    # Mention must walk the right subtree before reaching the left.
    for ok in (True, extended):
        leaf = terms.add(0, 1, y)
        assert lib.test_seal(t, terms.data, names, boolean, leaf) == ok
        pred = terms.add(0, 1, types.fork(a, y))
        assert lib.test_mention(t, terms.data, a, pred) == ok
        assert lib.test_mention(t, terms.data, b, pred) == 0
        x, y = types.fork(x, x), types.fork(y, y)
        assert lib.test_scheme(t, x, y) == ok

    # An inconsistent assignment at the far end of the walk still fails.
    assert lib.test_scheme(t, types.fork(a, x), types.fork(types.fork(boolean, boolean), y)) == 0
    assert lib.test_seal(t, terms.data, names, boolean, pred) == 0
    print("PASS: seal, mention, scheme, larger examples", "accepted" if extended else "rejected",
          "and late mismatches rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--image", type=Path)
    parser.add_argument("--visit-shift", type=int, choices=range(6), default=0)
    parser.add_argument("--long-decl", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        lib = routines(args.directory, args.image or args.directory/"intro.image", Path(work))
        check(lib, args.visit_shift, args.long_decl)


if __name__ == "__main__":
    main()
