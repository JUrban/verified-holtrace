"""Exercise the actual embedded close routine with a deliberately tiny budget."""
import argparse
import ctypes as c
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with the replay's mask_close.o and intro.image")
    parser.add_argument("--long-close", action="store_true")
    parser.add_argument("--image", type=Path, help="override path to intro.image")
    args = parser.parse_args()
    base = args.directory
    obj = base/"mask_close.o"
    with tempfile.TemporaryDirectory() as work:
        code = Path(work)/"close.bin"
        lib = Path(work)/"close.so"
        subprocess.run(["objcopy", "-O", "binary", "-j", ".text", obj, code], check=True)
        if (args.image or base/"intro.image").read_bytes().count(code.read_bytes()) != 1:
            raise RuntimeError("close routine does not match the streaming image")
        subprocess.run(["cc", "-shared", obj, "-o", lib], check=True)
        close = c.CDLL(str(lib)).ht_close_code
        word = c.c_uint64
        close.argtypes = [c.POINTER(word), word, word, word, word]
        close.restype = word

        # A mask collision at every node. The same two children share
        # their ID. Closing variable 33 leaves the whole tree unchanged,
        # so the direct projection path never allocates.
        n = 16
        nodes = (word * (2*n))()
        masks = (c.c_uint32 * (n+1))()
        nodes[0] = 1 << 31
        masks[1] = 2
        for i in range(1, n):
            nodes[2*i] = (2 << 62) | (i << 31) | i
            masks[i+1] = 2
        visits = (1 << n) - 1
        for frames, fuel in [(n, 0), (n, visits-1), (n, visits), (n-1, visits)]:
            pool = (word * 9)(c.addressof(nodes), n, n, 0, c.addressof(masks), 0, 0, 0, fuel)
            result = close(pool, n, 33, 0, frames)
            ok = frames >= n and (args.long_close or fuel >= visits)
            assert result == (n if ok else 0), (frames, fuel, result)
            if args.long_close:
                assert pool[8] == fuel
            elif ok:
                assert pool[8] == 0
            print(f"frames={frames} initial={fuel} final={pool[8]} result={result}")


if __name__ == "__main__":
    main()
