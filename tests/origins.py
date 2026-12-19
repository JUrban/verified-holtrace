"""Compare the ordered projection data of two complete checker processes."""
from hashlib import sha256
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def compare(target, path, prefix):
    env = dict(os.environ, HT_DUMP="1")
    description = "with 26 declaration checks" if target == "fermat" else "in trace context"
    verdict = f"accepted {target} statement {description}\n".encode()
    with tempfile.TemporaryFile(dir="build") as stored:
        subprocess.run([f"build/{prefix}-control", target, path], env=env, stdout=stored, check=True)
        size = stored.tell()
        stored.seek(0)
        filled, n = struct.unpack("<QQ", stored.read(16))
        if size != 16+4*filled+12*n+len(verdict):
            raise ValueError(f"{path}: truncated graph")
        if target == "fermat" and (filled, n) != (212606319, 274946835):
            raise ValueError("unexpected Fermat projection")
        if target == "box":
            # p (1) and q (33) share a mask bit. Closing g p (3) over q
            # must leave 3 in the first lambda. Closing over p must
            # instead emit g applied to bound index zero (36).
            ids = struct.unpack(f"<{filled}I", stored.read(4*filled))
            masks = struct.unpack(f"<{n}I", stored.read(4*n))
            keys = struct.unpack(f"<{n}Q", stored.read(8*n))
            assert masks[0] == masks[32] == 2 and masks[2] == 6
            assert ids[33:35] == (34, 37)
            assert keys[33] & 0x7fffffff == 3 and keys[36] & 0x7fffffff == 36
            assert keys[34] == 0 and keys[35] & 0x7fffffff == 35
        stored.seek(-len(verdict), os.SEEK_END)
        assert stored.read() == verdict
        stored.seek(0)
        digest = sha256()
        with subprocess.Popen([f"build/{prefix}-direct", target, path], env=env,
                              stdout=subprocess.PIPE) as child:
            while data := stored.read(4 << 20):
                other = child.stdout.read(len(data))
                if other != data:
                    child.kill()
                    raise ValueError(f"{path}: graph mismatch in block at {stored.tell()-len(data)}")
                digest.update(data)
            if child.stdout.read(1) or child.wait():
                raise ValueError(f"{path}: trailing data or failure")
    print(path, filled, n, size, digest.hexdigest(), flush=True)


if __name__ == "__main__":
    prefix = "origin"
    if "--mask" in sys.argv:
        sys.argv.remove("--mask")
        prefix = "mask"
    if sys.argv[1:] == ["--fermat"]:
        compare("fermat", Path("build/fermat-pruned.50"), prefix)
    elif sys.argv[1:]:
        sys.exit("use --fermat or no arguments")
    else:
        compare("box", Path("tests/box-collision.50"), prefix)
        compare("prime", Path("build/prime.50"), prefix)
