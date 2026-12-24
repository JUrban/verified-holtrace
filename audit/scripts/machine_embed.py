"""Lay out a precomputed independent task for the typed launcher's vectors."""
from pathlib import Path
import struct
import sys


def header(path):
    size = path.stat().st_size
    with path.open("rb") as f:
        magic, count = struct.unpack("<8sQ", f.read(16))
        if magic != b"HTTASK01" or not 1 <= count <= 8192:
            raise ValueError("invalid task header")

        def vector():
            n, = struct.unpack("<Q", f.read(8))
            offset = f.tell()
            if not n or f.seek(n*2, 1) > size:
                raise ValueError("invalid task vector")
            return f"{{ht_machine_blob + {offset//2}, {n}}}"

        print("extern const uint16_t ht_machine_blob[];")
        print("static const struct vector ht_machine_goal = " + vector() + ";")
        print("static const struct vector ht_machine_pins[] = {")
        for _ in range(count):
            print("    " + vector() + ",")
        print("};")
        if f.tell() != size:
            raise ValueError("trailing data")


if __name__ == "__main__":
    header(Path(sys.argv[1]))
