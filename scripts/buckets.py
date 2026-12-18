"""Specialize the hash shift and its HOL definition in a private build tree."""
from pathlib import Path
import sys


def specialize(root, width):
    if not 1 <= width < 24:
        raise ValueError("use the unmodified tree for the default width of 24")
    shift = 64 - width
    for fn, changes in {
        'src/bind.S': [('high 24 bits', f'high {width} bits'), ('shr $40,', f'shr ${shift},')],
        'proof/bind.ml': [('0xe8;0x28;', f'0xe8;0x{shift:02x};'),
                          ('7c15) k) 40)', f'7c15) k) {shift})')],
        'tests/node.c': [('mult*k >> 40', f'mult*k >> {shift}')],
        'benchmark/intern.c': [('7c15) >> 40', f'7c15) >> {shift}')],
    }.items():
        path = root / fn
        source = path.read_text()
        for before, after in changes:
            if source.count(before) != 1:
                raise ValueError(f"{path}: missing or ambiguous {before!r}")
            source = source.replace(before, after)
        path.write_text(source)


if __name__ == "__main__":
    specialize(Path.cwd(), int(sys.argv[1]))
