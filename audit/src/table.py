"""Generate proposed DFA data. The proof process checks every row."""
from pathlib import Path
import sys

header = (b'HOLTrace 1\nb0bool\nb2!!fun\nb2@!fun\nc!=\nd#p\ne@@!\ne#!@\n'
          b'f@##\ne#!$\ne@^!\ne#!^\n')
edges = [(2, header, 3), (3, b'U&\nt&&\n', 4), (3, b'R&\nt%\n', 5),
         (4, b'Z!!\nt%\n', 5), (5, b'V!!\nt%\n', 5), (5, b'B#\nt!\n', 6),
         (6, b'V!@\nt!\n', 1)]

table = bytearray(256 * 256)
fresh = 7
for state, record, dest in edges:
    for i, octet in enumerate(record):
        index = 256 * state + octet
        if table[index]:
            raise ValueError('duplicate edge')
        if i == len(record) - 1:
            table[index] = dest
        else:
            table[index] = fresh
            fresh += 1
        state = table[index]
Path(sys.argv[1]).write_bytes(table)
