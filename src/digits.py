"""Generate proposed classification data for ht_scan32. HOL checks every entry."""
from pathlib import Path
import sys

table = bytearray([32] * 256)
for i, octet in enumerate(b'0123456789ABCDEFGHIJKLMNOPQRSTUV'):
    table[octet] = i
Path(sys.argv[1]).write_bytes(table)
