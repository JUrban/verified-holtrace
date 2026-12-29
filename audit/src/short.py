"""Propose the 1-based backward offsets for the ten HOLTrace shortcuts."""
from pathlib import Path
import sys

table = bytearray(256)
for i, octet in enumerate(b'!@#$%^&*()', 1):
    table[octet] = i
Path(sys.argv[1]).write_bytes(table)
