#!/usr/bin/env python3
"""Emit the C adapter's read-only representation of a checked context."""
from pathlib import Path
import sys


def array(ty, name, nums):
    if not nums or min(nums) < 0 or max(nums) > (255 if ty == "uint8_t" else 65535):
        raise ValueError(f"invalid {name} vector")
    return f"static const {ty} {name}[] = {{" + ",".join(map(str, nums)) + "};"


def pins(source, limit=None):
    rows = [list(map(int, row.split())) for row in source.splitlines()]
    if not rows or len(rows) % 3 != 1:
        raise ValueError("expected a goal and triples of name, declaration and claim")
    if limit is not None:
        if limit < 0 or len(rows) < 1+3*limit:
            raise ValueError("invalid pinned prefix length")
        rows = rows[:1+3*limit]
    result = [array("uint16_t", "ht_pin_goal", rows[0])]
    entries = []
    for i in range(1, len(rows), 3):
        triple = []
        for j in range(3):
            name = f"ht_pin_{i+j}"
            nums = rows[i+j]
            result.append(array("uint16_t" if j else "uint8_t", name, nums))
            triple.extend([name, str(len(nums))])
        entries.append("    {" + ", ".join(triple) + "},")
    result.append("static const struct ht_pin ht_pins[] = {")
    return "\n".join(result + entries + ["};", ""])


if __name__ == "__main__":
    count = int(sys.argv[3]) if len(sys.argv) > 3 else None
    Path(sys.argv[2]).write_text(pins(Path(sys.argv[1]).read_text(), count))
