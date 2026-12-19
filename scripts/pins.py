#!/usr/bin/env python3
"""Emit the C adapter's read-only representation of a checked context."""
from pathlib import Path
import sys


def array(ty, name, nums):
    if not nums or min(nums) < 0 or max(nums) > (255 if ty == "uint8_t" else 65535):
        raise ValueError(f"invalid {name} vector")
    return f"static const {ty} {name}[] = {{" + ",".join(map(str, nums)) + "};"


def pins(source, limit=None, allow_aux=False):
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
            if allow_aux and j and not rows[i + 1] and not rows[i + 2]:
                triple.extend(["0", "0"])
                continue
            result.append(array("uint16_t" if j else "uint8_t", name, nums))
            triple.extend([name, str(len(nums))])
        entries.append("    {" + ", ".join(triple) + "},")
    result.append("static const struct ht_pin ht_pins[] = {")
    return "\n".join(result + entries + ["};", ""])


if __name__ == "__main__":
    source = Path(sys.argv[1]).read_text()
    if sys.argv[3:] == ["--classical"]:
        eta, choice = source.splitlines()
        output = "".join(array("uint16_t", name, list(map(int, words.split()))) + "\n"
                         for name, words in (("ht_eta", eta), ("ht_select", choice)))
    elif sys.argv[3:] == ["--typed"]:
        names = ["ht_box", "ht_prime", "ht_fermat", "ht_eta", "ht_select", "ht_infinity"]
        rows = source.splitlines()
        if len(rows) != len(names):
            raise ValueError("expected three goals and three axiom vectors")
        output = "".join(array("uint16_t", name, list(map(int, words.split()))) + "\n"
                         for name, words in zip(names, rows))
    elif sys.argv[3:] == ["--framer"]:
        output = array("uint16_t", "ht_framer", list(map(int, source.split()))) + "\n"
    elif sys.argv[3:] == ["--anchors"]:
        rows = [list(map(int, row.split())) for row in source.splitlines()]
        if len(rows) != 26:
            raise ValueError("expected 26 FLT declarations")
        output = "".join(array("uint16_t", f"ht_anchor_{i}", words) + "\n"
                         for i, words in enumerate(rows))
        output += "static const struct vector ht_required[] = {\n"
        output += "".join(f"    {{ht_anchor_{i}, {len(words)}}},\n"
                          for i, words in enumerate(rows))
        output += "};\n"
    elif sys.argv[3:] == ["--aux"]:
        output = pins(source, allow_aux=True)
    else:
        count = int(sys.argv[3]) if len(sys.argv) > 3 else None
        output = pins(source, count)
    Path(sys.argv[2]).write_text(output)
