"""Inspect a deep numeral in an ATG claim. Expects the checked, pruned files.

This measures raw term slots. It assumes that the named store has one
entry per slot. This need not hold for other files. The engine's own
traversal is measured separately.
"""
import argparse
import mmap
import re
from array import array

SPECIAL = b"!@#$%^&*()"
TOKEN = re.compile(rb"[!@#$%^&*()]|-?[0-9A-V]+")


def index(token, count):
    if token in SPECIAL:
        return count - 1 - SPECIAL.index(token)
    return int(token, 32) + (count if token.startswith(b"-") else 0)


def inspect(data, claim):
    # These traces are under 4 GiB. Keep offsets, then decode only the
    # subgraph below the new abstraction at the specified claim.
    offsets = array("I")
    left = claim
    binders = []
    pos = 0
    while line := data.readline():
        if line[0] in b"cdef":
            if line[0] == ord("f"):
                binders.append(len(offsets))
            offsets.append(pos)
        elif line[0] == ord("t"):
            left -= 1
            if left == 0:
                break
            binders.clear()
        pos += len(line)
    if left:
        raise ValueError("claim not found")

    def read(i):
        data.seek(offsets[i])
        return data.readline()

    def children(i):
        return [index(tok, i) for tok in TOKEN.findall(read(i), 1)[1:]]

    def name(i):
        line = read(i)
        if line[0] not in b"cd":
            return b""
        return line[TOKEN.match(line, 1).end():-1].lstrip(b" ")

    def numeral(i, depth, variable):
        digits = []
        while data[offsets[i]] == ord("e"):
            op, i = children(i)
            digit = name(op)
            if digit not in (b"BIT0", b"BIT1"):
                return
            digits.append((op, digit))
        if name(i) != b"_0" or len(digits) < 1000:
            return
        value = int(b"".join(d[-1:] for _, d in reversed(digits)), 2)
        # One frame for the NUMERAL application, one per digit application
        # through the last mask hit, then one for the matching atom.
        atoms = digits + [(i, b"_0")]
        hits = [(min(j, len(digits)), op, d)
                for j, (op, d) in enumerate(atoms, 1) if op % 32 == variable % 32]
        if not hits:
            return
        level, op, d = max(hits)
        # A power of ten has exactly as many trailing binary zeroes as
        # its decimal exponent. Compare the entire integer, bit for bit.
        exp = (value & -value).bit_length() - 1
        power = f"10^{exp}" if value and value == 10**exp else "other"
        print(f"claim {claim}, {len(offsets)} term slots")
        print(f"digits {len(digits)}, value {power}")
        print(f"one-based slots {name(variable)!r} {variable+1}, {d!r} {op+1}, "
              f"both mod 32 = {(op+1) % 32}")
        print(f"frames on this path: {depth} + 1 + {level} + 1 = {depth+level+2}")
        return True

    for binder in binders:
        variable, body = children(binder)
        # Children have smaller slot numbers. Propagate longest distances
        # in that order. A lambda's binder is not a child of its projection.
        reach = {body}
        todo = [body]
        edges = {}
        while todo:
            i = todo.pop()
            tag = data[offsets[i]]
            if tag in b"ef":
                edges[i] = children(i)[int(tag == ord("f")):]
                for j in edges[i]:
                    if j not in reach:
                        reach.add(j)
                        todo.append(j)
        depth = {body: 0}
        for i in sorted(edges, reverse=True):
            kids = edges[i]
            if len(kids) == 2 and name(kids[0]) == b"NUMERAL":
                if numeral(kids[1], depth[i], variable):
                    return
            for j in kids:
                depth[j] = max(depth.get(j, 0), depth[i] + 1)
    raise ValueError("no large numeral with a matching mask bit at this claim")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof")
    parser.add_argument("claim", type=int)
    args = parser.parse_args()
    with open(args.proof, "rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        inspect(data, args.claim)
