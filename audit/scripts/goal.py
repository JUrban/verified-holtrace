#!/usr/bin/env python3
"""Encode an independent named Model term as a little-endian prefix stream."""
import argparse
import json
from pathlib import Path
import struct


def name_tokens(name):
    if not isinstance(name, str) or not name or not all(32 <= ord(ch) <= 126 for ch in name):
        raise ValueError(f"expected a nonempty printable ASCII name, got {name!r}")
    return [ord(c) for c in name[:-1]] + [256 + ord(name[-1])]


def type_tokens(ty):
    match ty:
        case "bool":
            return [516]
        case "ind":
            return [519]
        case ["Tyvar", name]:
            return [517] + name_tokens(name)
        case ["Fun", dom, cod]:
            return [518] + type_tokens(dom) + type_tokens(cod)
    raise ValueError(f"invalid type {ty!r}")


def term_tokens(term):
    match term:
        case ["Var", name, ty]:
            return [512] + name_tokens(name) + type_tokens(ty)
        case ["Equal", ty]:
            return [513] + type_tokens(ty)
        case ["Select", ty]:
            return [520] + type_tokens(ty)
        case ["Comb", f, x]:
            return [514] + term_tokens(f) + term_tokens(x)
        case ["Abs", name, ty, body]:
            return [515] + term_tokens(["Var", name, ty]) + term_tokens(body)
    raise ValueError(f"invalid term {term!r}")


def encode(term):
    words = term_tokens(term)
    return struct.pack(f"<{len(words)}H", *words)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("term", type=Path)
    cli.add_argument("output", type=Path)
    args = cli.parse_args()
    args.output.write_bytes(encode(json.loads(args.term.read_text())))
