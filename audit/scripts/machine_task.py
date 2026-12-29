"""Build the separate task from the HOL Light declaration recorder, without a trace.

For each constant store its defining equation. For each introduced type store
the second bijection law, which contains both conversions and the predicate.
Dependencies include the types of *all* leaves, even bound variables. Keep
the original operator numbers, including gaps for unused subset types.
"""
from array import array
import argparse
from dataclasses import dataclass
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import struct
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(s):
    return hashlib.sha256(s).hexdigest()


class Syntax:
    """Read the length-prefixed identity.ml grammar. Terms can be very deep."""

    def __init__(self, line):
        self.data = line
        self.i = 1

    def count(self):
        j = self.data.index(b":", self.i)
        raw = self.data[self.i:j]
        self.i = j + 1
        require(raw.isdigit(), "bad length")
        return int(raw)

    def string(self):
        n = self.count()
        self.i += n
        require(self.i <= len(self.data), "short name")
        return self.data[self.i-n:self.i].decode("ascii")

    def tag(self):
        i = self.i
        self.i += 1
        return chr(self.data[i])

    def ty(self):
        tag = self.tag()
        name = self.string()
        if tag == "v":
            return name, None
        require(tag == "c", "bad type")
        return name, tuple(self.ty() for _ in range(self.count()))

    def term(self, type_code):
        refs = set()
        words = array("H")
        pending = 1
        lhs = None
        while pending:
            tag = self.tag()
            if tag in ("e", "f"):
                pending += 1
                words.append(514 if tag == "e" else 515)
                continue
            require(tag in ("c", "d"), "bad term")
            pending -= 1
            name, ty = self.string(), self.ty()
            if tag == "c" and name == "=":
                key, args = ty
                require(key == "fun" and len(args) == 2 and
                        args[1] == ("fun", (args[0], ("bool", ()))), "bad equality")
                words.append(513)
                ty = args[0]
            elif tag == "c" and name == "@":
                key, args = ty
                require(key == "fun" and len(args) == 2 and
                        args[0] == ("fun", (args[1], ("bool", ()))), "bad choice")
                words.append(520)
                ty = args[1]
            else:
                if tag == "c":
                    refs.add("c:"+name)
                    if lhs is None:
                        lhs = name
                words.append(512)
                words.extend(name_code(("c" if tag == "c" else "v")+name))
            encoded, dependencies = type_code(ty)
            words.extend(encoded)
            refs.update(dependencies)
        require(self.i == len(self.data), "trailing characters")
        return lhs, words.tobytes(), refs


@lru_cache(maxsize=65536)
def name_code(name):
    raw = name.encode("ascii")
    require(raw and min(raw) > 32 and max(raw) < 127, "invalid identifier")
    return (*raw[:-1], 256+raw[-1])


def encoder(ops):
    # ht_encode_type, ht_tyapp, ht_stamp and ht_tyargs, then ht_expected_type.
    @lru_cache(maxsize=65536)
    def encode(ty):
        n, args = ty
        if args is None:
            return (517, *name_code(n)), frozenset()
        if n == "bool":
            require(args == (), "bool arity")
            return (516,), frozenset()
        if n == "fun":
            require(len(args) == 2, "fun arity")
            a, x = encode(args[0])
            b, y = encode(args[1])
            return (518, *a, *b), x | y
        k = ops[n]
        words = [518, 519, 518] + [518, 516]*k + [516]
        deps = set() if n == "ind" else {"t:"+n}
        for arg in args:
            code, refs = encode(arg)
            words.append(518)
            words.extend(code)
            deps.update(refs)
        words.append(516)
        return tuple(words), frozenset(deps)
    return encode


def origin(path):
    # Remove absolute paths and temporary build directory names. Preserve
    # the distinction between specialized proof files and their templates.
    path = Path(path).resolve().as_posix()
    for marker, directory in (("/build/s2n-bignum/", "s2n-bignum/"),
                              ("/build/outer-proof/", "build/outer-proof/"),
                              ("/proof/", "proof/"), ("/hol/", "hol-light/"),
                              ("/build/hol-light/", "hol-light/")):
        if marker in path:
            return directory + path.rsplit(marker, 1)[1]
    if path.endswith(("/build/modelset.ml", "/build/semantics.ml")):
        return "build/" + Path(path).name
    raise ValueError(f"unrecognized declaration origin {path}")


@dataclass
class Entry:
    name: str
    source: str
    symbols: list
    uses: list
    code: bytes
    term: bytes


def read(path, source_name=origin):
    require(sys.byteorder == "little" and array("H").itemsize == 2, "expected x86-64")
    ops = {"ind": 0}
    type_code = encoder(ops)
    owners = {}
    entries = []
    axioms = []
    roots = set()
    goal = None
    with path.open("rb") as f:
        for i, line in enumerate(f, 1):
            require(goal is None and line.endswith(b"\n"), f"unexpected line {i}")
            kind = chr(line[0])
            require(kind in "CAXG", "unknown declaration")
            row = Syntax(line[:-1])
            if kind in "CA":
                require(not axioms, "declaration after axiom list")
                source = source_name(row.string())
            if kind == "A":
                op, abstract, represent = [row.string() for _ in range(3)]
                require(op not in ops, "duplicate type")
                ops[op] = {"prod": 1, "num": 2}.get(op, 2+len(ops))
            term = row.data[row.i:]
            lhs, code, refs = row.term(type_code)
            if kind in "XG":
                if kind == "X":
                    axioms.append(code)
                else:
                    goal = term, code
                roots.update(owners[r] for r in refs)
                continue
            require(term.startswith(b"eec1:="), "expected definitional equality")
            if kind == "C":
                require(lhs is not None, "missing constant")
                keys = ["c:"+lhs]
            else:
                keys = ["t:"+op, "c:"+abstract, "c:"+represent]
            require(set(keys) <= refs, f"missing symbol in {keys}")
            uses = sorted({owners[r] for r in refs.difference(keys)})
            for key in keys:
                require(key not in owners, f"duplicate symbol {key}")
                owners[key] = len(entries)
            entries.append(Entry(keys[0], source, keys, uses, code, term))
    expected = Path(__file__).resolve().parents[1] / "tests/typed.tokens"
    standard = [array("H", map(int, s.split())).tobytes() for s in expected.read_text().splitlines()[-3:]]
    require(goal and axioms == standard, "missing goal or unexpected axiom policy")
    live = set(roots)
    for i in reversed(range(len(entries))):
        if i in live:
            live.update(entries[i].uses)
    return ops, entries, roots, live, goal


def generate(path, prefix):
    ops, entries, roots, live, (target, goal) = read(path)
    index = {x:i+1 for i, x in enumerate(sorted(live))}
    rows = []
    with prefix.with_suffix(".task").open("wb") as out:
        out.write(b"HTTASK01")
        out.write(struct.pack("<QQ", len(live), len(goal)//2))
        out.write(goal)
        for i in sorted(live):
            e = entries[i]
            out.write(struct.pack("<Q", len(e.code)//2))
            out.write(e.code)
            rows.append(dict(pin=index[i], symbols=e.symbols, source=e.source,
                             uses=[index[n] for n in e.uses], words=len(e.code)//2,
                             typed_sha256=digest(e.term), vector_sha256=digest(e.code)))
    prefix.with_suffix(".goal").write_bytes(target)
    with prefix.with_suffix(".task").open("rb") as f:
        task_digest = hashlib.file_digest(f, "sha256").hexdigest()
    result = dict(operators=ops, declarations=len(entries),
                  roots=sorted(index[n] for n in roots), pins=len(live), goal_words=len(goal)//2,
                  goal_sha256=digest(target), vector_sha256=digest(goal),
                  task_sha256=task_digest,
                  required=rows)
    prefix.with_suffix(".json").write_text(json.dumps(result, indent=2)+"\n")
    print(f"{len(rows)} pins from {len(entries)} declarations, {len(ops)-1} subset types, "
          f"{len(goal)//2} goal words, task {result['task_sha256']}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("raw", type=Path)
    cli.add_argument("prefix", type=Path)
    args = cli.parse_args()
    generate(args.raw, args.prefix)
