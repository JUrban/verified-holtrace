"""Compare Candle's printed definitions against the independent HOL Light task.

The printed context is newest first. ConstSpec uses a variable on the
left of a single defining equation. TypeDefn gives the predicate and two
conversions. Rebuild the kernel's second bijection law as in fusion.ml.
Only the pinned ASCII output of the experiment is supported.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

from check_export import check_export


def require(test, message):
    if not test:
        raise ValueError(message)


def name(n):
    return str(len(n)).encode()+b":"+n


def operator(op, args):
    return b"c"+name(op)+str(len(args)).encode()+b":"+b"".join(args)


BOOL = operator(b"bool", [])


def fn(a, b):
    return operator(b"fun", [a,b])


def equality(ty):
    return b"eec1:="+fn(ty,fn(ty,BOOL))


def definition(form):
    tokens = iter(re.findall(rb"[()]|[^\s()]+", form))
    take = tokens.__next__
    variables = set()

    def expect(word):
        actual = take()
        require(actual == word, f"expected {word!r}, got {actual!r}")

    def ty():
        kind, op = take(), take()
        if kind == b"Tyvar":
            variables.add(op)
            expect(b")")
            return b"v"+name(op), None
        require(kind == b"Tyapp", "unrecognized type")
        args = []
        while (item := take()) == b"(":
            args.append(ty())
        require(item == b")", "type argument")
        return operator(op, [code for code,_ in args]), args if op == b"fun" else None

    def term():
        # Emit prefix syntax, track the type to recover the domain of a
        # type-defining predicate. The stack also handles long byte lists.
        out = bytearray()
        frames = []
        while True:
            expect(b"(")
            kind = take()
            if kind in (b"Comb", b"Abs"):
                out.extend(b"e" if kind == b"Comb" else b"f")
                frames.append((kind, None))
                continue
            require(kind in (b"Var", b"Const"), "term leaf")
            out.extend(b"d" if kind == b"Var" else b"c")
            out.extend(name(take()))
            expect(b"(")
            t = ty()
            out.extend(t[0])
            expect(b")")
            while frames:
                tag, left = frames.pop()
                if left is None:
                    frames.append((tag, t))
                    break
                expect(b")")
                if tag == b"Abs":
                    t = fn(left[0], t[0]), [left, t]
                else:
                    require(left[1] and left[1][0][0] == t[0], "application type")
                    t = left[1][1]
            else:
                return bytes(out), t

    expect(b"(")
    tag = take()
    if tag == b"ConstSpec":
        expect(b"(")
        expect(b"(")
        sym = take()
        rhs, (t, _) = term()
        expect(b")")
        expect(b")")
        prop, _ = term()
        require(prop == equality(t)+b"d"+name(sym)+t+rhs, f"unexpected ConstSpec {sym!r}")
        result = equality(t)+b"c"+name(sym)+t+rhs
        keys = ["c:"+sym.decode("ascii")]
    else:
        require(tag == b"TypeDefn", f"unexpected record {tag!r}")
        op = take()
        pred, (_, arrow) = term()
        abstract, represent = take(), take()
        require(arrow and arrow[1][0] == BOOL, "expected predicate")
        rt = arrow[0][0]
        at = operator(op, [b"v"+name(x) for x in sorted(variables)])
        r = b"d1:r"+rt
        abs_c = b"c"+name(abstract)+fn(rt,at)
        rep_c = b"c"+name(represent)+fn(at,rt)
        result = equality(BOOL)+b"e"+pred+r+equality(rt)+b"e"+rep_c+b"e"+abs_c+r+r
        keys = ["t:"+op.decode(), "c:"+abstract.decode(), "c:"+represent.decode()]
    expect(b")")
    require(next(tokens, None) is None, "trailing tokens")
    return keys, hashlib.sha256(result).hexdigest()


def compare(data, manifest, goal):
    require(hashlib.sha256(goal).hexdigest() == manifest["goal_sha256"], "unexpected goal")
    # Candle buffers Kernel.print_thm and the REPL separately on stdout.
    # A single final prompt can interrupt a token in the printed context.
    prompt = b"EXPORT_OK\nval it = (): unit\n# "
    i = data.find(prompt)
    require(i > data.find(b"REPLAY_OK\n") >= 0 and data.find(prompt,i+1) == -1, "unexpected REPL trailer")
    data = data.replace(prompt, b"", 1)
    selected = check_export(data, goal)
    required = {row["symbols"][0]:row for row in manifest["required"]}
    seen, order, ops = set(), [], []
    constants = 0
    for start in re.finditer(rb"^\((ConstSpec|TypeDefn)\b", data, re.M):
        end = data.find(b"\n\n", start.start())
        require(end > start.start(), "incomplete context update")
        keys, value = definition(data[start.start():end])
        require(not seen.intersection(keys), f"duplicate symbol {keys}")
        seen.update(keys)
        if keys[0].startswith("t:"):
            ops.append(keys[0][2:])
        else:
            constants += 1
        if keys[0] in required:
            pin = required[keys[0]]
            require(keys == pin["symbols"] and value == pin["typed_sha256"],
                    f"declaration mismatch {keys} at pin {pin['pin']}")
            order.append(pin["pin"])
    require(ops[::-1] == list(manifest["operators"])[1:], "subset order")
    require(order[::-1] == list(range(1, manifest["pins"]+1)), "pin order")
    return dict(pins=len(order), subsets=len(ops), constants=constants,
                exported_sha256=hashlib.sha256(selected).hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("log", type=Path)
    cli.add_argument("prefix", type=Path)
    args = cli.parse_args()
    print(json.dumps(compare(args.log.read_bytes(), json.loads(args.prefix.with_suffix(".json").read_text()),
                             args.prefix.with_suffix(".goal").read_bytes()), indent=2))
