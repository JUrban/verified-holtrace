"""Read the independent task back without using the recorder, encoder or trace.

Invert the 16-bit words to typed kernel syntax. Check the dependency graph
and optionally emit the original syntax of a pin for detailed inspection.
"""
import argparse
from array import array
import hashlib
import json
from pathlib import Path
import re
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
BOOL = b"c4:bool0:"
FUN = b"c3:fun2:"


def require(test, message):
    if not test:
        raise ValueError(message)


def string(s):
    return str(len(s)).encode()+b":"+s.encode("ascii")


def decode(words, ops):
    pos = 0
    refs = set()

    def take():
        nonlocal pos
        pos += 1
        return words[pos-1]

    def name():
        s = bytearray()
        while True:
            x = take()
            require(x < 512 and 32 < x % 256 < 127, "invalid identifier")
            s.append(x%256)
            if x >= 256:
                return s.decode("ascii")

    def ty():
        h = take()
        if h == 516:
            return BOOL
        if h == 517:
            return b"v"+string(name())
        require(h == 518, "raw Ind outside operator encoding")
        if words[pos] != 519:
            return FUN+ty()+ty()
        # A type application starts with Fun Ind (Fun (ht_stamp k) args).
        require(take() == 519 and take() == 518, "missing operator")
        k = 0
        while words[pos] == 518:
            require(take() == 518 and take() == 516, "bad stamp")
            k += 1
        require(take() == 516, "bad stamp terminator")
        op = ops[k]
        if k:
            refs.add("t:"+op)
        args = []
        while words[pos] == 518:
            take()
            args.append(ty())
        require(take() == 516, "bad argument terminator")
        return b"c"+string(op)+str(len(args)).encode()+b":"+b"".join(args)

    data = bytearray()
    pending = 1
    while pending:
        tag = take()
        if tag in (514, 515):
            pending += 1
            data.extend(b"e" if tag == 514 else b"f")
            continue
        pending -= 1
        if tag == 512:
            n = name()
            require(len(n) > 1 and n[0] in "cv", "unknown variable class")
            if n[0] == "c":
                refs.add("c:"+n[1:])
            data.extend((b"c" if n[0] == "c" else b"d")+string(n[1:])+ty())
        elif tag == 513:
            a = ty()
            data.extend(b"c1:="+FUN+a+FUN+a+BOOL)
        else:
            require(tag == 520, "bad leaf")
            a = ty()
            data.extend(b"c1:@"+FUN+FUN+a+BOOL+a)
    require(pos == len(words), "unused words")
    return bytes(data), refs


def inspect(task, manifest, goal, dump=None):
    require(sys.byteorder == "little" and array("H").itemsize == 2, "expected x86-64")
    ops = {n:s for s,n in manifest["operators"].items()}
    require(len(ops) == len(manifest["operators"]) and ops[0] == "ind"
            and ops[1] == "prod" and ops[2] == "num", "bad type indices")
    expected = (ROOT/"benchmark/candle/expected.ml").read_text()
    axioms = {k:json.loads(v).encode("ascii")
              for k,v in re.findall(r'^let (\w+) = (".*");;$', expected, re.M)}
    refs = set()
    tokens = (ROOT/"tests/typed.tokens").read_text().splitlines()[-3:]
    for k,line in zip(("eta","select_axiom","infinity"),tokens,strict=True):
        t, dependencies = decode(array("H", map(int, line.split())), ops)
        require(t == axioms[k], f"unexpected {k}")
        refs.update(dependencies)
    rows = manifest["required"]
    owner = {}
    raw = {}
    with task.open("rb") as f:
        tag, count = struct.unpack("<8sQ", f.read(16))
        require(tag == b"HTTASK01" and count == manifest["pins"] == len(rows), "bad header")

        def read(n, sha):
            require(struct.unpack("<Q",f.read(8))[0] == n, "length mismatch")
            data = f.read(2*n)
            require(hashlib.sha256(data).hexdigest() == sha, "vector digest mismatch")
            return decode(memoryview(data).cast("H"), ops)

        actual, deps = read(manifest["goal_words"], manifest["vector_sha256"])
        require(actual == goal and hashlib.sha256(actual).hexdigest() == manifest["goal_sha256"],
                "wrong typed goal")
        refs.update(deps)
        for i,row in enumerate(rows,1):
            t, deps = read(row["words"], row["vector_sha256"])
            keys = set(row["symbols"])
            require(keys and keys <= deps and not keys.intersection(owner) and row["pin"] == i,
                    f"invalid declaration {i}")
            require(sorted({owner[x] for x in deps-keys}) == row["uses"], f"dependency mismatch {i}")
            require(hashlib.sha256(t).hexdigest() == row["typed_sha256"], f"typed digest mismatch {i}")
            owner.update(dict.fromkeys(keys, i))
            raw[row["symbols"][0]] = t
        require(not f.read(1), "trailing bytes")
    live = {owner[x] for x in refs}
    require(sorted(live) == manifest["roots"], "root mismatch")
    for row in reversed(rows):
        require(row["pin"] in live, "unreachable pin")
        live.update(row["uses"])
    if dump:
        sys.stdout.buffer.write(raw[dump]+b"\n")
    else:
        print(f"Decoded the exact goal, three axioms and {count} typed declarations. All dependencies match.")
    return raw


def expression(data):
    # Types have already been checked against the recorder. Read just
    # the application tree for the small executable part of the task.
    from machine_task import Syntax
    parser = Syntax(data)
    parser.i = 0
    tokens = []
    while parser.i < len(data):
        tag = parser.tag()
        if tag in "ef":
            tokens.append(tag)
        else:
            tokens.append((("v:" if tag == "d" else "")+parser.string(),))
            parser.ty()
    stack = []
    for t in reversed(tokens):
        if t == "e":
            stack.append(stack.pop()+(stack.pop(),))
        elif t == "f":
            stack.append(("lambda", stack.pop()[0], stack.pop()))
        else:
            stack.append(t)
    (eq,lhs,rhs), = stack
    require(eq == "=", "expected an equation")
    return lhs[0],rhs


def check_image(raw, image):
    # Evaluate only the named byte-list expressions in ht_start_entry
    # and ht_start_args. The aliases and list order come from the pins.
    from functools import lru_cache

    @lru_cache(None)
    def rhs(n):
        lhs, body = expression(raw["c:"+n])
        require(lhs == n, "unexpected equation")
        return body

    primitives = {
        "_0": 0, "BIT0": lambda x: 2*x, "BIT1": lambda x: 2*x+1,
        "NUMERAL": lambda x:x, "word": lambda x:x,
        "NIL": b"", "APPEND": lambda x,y: x+y,
        "list_of_seq": lambda f,n: bytes(map(f,range(n))),
        "<=": lambda x,y:x<=y, "=": lambda x,y:x==y,
        "/\\": lambda x,y:x and y, "\\/": lambda x,y:x or y,
        "-": lambda x,y:max(x-y,0), "COND": lambda b,x,y:x if b else y,
    }

    def run(t, env):
        head, *args = t
        if head == "lambda":
            x, body = args
            return lambda arg:run(body, {**env,x:arg})
        if head == "CONS":
            seq = bytearray()
            while t[0] == "CONS":
                seq.append(run(t[1],env))
                t = t[2]
            return bytes(seq)+run(t,env)
        if head in primitives:
            f = primitives[head]
            return f(*(run(x,env) for x in args)) if args else f
        f = env[head] if head in env else run(rhs(head), {})
        for x in args:
            f = f(run(x,env))
        return f

    if "c:ht_start_entry" in raw:
        chunks = [("ht_start_data", ("ht_start_data",)),
                  ("ht_startup_mc", ("ht_startup_mc",)),
                  ("ht_typed_program ht_ten_tail", ("ht_typed_program", ("ht_ten_tail",)))]
    else:
        chunks = [("ht_frame_mc", ("ht_frame_mc",))]
    pos = 0
    for desc,t in chunks:
        part = run(t,{})
        require(image[pos:pos+len(part)] == part, f"wrong bytes for {desc}")
        print(f"[{pos},{pos+len(part)}) {desc}")
        pos += len(part)
    require(pos == len(image), "extra image bytes")
    print(f"{pos} bytes matched, SHA-256 {hashlib.sha256(image).hexdigest()}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("prefix", type=Path)
    cli.add_argument("--image", type=Path, help="compare pinned bytes with a raw image")
    cli.add_argument("--dump", help="emit one typed equation or law, e.g. c:x86 or t:prod")
    a = cli.parse_args()
    manifest = json.loads(a.prefix.with_suffix(".json").read_text())
    task = a.prefix.with_suffix(".task")
    with task.open("rb") as f:
        require(hashlib.file_digest(f, "sha256").hexdigest() == manifest["task_sha256"], "task digest")
    raw = inspect(task, manifest, a.prefix.with_suffix(".goal").read_bytes(), a.dump)
    if a.image:
        check_image(raw, a.image.read_bytes())
