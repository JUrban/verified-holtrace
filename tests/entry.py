"""Linux/GDB regression for the typed target entry conditions.

Stop at the first instruction of ht_inference in the linked ELF. This is
a test of one launch, independent of the HOL proof and timed runs.
"""
from pathlib import Path
import os
import subprocess
import sys


def poison(gdb):
    """Stop before the startup instructions and corrupt every destination."""
    pc = int(gdb.parse_and_eval("$rip"))
    ctx = int(gdb.parse_and_eval("$rdx"))
    inferior = gdb.selected_inferior()
    image = Path(os.environ["HT_ELF"]+".image").read_bytes()
    assert len(image) == 515+125+25981
    assert bytes(inferior.read_memory(pc-515, len(image))) == image

    def pointer(offset):
        return int.from_bytes(inferior.read_memory(ctx+offset, 8), "little")

    for addr, n in [(ctx+40, 8), (ctx+144, 8), (ctx+464, 16),
                    (pointer(32), 32), (pointer(56), 8), (pointer(456), 32)]:
        assert bytes(inferior.read_memory(addr, n)) == bytes(n)
        inferior.write_memory(addr, bytes([0xa5])*n)
    print("STARTUP_POISONED")


def audit(gdb, extra_regions=(), suffix=b""):
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")

    def reg(name):
        return int(gdb.parse_and_eval("$" + name)) % 2**64

    mem = os.open(f"/proc/{gdb.selected_inferior().pid}/mem", os.O_RDONLY)
    chunk = 4 << 20
    zeros = bytes(chunk)

    def read(addr, n):
        b = os.pread(mem, n, addr)
        assert len(b) == n
        return b

    def words(addr, n):
        return list(memoryview(read(addr, 8*n)).cast("Q"))

    def clear(addr, n):
        for i in range(0, n, chunk):
            length = min(chunk, n-i)
            assert read(addr+i, length) == zeros[:length], (hex(addr), i)

    def tokens(name):
        return [list(map(int, row.split())) for row in
                Path("tests", name+".tokens").read_text().splitlines()]

    compact = os.environ["HT_COMPACT"] == "1"
    spans = []

    def region(name, addr, n):
        assert 0 < addr < 2**64-n and n >= 0, name
        if n:
            spans.append((addr, addr+n, name))

    def vector(addr, data, name):
        p, n = words(addr, 2)
        assert n == len(data), name
        actual = memoryview(read(p, 2*n)).cast("H")
        assert actual == data if isinstance(data, memoryview) else list(actual) == data, name
        region(name, p, 2*n)

    for name, addr, size in extra_regions:
        region(name, addr, size)

    pc, stack, ctx, a, length = map(reg, ["rip", "rsp", "rdx", "rdi", "rsi"])
    code = Path(os.environ["HT_ELF"]+".bin").read_bytes()
    assert read(pc, len(code)) == code
    region("code", pc, len(code))
    deep = os.environ.get("HT_DEEP") == "1"
    workspace = 3146264 if os.environ["HT_ELF"] == "build/intro-large" else 49688 + (7*49152 if deep else 0)
    if "HT_STATEMENT_FRAMES" in os.environ:
        workspace = 536 + 48*int(os.environ["HT_STATEMENT_FRAMES"])
    region("stack", stack-workspace, workspace+8)
    region("context", ctx, 512)
    region("input", a, length)
    with open(os.environ["HT_TRACE"], "rb") as f:
        size = os.fstat(f.fileno()).st_size
        assert 0 < length == size+len(suffix) < 2**64-1
        for i in range(0, size, chunk):
            n = min(chunk, size-i)
            assert read(a+i, n) == f.read(n), i
        if suffix:
            assert read(a+size, len(suffix)) == suffix

    fields = words(ctx, 64)

    def field(offset):
        return fields[offset//8]

    classes = field(144)
    region("classes", classes, 512)
    digits = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
    short = b"!@#$%^&*()"
    assert read(classes, 256) == bytes(digits.index(i) if i in digits else 32 for i in range(256))
    assert read(classes+256, 256) == bytes(short.find(i)+1 for i in range(256))

    for name, offset in (("names", 0), ("types", 32), ("terms", 64),
                         ("projection", 216), ("labels", 312)):
        records, used, capacity, heads = words(ctx+offset, 4)
        assert 0 < capacity < 2**31
        region(name, records, 16*capacity)
        width = 8 << 28
        region(name+" heads", heads, width)
        if name == "types":
            assert used == 2 <= capacity and words(records, 4) == [0, 0, 1, 2 if compact else 1]
            assert words(heads, 1) == [(3 << 32) + 4 if compact else 2]
            clear(heads+8, width-8)
        else:
            assert used == 0
            clear(heads, width)
    assert all(field(i) == 0 for i in (104, 128, 152, 176, 264, 392))
    assert field(272) == field(64) and words(field(200), 1) == [0]
    for name, offset, extra in (("type slots", 96, 16), ("term slots", 120, 16),
                                ("cells", 184, 8), ("ends", 200, 8), ("scratch", 288, 8)):
        count = field(offset+extra) + int(name == "ends")
        assert count <= 2**61
        region(name, field(offset), 8*count)
    region("masks", field(248), 4*(field(232)+1))
    region("cache", field(256), 4*(field(80)+1))
    region("exports", field(344), 8*(field(328)+1))
    region("symbols", field(368), 8*(field(16)+1))
    clear(field(368), 8*(field(16)+1))

    target = os.environ["HT_TARGET"]
    _, prime, fermat, eta, choice, infinity = tokens("typed")
    anchors = tokens("anchors") if target == "fermat" else []
    if target in ("machine", "file"):
        task = memoryview(Path(os.environ["HT_MACHINE_TASK"]).read_bytes())
        assert task[:8] == b"HTTASK01"
        count = int.from_bytes(task[8:16], "little")
        assert count < len(task)//10
        if target == "machine":
            assert 1 <= count <= 8192
        offset = 16
        vectors = []
        for i in range(count+1):
            n = int.from_bytes(task[offset:offset+8], "little")
            offset += 8
            assert 0 < n <= (len(task)-offset)//2
            vectors.append(task[offset:offset+2*n].cast("H"))
            offset += 2*n
        assert offset == len(task)
        goal, anchors = vectors[0], vectors[1:]
    elif target == "framer":
        name = "deep-framer" if deep else "framer"
        if os.environ["HT_PRUNED_FRAME"] == "1":
            name = "pruned-framer"
        goal = list(map(int, Path("build", name+".tokens").read_text().split()))
    else:
        goal = {"fermat": fermat, "prime": prime, "multi": tokens("multi")[0]}[target]
    for offset, row in ((352, goal), (408, eta), (424, choice), (440, infinity)):
        vector(ctx+offset, row, f"target {offset}")
    vr, required = words(ctx+496, 2)
    assert required == len(anchors)
    if target == "fermat":
        assert required == 26
    if required:
        region("anchors", vr, 16*required)
    for i, row in enumerate(anchors):
        vector(vr+16*i, row, f"anchor {i}")

    root, count = words(ctx+376, 2)
    region("manifest", root, 48*count)
    for i in range(count):
        p, n, _, m, _, k = words(root+48*i, 6)
        assert a <= p <= p+n <= a+length and m == k == 0, i
    op, used, marker, bij, size = words(ctx+456, 5)
    assert used == 1 and marker == 2 and 1 <= size < 2**63
    assert op % 8 == bij % 8 == 0
    ind, n, arity, stamp = words(op, 4)
    assert (n, arity, stamp) == (3, 0, 1) and read(ind, 3) == b"ind"
    region("ind", ind, 3)
    if os.environ.get("HT_TEST_STARTUP") == "1":
        assert ind == classes+512 and classes == pc-640
        region("startup", pc-125, 125)
    # The separation test includes a prospective slot even when the
    # table is full. The full case returns before touching this slot.
    region("operators", op-32*size, 32*(size+1))
    region("bijections", bij-64*size, 64*size)
    spans.sort()
    for x, y in zip(spans, spans[1:]):
        assert x[1] <= y[0], (x, y)
    os.close(mem)
    print(f"ENTRY_CHECKED {length} bytes, {count} manifest rows, {len(spans)} disjoint regions")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--startup", action="store_true")
    parser.add_argument("--huge-pages", action="store_true")
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--pruned-frame", action="store_true")
    parser.add_argument("--target", choices=("prime", "multi", "fermat", "framer", "machine"), default="fermat")
    parser.add_argument("--machine-task", default="build/self/machine.task")
    parser.add_argument("--file-task", help="audit holtrace-task check with this HTTASK01 file")
    parser.add_argument("elf")
    parser.add_argument("trace")
    args = parser.parse_args()
    if args.pruned_frame and (args.deep or args.target != "framer"):
        parser.error("--pruned-frame requires the standard image and --target framer")
    elf, trace, compact = args.elf, args.trace, args.compact
    if args.file_task:
        args.target = "file"
        args.machine_task = args.file_task
    invocation = ["check", "--task", args.file_task] if args.file_task else [args.target]
    if args.huge_pages:
        invocation.insert(1 if args.file_task else 0, "--huge-pages")
    cmd = ["gdb", "-nx", "-q", "-batch", "-iex", "set auto-load off", "-ex", "set python print-stack full",
           "-ex", "set disable-randomization off", "-ex", "break *ht_inference",
           "-ex", "run", "-ex", "delete breakpoints",
           "-ex", "python import runpy; runpy.run_path('tests/entry.py')['audit'](gdb)",
           "--args", elf, *invocation, trace]
    if args.startup:
        pos = cmd.index("run")+1
        cmd[pos:pos] = ["-ex", "python import runpy; runpy.run_path('tests/entry.py')['poison'](gdb)",
                        "-ex", "continue"]
        pos = cmd.index("run")-1
        cmd[pos:pos] = ["-ex", "break *ht_startup"]
    env = dict(os.environ, HT_TEST_STARTUP=str(int(args.startup)), HT_ELF=elf, HT_TRACE=trace, HT_TARGET=args.target,
               HT_COMPACT=str(int(compact)), HT_DEEP=str(int(args.deep)),
               HT_PRUNED_FRAME=str(int(args.pruned_frame)), HT_MACHINE_TASK=args.machine_task, DEBUGINFOD_URLS="")
    r = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, text=True, timeout=180)
    print(r.stdout, end="")
    if args.startup and "STARTUP_POISONED" not in r.stdout.splitlines():
        sys.exit("startup poisoning failed")
    if r.returncode or not any(line.startswith("ENTRY_CHECKED ") for line in r.stdout.splitlines()):
        sys.exit("typed entry audit failed")
