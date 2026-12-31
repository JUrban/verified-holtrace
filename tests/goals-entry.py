"""Observe both calls of the combined checker on Linux from GDB."""
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import time


def audit(gdb):
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    inferior = gdb.selected_inferior()

    def reg(name):
        return int(gdb.parse_and_eval("$"+name)) % 2**64

    def symbol(name):
        return int(gdb.parse_and_eval("(unsigned long)&"+name))

    def read(address, n):
        return bytes(inferior.read_memory(address, n))

    def word(address):
        return int.from_bytes(read(address, 8), "little")

    def until(pc):
        gdb.execute(f"tbreak *{pc:#x}")
        gdb.execute("continue")
        assert reg("rip") == pc

    stream = os.environ["HT_MODE"] == "stream"
    code = int(os.environ["HT_EXPECT"]) + 1
    pc, sp, lo, hi, table, files, count = map(reg, ("rip", "rsp", "rdx", "rcx", "r8", "rdi", "rsi"))
    sheet = os.environ.get("HT_SHEET") == "1"
    bound = 9775 if sheet else 9467
    assert sp >= 16 and sp+16 < 2**64
    size = Path(os.environ["HT_SPEC"]).stat().st_size
    frames = int(os.environ.get("HT_STATEMENT_FRAMES", "0"))
    large = (stream or frames) and size > 128*1024
    units = min(16, (size + (1 << 22) - 1) >> 22) if sheet and large else 1
    ticks = reg("r9")
    assert ticks == (2**64-1 if frames else 50_000_000_000 * units if large else 10_000_000_000)
    assert lo % 2 == 0 and hi-lo == ((4 * units if large else 1) << 30) and hi <= 2**63
    assert hi <= sp-16 or lo >= sp+16
    writes = [(lo, hi), (sp-16, sp)]
    if stream:
        a, length, ctx, cfg = map(reg, ("rbx", "r12", "r13", "rbp"))
        raw = Path(os.environ["HT_TRACE"]).stat().st_size
        end = ctx + (60 << 30)
        assert 0 < ctx < end < 2**64
        assert all(end <= b or e <= ctx for b, e in writes)
        writes.append((ctx, end))

    def static(p, n):
        assert 0 < p <= p+n < 2**64
        assert all(p+n <= b or e <= p for b, e in writes), (p, n)

    def mapped(p, n, permissions):
        for line in Path(f"/proc/{inferior.pid}/maps").read_text().splitlines():
            span, flags, *_ = line.split()
            start, end = [int(x, 16) for x in span.split("-")]
            if start <= p and p+n <= end:
                assert flags == permissions, line
                return
        raise AssertionError((p, n, permissions))

    # Inspect the initial call before executing *any* of the three stages.
    # The streaming prologues write only the tail of the directory and
    # the scan buffer immediately after it (ht_flat_writes).
    runtime_pc = symbol("rq_check")
    mapped(lo, hi-lo, "rw-p")
    if sheet and stream:
        assert pc == symbol("ht_deck_start") and reg("r14") == raw
        assert pc+173 == symbol("ht_sheet_start") and pc+173+183 == runtime_pc
        literal = Path("proof/deck.ml").read_text().split("let HT_DECK_EXEC")[0]
        assert read(pc, 173) == bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal))
        literal = Path("proof/sheet_code.ml").read_text().split("let HT_SHEET_EXEC")[0]
        assert read(pc+173, 183) == bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal))
        count = word(cfg+88)+6
        scratch = files+16*(count+1)
        static(files, scratch+raw-files)
        mapped(files, scratch+raw-files, "rw-p")
        writes.append((files+16, scratch+raw))
        static(pc, 173+183)
        static(files, 16)
    else:
        assert pc == runtime_pc
        static(files, 16*(count+1))
    static(runtime_pc, 940)
    static(table, 8*bound)
    static(sp, 16 if stream else 8)
    literal = Path("proof/rq_x86.ml").read_text().split("let RQ_RUNTIME_EXEC")[0]
    runtime = bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal))
    if sheet:
        assert runtime.count(b"\x49\x81\xfb\xfb\x24\x00\x00") == 1
        runtime = runtime.replace(b"\x49\x81\xfb\xfb\x24\x00\x00", b"\x49\x81\xfb"+bound.to_bytes(4, "little"))
    assert read(runtime_pc, 940) == runtime
    intro = os.environ.get("HT_INTRO") == "1"
    if frames:
        program = Path("src/statements.inc" if stream else "src/statement_general.inc")
    elif sheet and stream:
        program = Path("src/sheet.inc")
    elif intro:
        program = Path("src", "intro.inc" if stream else "intro_general.inc")
    else:
        program = Path("src", "goals.inc" if stream else "general.inc")
    data = bytearray()
    for line in program.read_text().splitlines():
        fields = re.fullmatch(r"RQ\((\d+),(\d+),(\d+)\)", line).groups()
        for field in fields:
            data.extend(int(field).to_bytes(2, "little"))
        data.extend(b"\0\0")
    assert len(data) == 8*(9775 if sheet and stream else (9250 if stream else 9318) if intro else (9080 if stream else 9326))
    assert read(table, 8*bound) == data.ljust(8*bound, b"\0")
    goals = Path(os.environ["HT_SPEC"]).read_bytes()
    g = word(files)
    static(g, len(goals))
    assert word(files+8) == len(goals) and read(g, len(goals)) == goals
    if stream:
        ip, ra = word(sp), word(sp+8)
        relay = ip+920
        tail = f"_{frames}" if frames and frames != 2097152 else ""
        assert ip == symbol("ht_reserve"+tail) and relay == symbol("ht_scale_relay"+tail)
        assert relay+64 == symbol("ht_class_data"+tail)
        static(ip, 920+64+26621)
        static(cfg, 96)
        # ht_mapped_initial: the engine starts with RSP = sp+8. Its
        # stack can reuse the two saved words of the previous stage.
        # The whole mapping must be separate, including unused gaps.
        low, high = sp+8-(536+48*frames if frames else 3146264 if sheet else 49688), sp+16
        if frames:
            assert symbol("ht_work_end") == sp+72
        assert low > 0 and (high <= ctx or end <= low)
        if sheet:
            mapped(low, high-low, "rw-p")
        writes.append((low, high))
        static(relay+64, 26621)
        static(a, length)
        mapped(ctx, end-ctx, "rw-p")
        mapped(a, length, "r--p")
        assert read(ip, 920) == Path("build/reserve.bin").read_bytes()
        assert read(relay, 23) == Path("build/scale_relay.bin").read_bytes()
        assert read(relay+64, 26621) == Path(os.environ["HT_ELF"]+".image").read_bytes()
        # The goals stage and engine must see the same suffix and word vectors.
        hints = Path(os.environ["HT_HINTS"]).read_bytes()
        assert hints[:8] == b"HTECHO01"
        required = int.from_bytes(hints[8:16], "little")-1
        size = int.from_bytes(hints[16:24], "little")
        assert length == raw+size < 2**64-1 and size > 0
        suffix = hints[-size:]
        assert read(a+raw, size) == suffix
        vr = word(cfg+80)
        assert required == word(cfg+88)
        static(vr, 16*required)
        rows = [cfg+i for i in (0, 32, 48, 64)] + [vr+16*i for i in range(required)]
        expected_vectors = [(word(row), 2*word(row+8)) for row in rows]
        for p, n in expected_vectors:
            static(p, n)
        # Reuse the published entry test's vector decoder to compare against
        # the saved hint rows, as well as against the three public axioms.
        task = b"HTTASK01"+required.to_bytes(8, "little")+hints[24:-size]
        Path(os.environ["HT_MACHINE_TASK"]).write_bytes(task)
        root, names = word(cfg+16), word(cfg+24)
        static(root, 48*names)
        for j in range(names):
            p = root+48*j
            assert a <= word(p) <= word(p)+word(p+8) <= a+raw
            assert word(p+24) == word(p+40) == 0
        print(f"MAPPING_CHECKED {end-ctx} bytes, {high-low} stack bytes, input, code and vectors")
        # Check all required zeros without copying the entire reservation.
        chunk = 4 << 20
        zero = bytes(chunk)
        with open(f"/proc/{inferior.pid}/mem", "rb", buffering=0) as mem:
            with open(os.environ["HT_TRACE"], "rb") as proof:
                for i in range(0, raw, chunk):
                    n = min(chunk, raw-i)
                    block = os.pread(mem.fileno(), n, a+i)
                    assert len(block) == n and block == proof.read(n), i
            for gb, span in [(j, 2 << 30) for j in (2, 5, 16, 43, 54)] + [(30, 8), (57, 1 << 27)]:
                for i in range(0, span, chunk):
                    n = min(chunk, span-i)
                    assert os.pread(mem.fileno(), n, ctx+(gb << 30)+i) == zero[:n], (gb, i)
        print(f"ARENA_CHECKED 60 GiB reservation, 5 head arrays, end slot, symbols, {names} names")
        print(f"BRIDGE_CHECKED {raw} proof bytes, {size} appendix bytes, {len(rows)} vectors")

    if sheet and stream:
        print(f"FLAT_CHECKED {len(goals)} goal bytes, {raw} proof bytes, {scratch+raw-files-16} writable prologue bytes")
        saved = {k: reg(k) for k in ("rsp", "rbx", "rbp", "rdi", "rdx", "rcx", "r8", "r9",
                                      "r12", "r13", "r14", "r15")}
        if "HT_SCALAR" in os.environ:
            assert saved["r15"] == 0
        # The builder has to recover all of these without the C copy.
        inferior.write_memory(files+16, bytes([255])*(16*count))
        gdb.execute("set $rsi = 0")
        until(pc+173)
        assert all(reg(k) == v for k, v in saved.items())
        assert reg("rsi") == count and word(files+32) == scratch
        print(f"DECK_CHECKED {count} poisoned descriptors and count, AVX {int(bool(reg('r15')))}")
        saved = {k: reg(k) for k in ("rsp", "rbx", "rbp", "rdi", "rsi", "rdx", "rcx", "r8", "r9", "r12", "r13")}
        # The scratch length is still poison until the scan completes.
        assert word(files+40) == 2**64-1
        until(runtime_pc)
        assert all(reg(k) == v for k, v in saved.items())
        with open(os.environ["HT_TRACE"], "rb") as proof:
            expected = b"".join(line for line in proof if line[:1] in (b"A", b"C"))
        assert word(files+32) == scratch and word(files+40) == len(expected)
        assert read(scratch, len(expected)) == expected
        print(f"SHEET_CHECKED {len(expected)} declaration bytes, overwritten length, preserved arguments")
    assert reg("rip") == runtime_pc
    views = [(word(files+16*i), word(files+16*i+8)) for i in range(count+1)]
    for j, (p, n) in enumerate(views):
        if not (sheet and stream and j == 2):
            static(p, n)
    assert views[0] == (g, len(goals))
    inputs = []
    if not stream:
        inputs = [Path("tests/request-first.50"), Path("tests/request-next.50")]
        assert count == len(inputs)
    for (p, n), path in zip(views[1:], inputs):
        assert n == path.stat().st_size and read(p, n) == path.read_bytes()
    print(f"VM_CHECKED {program} {len(views)} descriptors, direct file count {1+len(inputs)}")

    if stream:
        assert views[1] == (a+raw-1, size+1)
        assert read(*views[1]) == b"\n"+suffix
        start = 2
        if sheet:
            start += 1
        elif intro:
            assert views[2][1] == names and read(*views[2]) == bytes(names)
            for i in range(names):
                assert views[3+i] == (word(root+48*i), word(root+48*i+8))
            start += 1+names
        assert required == count-start-3
        assert views[start:] == expected_vectors
        # On successful return r9 still holds unused ticks and rdi is
        # the first free pair address. This excludes the operand stack.
        started = time.monotonic()
        until(ip)
        elapsed = time.monotonic() - started
        assert reg("rsp") == sp+8 and reg("rax") == code
        assert lo <= reg("rdi") <= hi and reg("r9") < ticks
        print(f"GOALS_PASS {ticks-reg('r9')} ticks, {reg('rdi')-lo} pair bytes, {elapsed:.3f} s")
        assert [reg(r) for r in ("rbx", "r12", "r13", "rbp")] == [a, length, ctx, cfg]
        until(relay+579)
        assert [reg(r) for r in ("rdi", "rsi", "rdx", "r12")] == [a, length, ctx, code]
        assert reg("rsp") == sp+8 and word(sp+8) == ra
        until(relay+579+125)
        assert [reg(r) for r in ("rdi", "rsi", "rdx", "r12")] == [a, length, ctx, code]
        assert reg("rsp") == sp+8 and word(sp+8) == ra
        runpy.run_path("tests/entry.py")["audit"](gdb, [("goals arena", lo, hi-lo)], suffix)
        until(ra)
        assert reg("rsp") == sp+16 and reg("rax") == 1 and reg("r12") == code
    else:
        until(word(sp))
        assert reg("rsp") == sp+8 and reg("rax") == code
    print(f"RETURN_CHECKED {os.environ['HT_MODE']} count+1={code}")
    gdb.execute("continue")
    assert int(gdb.parse_and_eval("$_exitcode")) == 0


def check(mode, gs, proofs, directory, count=2):
    intro = os.environ.get("HT_INTRO") == "1"
    hints = directory/"answers"
    options = ["--save-hints", hints] if mode == "stream" else []
    env = dict(os.environ, HT_MODE=mode, HT_EXPECT=str(count), HT_SPEC=str(gs), HT_TRACE=str(proofs[0]),
               HT_HINTS=str(hints), HT_TARGET="file", HT_MACHINE_TASK=str(directory/"task"),
               HT_TEST_STARTUP="1", HT_COMPACT="1", HT_DEEP="0",
               HT_ELF="build/intro-large" if os.environ["HT_SHEET"] == "1" else
                      "build/intro" if intro else "build/verified-holtrace",
               DEBUGINFOD_URLS="")
    scanning = mode == "stream" and os.environ["HT_SHEET"] == "1"
    if os.environ["HT_GOALS_EXE"] == "build/holtrace-statements":
        from hashlib import sha256
        import resource
        sys.path.insert(0, "scripts")
        from statement_stacks import ENGINES
        from stack_profile import expected
        limit = resource.getrlimit(resource.RLIMIT_STACK)[0]
        frames = max(n for n in ENGINES if limit == resource.RLIM_INFINITY or 600+48*n <= limit)
        image = expected(Path("build/intro.image").read_bytes(), frames, True,
                         long_close=True, long_decl=True)
        assert sha256(image).hexdigest() == ENGINES[frames]
        env["HT_STATEMENT_FRAMES"] = str(frames)
        env["HT_ELF"] = str(directory/"engine")
        (directory/"engine.image").write_bytes(image)
        (directory/"engine.bin").write_bytes(image[640:])
    cmd = ["gdb", "-nx", "-q", "-batch", "-iex", "set auto-load off",
           "-ex", "set python print-stack full", "-ex", "set disable-randomization off",
           "-ex", "break *ht_deck_start" if scanning else "break *rq_check", "-ex", "run", "-ex", "delete breakpoints",
           "-ex", "python import runpy; runpy.run_path('tests/goals-entry.py')['audit'](gdb)",
           "--args", os.environ["HT_GOALS_EXE"], "--expect", str(count), *options, gs, *proofs]
    result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, text=True, timeout=600)
    markers = ["VM_CHECKED ", "RETURN_CHECKED ", f"accepted {count} requests"]
    if mode == "stream":
        markers += ["MAPPING_CHECKED ", "ARENA_CHECKED ", "BRIDGE_CHECKED ", "GOALS_PASS ", "ENTRY_CHECKED "]
    if scanning:
        markers += ["FLAT_CHECKED ", "DECK_CHECKED ", "SHEET_CHECKED "]
    for marker in markers:
        if result.returncode or not any(s.startswith(marker) for s in result.stdout.splitlines()):
            print(result.stdout)
            raise SystemExit(mode+" entry audit failed")
    for line in result.stdout.splitlines():
        if line.startswith(tuple(markers)):
            print(line, flush=True)


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parents[1])
    os.environ["HT_GOALS_EXE"] = ("build/holtrace-goals-legacy" if "--legacy" in sys.argv else
                                  "build/holtrace-goals-intro" if "--intro" in sys.argv else "build/holtrace-goals")
    os.environ["HT_SHEET"] = "1" if os.environ["HT_GOALS_EXE"] == "build/holtrace-goals" else "0"
    os.environ["HT_INTRO"] = "0" if "--legacy" in sys.argv else "1"
    if "--statements" in sys.argv:
        if os.environ["HT_SHEET"] != "1":
            raise SystemExit("--statements requires the sheet entry")
        os.environ["HT_GOALS_EXE"] = "build/holtrace-statements"
        sys.argv.remove("--statements")
    if "--legacy" in sys.argv:
        sys.argv.remove("--legacy")
    if "--intro" in sys.argv:
        sys.argv.remove("--intro")
    with tempfile.TemporaryDirectory(dir="build") as directory:
        d = Path(directory)
        check("general", "tests/request-goals.50", ["tests/request-first.50", "tests/request-next.50"], d)
        gs = d/"two.50"
        count = 2
        if len(sys.argv) == 5 and sys.argv[1] == "--files":
            count, gs, bs = int(sys.argv[2]), Path(sys.argv[3]), Path(sys.argv[4])
        elif sys.argv[1:] == ["--fermat"]:
            gs.write_bytes(Path("tests/fermat-goals.50").read_bytes()+b"b0bool\nc!T\nX!\nt!\n")
            bs = Path("build/fermat-sparse.50")
        elif sys.argv[1:] in (["--reals"], ["--current"]):
            current = sys.argv[1] == "--current"
            gs = Path("tests/real-current.50" if current else "tests/real-requests.50")
            bs = Path("build/hol_lib.50")
            count = 4
            if not current:
                check("stream", "tests/real-prime-goals.50", [bs], d, 9)
                (d/"answers").unlink()
        elif sys.argv[1:] == ["--coin"]:
            gs = Path("tests/requests-coin-goals.50")
            bs = Path("tests/requests-coin-proof.50" if os.environ["HT_INTRO"] == "1" else "tests/stream-coin.50")
        elif not sys.argv[1:]:
            base = Path("tests/stream-proof.50").read_bytes()
            claim = b"b0bool\nc!T\nR!\nb2!!fun\nb2@!fun\nc!=\ne@!@\ne#!#\nt!\n"
            assert base.endswith(claim)
            request = claim.replace(b"R!\n", b"").replace(b"t!\n", b"X!\nt!\n")
            gs.write_bytes(base[:-len(claim)]+request.replace(b"c!T", b"c!F")+request)
            bs = d/"both.50"
            bs.write_bytes(base+claim.replace(b"c!T", b"c!F"))
        else:
            raise SystemExit("usage: python3 tests/goals-entry.py [--intro|--legacy|--statements] "
                             "[--coin|--reals|--current|--fermat|--files COUNT GOALS PROOF]")
        check("stream", gs, [bs], d, count)
