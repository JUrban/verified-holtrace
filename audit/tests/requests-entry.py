"""Linux/GDB regression for the raw-file call on fermat-sparse-v1."""
import os
from pathlib import Path
import re
import runpy
import subprocess


def audit(gdb):
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    inferior = gdb.selected_inferior()

    def reg(name):
        return int(gdb.parse_and_eval("$"+name)) % 2**64

    def address(name):
        return int(gdb.parse_and_eval("(unsigned long)&"+name))

    def read(p, n):
        return bytes(inferior.read_memory(p, n))

    def word(p):
        return int.from_bytes(read(p, 8), "little")

    def until(pc):
        gdb.execute(f"tbreak *{pc:#x}")
        gdb.execute("continue")
        assert reg("rip") == pc

    # rq_native_entry and the two return words in ht_scale_entry.
    pc, sp, lo, hi, table, files = map(reg, ["rip", "rsp", "rdx", "rcx", "r8", "rdi"])
    a, length, ctx = map(reg, ["rbx", "r12", "r13"])
    ip, ra = word(sp), word(sp+8)
    assert pc == address("rq_check") and ip == address("ht_scale_relay")
    assert sp >= 16 and sp+16 < 2**64 and ip+64 == address("ht_class_data")
    assert reg("r9") == 10_000_000_000 and reg("rsi") == 30
    assert lo % 2 == 0 and hi-lo == 1 << 30 and hi <= 2**63
    assert hi <= sp-16 or lo >= sp+16

    def static(p, n):
        assert 0 < p <= p+n <= 2**64
        assert p+n <= lo or p >= hi
        assert p+n <= sp-16 or p >= sp

    static(pc, 940)
    static(ip, 64+26621)
    static(table, 8*9467)
    static(files, 16*31)
    static(ctx, 512)
    static(a, length)
    literal = Path("proof/rq_x86.ml").read_text().split("let RQ_RUNTIME_EXEC")[0]
    assert read(pc, 940) == bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", literal))
    data = bytearray()
    for line in Path("src/scale.inc").read_text().splitlines():
        fields = re.fullmatch(r"RQ\((\d+),(\d+),(\d+)\)", line).groups()
        for field in fields:
            data.extend(int(field).to_bytes(2, "little"))
        data.extend(b"\0\0")
    assert len(data) == 8*8538 and read(table, 8*9467) == data.ljust(8*9467, b"\0")
    assert read(ip, 23) == Path("build/scale_relay.bin").read_bytes()
    assert read(ip+64, 26621) == Path("build/verified-holtrace.image").read_bytes()

    # Each vector must have the same pointer in both views. The VM
    # measures bytes, the proof engine measures 16-bit words.
    gs = Path("tests/fermat-goals.50").read_bytes()
    static(word(files), len(gs))
    assert word(files+8) == len(gs) and read(word(files), len(gs)) == gs
    base = word(ctx+496)
    assert word(ctx+504) == 26
    static(base, 16*26)
    rows = [ctx+i for i in (352, 408, 424, 440)] + [base+16*i for i in range(26)]
    for i, row in enumerate(rows, 1):
        p, size = word(files+16*i), word(files+16*i+8)
        static(p, size)
        assert p == word(row) and size == 2*word(row+8)
    print(f"GOALS_ENTRY_CHECKED {len(gs)} goal bytes, {len(rows)} shared vectors")

    until(ip)
    assert reg("rax") == 2 and reg("rsp") == sp+8
    until(ip+579)
    assert [reg(r) for r in ("rdi", "rsi", "rdx", "r12")] == [a, length, ctx, 2]
    assert reg("rsp") == sp+8 and word(sp+8) == ra
    until(ip+579+125)
    assert [reg(r) for r in ("rdi", "rsi", "rdx", "r12")] == [a, length, ctx, 2]
    assert reg("rsp") == sp+8 and word(sp+8) == ra
    # Check every proof byte, all five head arrays, the manifest and
    # the physical regions after startup. The saved words below the
    # return address are now inside the engine's scratch stack.
    runpy.run_path("tests/entry.py")["audit"](gdb, [("goals arena", lo, hi-lo)])
    until(ra)
    assert reg("rsp") == sp+16 and reg("rax") == 1 and reg("r12") == 2
    print("GOALS_RETURN_CHECKED verdict=1 count+1=2")
    gdb.execute("continue")
    assert int(gdb.parse_and_eval("$_exitcode")) == 0


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parents[1])
    trace = "build/fermat-sparse.50"
    env = dict(os.environ, HT_COMPACT="1", HT_DEEP="0", HT_TARGET="fermat",
               HT_TEST_STARTUP="1", HT_ELF="build/verified-holtrace", HT_TRACE=trace,
               DEBUGINFOD_URLS="")
    cmd = ["gdb", "-nx", "-q", "-batch", "-iex", "set auto-load off",
           "-ex", "set python print-stack full", "-ex", "set disable-randomization off",
           "-ex", "break *rq_check", "-ex", "run", "-ex", "delete breakpoints",
           "-ex", "python import runpy; runpy.run_path('tests/requests-entry.py')['audit'](gdb)",
           "--args", "build/requests-stream", "--hints", "build/fermat.hints",
           "tests/fermat-goals.50", trace]
    result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, text=True, timeout=600)
    print(result.stdout, end="")
    for marker in ["GOALS_ENTRY_CHECKED ", "ENTRY_CHECKED ", "GOALS_RETURN_CHECKED ",
                   "accepted 1 requests"]:
        if result.returncode or not any(s.startswith(marker) for s in result.stdout.splitlines()):
            raise SystemExit("streaming entry audit failed")
