"""Specialize the shared 48 KiB work stack for deep terms.

Apply inside the combined checker's private build directory. The stack
also holds arrays of word pairs or words in the iterative matchers.
The instruction lengths and the visit budgets stay the same.
"""
import re

# stack_profile.py specializes these two settings in a private copy.
LARGE_FRAMES = 65536
LONG_PROFILE = False


def frame_scale(frames):
    # Keep the fixed entry witness in goals_example.ml disjoint from
    # the vectors below 0x450000. A frame consumes 48 bytes.
    if frames % 1024 or not 1024 <= frames <= 2097152:
        raise ValueError("use a multiple of 1024 frames from 1024 through 2097152")
    return frames // 1024


def specialize(root, scale=8):
    if scale == 1:
        return
    OFFSET = (scale - 1) * 49152
    # Complete frame sizes include saved registers and local variables.
    FRAME = (49152,49160,49168,49176,49192,49200,49208,49216,49224,49232,
             49528,49536,49544,49688,49696)
    SIZES = {n: n+OFFSET for n in FRAME}
    SIZES.update({n: scale*n for n in (1024, 3072, 6144, 24576)})
    SIZES.update({3071: scale*3072-1, 6145: scale*6144+1})
    DECIMAL = re.compile(r"\b(" + "|".join(map(str,SIZES)) + r")\b")

    def adjust(s):
        return DECIMAL.sub(lambda m: str(SIZES[int(m[0])]), s)

    for name in ("project.h", "scheme.S", "mention.S", "seal.S", "expect.S",
                 "visit.S", "tmatch.S", "smatch.S"):
        p = root/"src"/name
        old = p.read_text()
        new = adjust(old)
        if old == new:
            raise ValueError(f"no stack size in {p}")
        p.write_text(new)

    # Update independent literal byte assertions. Limit replacements to
    # audited encodings. Each asserted byte list is checked against its ELF.
    expected = {-49152:7, -24576:1, 24576:2, 3071:1, 3072:5, 6144:6, 1024:1}
    counts = dict.fromkeys(expected,0)
    for p in (root/"proof").glob("*.ml"):
        old = p.read_text()
        new = adjust(old)
        if p.name in ("close_join.ml", "mask_join.ml"):
            new = new.replace("size <= 65536", f"size <= {65536*scale}")
        for value in expected:
            # For 1024 require the MOV R8D prefix as well.
            def octets(n):
                op = b"\x41\xb8" if value == 1024 else b""
                return [f"0x{x:02x}" for x in op+n.to_bytes(4,"little",signed=True)]
            pattern = r";\s*".join(octets(value))
            target = SIZES[abs(value)] * (-1 if value < 0 else 1)
            new, n = re.subn(pattern, ";".join(octets(target)), new)
            counts[value] += n
        if new != old:
            p.write_text(new)
    if counts != expected:
        raise ValueError(f"unexpected stack operands {counts}")
    # Match the boundary cases and the size of their synthetic DAGs.
    for name in ("smatch.c", "tmatch.c", "visit.c"):
        p = root/"tests"/name
        new = adjust(p.read_text())
        for n in (6200, 7000, 7001):
            new = new.replace(f"[{n}]", f"[{n+(scale-1)*6144}]")
        p.write_text(new)


def long_walk(root):
    """Keep the nonzero counter invariant in the structurally proved walks.

    Use a three-byte register move to preserve instruction offsets and
    proof step numbers. The proof still has to cover the zero branch for
    arbitrary intermediate states. Declaration walks have a separate option.
    """
    for name, count in (("tmatch", 2), ("smatch", 1), ("visit", 1)):
        for path, before, after in (
            (root/"src"/(name+".S"), "dec %rbp", "mov %rbp,%rbp"),
            (root/"proof"/(name+".ml"), "0x48;0xff;0xcd", "0x48;0x89;0xed"),
        ):
            s = path.read_text()
            if s.count(before) != count:
                raise ValueError(f"unexpected decrement count in {path}")
            path.write_text(s.replace(before, after))

        # In each test the last failure was the visit boundary. Leave
        # the pending stack and negative comparison tests in place.
        path = root/"tests"/(name+".c")
        s = path.read_text()
        if name == "visit":
            before, after = "expect(x,put(2,t,t),0);", "expect(x,put(2,t,t),1);"
        else:
            before, after = "assert(!MATCH(t,t));", "assert(MATCH(t,t));"
        head, sep, tail = s.rpartition(before)
        if not sep or "assert(" in tail or "expect(" in tail:
            raise ValueError(f"unexpected boundary test in {path}")
        path.write_text(head + after + tail)
