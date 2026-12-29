"""One native proof whose final result depends on every pure rule."""
from pathlib import Path


def generate(fixed_only=False):
    lines = ["HOLTrace 1"]
    tys, tms, ths = [], [], []

    def ids(arena, *keys):
        tokens = []
        for key in keys:
            i = arena.index(key)
            gap = len(arena) - i
            if gap <= 10:
                tokens.append("!@#$%^&*()"[gap-1])
            else:
                assert i < 32
                if tokens and tokens[-1].isalnum():
                    tokens.append(" ")
                tokens.append("0123456789ABCDEFGHIJKLMNOPQRSTUV"[i])
        return "".join(tokens)

    def ty(key, *args):
        if not args:
            lines.append("aA" if key == "A" else "b0bool")
        else:
            lines.append("b2" + ids(tys, *args) + "fun")
        tys.append(key)

    def term(key, tag, typ, *args):
        tail = args[0] if tag in "cd" else ids(tms, *args)
        lines.append(tag + ids(tys, typ) + tail)
        tms.append(key)

    def claim(key, *terms):
        lines.append("t" + ids(tms, *terms))
        ths.append(key)

    if fixed_only:
        ty("b")
        ty("f", "b", "b")
        ty("g", "b", "f")
        term("eq", "c", "g", "=")
    else:
        ty("A")
        ty("b")
        ty("ab", "A", "b")
        ty("aab", "A", "ab")
        term("eqA", "c", "aab", "=")
        term("xA", "d", "A", "x")
        lines.append("R" + ids(tms, "xA"))
        term("lhsA", "e", "ab", "eqA", "xA")
        term("xxA", "e", "b", "lhsA", "xA")
        claim("refl", "xxA")
        lines.append("T" + ids(ths, "refl") + ids(tys, "A", "b"))
        ty("f", "b", "b")
        ty("g", "b", "f")
        term("eq", "c", "g", "=")
        term("x", "d", "b", "x")
        term("eqx", "e", "f", "eq", "x")
        term("xx", "e", "b", "eqx", "x")
        claim("type", "xx")
    term("p", "d", "b", "p")
    if fixed_only:
        lines.append("R" + ids(tms, "p"))
    else:
        lines.append("S" + ids(ths, "type") + ids(tms, "x", "p"))
    term("eqp", "e", "f", "eq", "p")
    term("pp", "e", "b", "eqp", "p")
    claim("inst", "pp")
    lines.append("F" + ids(tms, "p") + ids(ths, "inst"))
    ty("fb", "f", "b")
    ty("ffb", "f", "fb")
    term("eqf", "c", "ffb", "=")
    term("I", "f", "f", "p", "p")
    term("eqI", "e", "fb", "eqf", "I")
    term("II", "e", "b", "eqI", "I")
    claim("abs", "II")
    lines.append("E" + ids(ths, "abs", "inst"))
    term("a", "e", "b", "I", "p")
    term("eqa", "e", "f", "eq", "a")
    term("aa", "e", "b", "eqa", "a")
    claim("comb", "aa")
    lines.append("B" + ids(tms, "a"))
    term("ap", "e", "b", "eqa", "p")
    claim("beta", "ap")
    lines.append("V" + ids(ths, "comb", "beta"))
    claim("first", "ap")
    lines.append("U" + ids(tms, "p"))
    claim("assume", "p", "p")
    lines.append("P" + ids(ths, "inst", "assume"))
    claim("mp", "p", "p")
    lines.append("Z" + ids(ths, "mp", "assume"))
    claim("deduct", "pp")
    lines.append("V" + ids(ths, "first", "deduct"))
    claim("result", "ap")
    if not fixed_only:
        lines.append("/" + ids(ths, "result") + "HT_PURE_BETA")
    return ("\n".join(lines) + "\n").encode()


if __name__ == "__main__":
    Path("tests/pure.50").write_bytes(generate())
    Path("tests/eight.50").write_bytes(generate(True))
