"""Cross-check Candle's printed FLT sequent and three axiom declarations."""
import argparse
import json
from pathlib import Path
import re

base = Path(__file__).resolve().parent


def statements():
    code = (base / "flt.ml").read_text() + (base / "expected.ml").read_text()
    return {k: json.loads(v).encode("ascii")
            for k, v in re.findall(r'^let (\w+) = (".*");;$', code, re.M)}


def encode_output(form):
    # The four target expressions contain only simple ASCII identifiers
    # and operators without spaces or parentheses. Read every type argument.
    tokens = iter(re.findall(rb"[()]|[^\s()]+", form))

    def take():
        try:
            return next(tokens)
        except StopIteration:
            raise ValueError("truncated Candle export") from None

    def expect(word):
        if take() != word:
            raise ValueError(f"expected {word!r} in export")

    def name():
        atom = take()
        if atom in (b"(", b")"):
            raise ValueError("missing name")
        return str(len(atom)).encode() + b":" + atom

    def ty():
        expect(b"(")
        return type_body()

    def type_body():
        kind = take()
        if kind == b"Tyvar":
            result = b"v" + name()
            expect(b")")
            return result
        if kind != b"Tyapp":
            raise ValueError("unrecognized type")
        op = name()
        args = []
        while (item := take()) == b"(":
            args.append(type_body())
        if item != b")":
            raise ValueError("invalid type argument")
        return b"c" + op + str(len(args)).encode() + b":" + b"".join(args)

    def term():
        expect(b"(")
        kind = take()
        if kind in (b"Var", b"Const"):
            result = (b"d" if kind == b"Var" else b"c") + name() + ty()
        elif kind in (b"Abs", b"Comb"):
            result = (b"f" if kind == b"Abs" else b"e") + term() + term()
        else:
            raise ValueError("unrecognized term")
        expect(b")")
        return result

    expect(b"(")
    tag = take()
    if tag == b"Sequent":
        expect(b"(")
        expect(b")")
    elif tag != b"NewAxiom":
        raise ValueError("unexpected record")
    value = term()
    expect(b")")
    if next(tokens, None) is not None:
        raise ValueError("trailing data")
    return tag, value


def check_export(data, target=None):
    # The instrumented REPL emits each outer record at column zero.
    # This check only extracts the sequent and the axiom declarations.
    if data.count(b"(Sequent ") != 1 or data.count(b"(NewAxiom") != 3:
        raise ValueError("unexpected number of exported statements")
    # Pretty-printed machine statements include long sequences of types.
    limit = 65536 if target is None else max(262144, 32*len(target))
    forms = []
    for m in re.finditer(rb"^\((?:Sequent|NewAxiom)\b", data, re.M):
        start = m.start()
        depth = 0
        for i in range(start, min(start + limit, len(data))):
            depth += (data[i] == 40) - (data[i] == 41)
            if depth == 0:
                forms.append(data[start:i+1])
                break
        else:
            raise ValueError("oversized or truncated record")
    want = statements()
    expected = [(b"Sequent", want["flt_target"] if target is None else target)]
    expected += [(b"NewAxiom", want[n]) for n in ("eta", "select_axiom", "infinity")]
    if sorted(map(encode_output, forms)) != sorted(expected):
        raise ValueError("unexpected target, hypothesis or axiom in Candle export")
    return b"\n\n".join(forms) + b"\n"


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("log", type=Path)
    cli.add_argument("--extract", type=Path)
    args = cli.parse_args()
    selected = check_export(args.log.read_bytes())
    if args.extract:
        args.extract.write_bytes(selected)
    print("Candle printed the exact closed FLT sequent and three expected axioms")
