"""Check the recorded Candle output and reject changes to the printed terms."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmark"))
from candle.check_export import check_export

data = Path("benchmark/candle/fermat.sexp").read_bytes()
assert check_export(data) == data
bad = [data[:-8], data + data, data[data.index(b"(NewAxiom"):]]
for old, new in [(b"Sequent ()", b"Sequent ((Var b (Tyapp bool)))"),
                 (b"Tyapp num", b"Tyapp ind"), (b"Var n", b"Var m"),
                 (b"Const EXP", b"Const +"), (b"Const ONE_ONE", b"Const ONTO"),
                 (b"Tyvar A", b"Tyvar B"), (b"Abs", b"Comb")]:
    assert old in data
    bad.append(data.replace(old, new, 1))
for example in bad:
    try:
        check_export(example)
    except ValueError:
        continue
    raise AssertionError("incorrect Candle result accepted")
print("PASS: printed FLT target, hypotheses, binders, types and three axiom statements")
