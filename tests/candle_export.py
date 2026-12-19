"""Check the recorded Candle output and reject changes to the printed terms."""
from pathlib import Path
import hashlib
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmark"))
from candle.check_export import check_export, encode_output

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

framer = Path("benchmark/candle/framer.sexp").read_bytes()
tag, target = encode_output(framer.split(b"\n\n",1)[0])
assert tag == b"Sequent"
assert hashlib.sha256(target).hexdigest() == "cb5396c20a0ea816f6e407017f9397875ee5180c68fa8d7272b591df466b13bd"
assert check_export(framer, target) == framer
for old, new in [(b"ht_frame_mc",b"ht_record_mc"),(b"x86state",b"bool"),
                 (b"Sequent ()", b"Sequent ((Var x (Tyapp bool)))")]:
    assert old in framer
    try:
        check_export(framer.replace(old, new, 1), target)
    except ValueError:
        continue
    raise AssertionError("incorrect framer result accepted")
print("PASS: printed framer statement, code constant, state type and hypotheses")
