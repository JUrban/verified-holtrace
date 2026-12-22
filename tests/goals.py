"""Black-box tests of build/check, no HOL Light or external data needed."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Python assertions must be enabled")

parser = argparse.ArgumentParser()
parser.add_argument("--binary", default="build/check")
parser.add_argument("--example", action="store_true", help="also use the stock exporter example")
args = parser.parse_args()
header = "HOLTrace 1\n"


def fixture(name):
    return Path(f"tests/{name}.50").read_text()


def request(i):
    return f"X{i}\nt{i}\n"


def run(goals, proof, status=0, message=""):
    for path, data in [(g, goals), (p, proof)]:
        path.write_text(data)
    result = subprocess.run([args.binary, g, p], text=True, capture_output=True, timeout=30)
    assert result.returncode == status and message in result.stderr, result
    assert result.stdout.startswith("accepted ") == (status == 0), result
    return result.stdout


with TemporaryDirectory() as tmp:
    g, p = Path(tmp)/"goals.50", Path(tmp)/"proof.50"
    truth, alpha, box = map(fixture, ["truth", "alpha", "box"])
    assert "0 goals" in run(header, header)
    assert "0 goals" in run(truth, box)
    assert "0 goals" in run(header, truth+"U9\nt9 9\n")
    run(header, truth+"U9\nt9\n", 100, "rejected")
    run(header, truth+"R9\n", 2, "unfinished inference")
    run("", truth, 2, "empty input")
    run(header, truth.rstrip(), 2, "unterminated")
    print("PASS: zero requests still checks the entire proof")

    # The first requested theorem is in the middle. Reordering or
    # duplicating requests is allowed. No inference can be hidden at EOF.
    middle = truth+request("7")
    one = truth+request("9")
    assert "goal 1 at proof claim 2" in run(middle, truth)
    assert "goal 1 at proof claim 8" in run(one, truth)
    many = middle+request("9")+request("7")
    assert "goal 3 at proof claim 2" in run(many, truth)
    assert "65 goals" in run(truth+request("9")*65, truth)
    run(many, truth+"U9\nt9\n", 100, "rejected")
    run(many, truth.split("R#\n", 1)[0], 2, "missing goal 2")
    run(middle, middle, 2, "outside the fixed")
    run(middle+"X9\n", truth, 2, "unfinished inference")
    run(middle+"X9\nt7\n", truth, 2, "repeat the requested term")
    run(one.replace("c%T", "c$T"), truth, 2)
    print("PASS: middle, one, several, repeated, missing, malformed and illicit X")

    # Alpha-renaming inside the proof of T is fine, but a change to the
    # pinned definition (even just binder spelling) must be rejected.
    renamed = truth.replace("d%p", "d%q")
    run(header, renamed)
    run(one, renamed, 100, "next pin 1, constant T")
    run(one.replace("C!T", "C7 T"), truth, 2, "C operand")
    # Two individually valid proofs of T = T. The definitions compare
    # two copies of the identity or two copies of the function p |-> p=p.
    prefix = truth.split("f$!!", 1)[0]
    end = "e3 3!\ne0!@\ne0 2!\nC!T\nc0 T\ne1 0!\ne0!-4\nt!\ne0@#\n"
    first = prefix+"f$!!\n"+end
    second = prefix+"e1 0 4\ne0!4\nf1 4!\n"+end
    for spec, other in [(first, second), (second, first)]:
        run(spec+request("!"), spec+"R$\nt!\n")
        run(spec+request("!"), other+"R$\nt!\n", 100, "next pin 1, constant T")
    # Same requested equation under two different declaration orders.
    def block(name):
        return truth.split("R&\n", 1)[0].split("\n", 1)[1].replace("T", name)

    run(header+block("u")+request("!")+block("v")+request("!"),
        header+block("v")+block("u"))
    print("PASS: exact C pins from goals, proof order, source consistency")

    # Both files prove the identity equation with different binders.
    run(alpha.replace("d$x", "d$r").replace("d$y", "d$s")+request("!"), alpha)
    opened = header+"b0bool\nd!p\nb2!!fun\nb2@!fun\nc!=\ne@!@\ne#!0\n"
    run(opened+request("!"), opened+"R0\nt!\n")
    run(opened+request("!"), opened+"U!\nt!!\n", 2, "missing goal")
    run(opened+request("!"), opened.replace("d!p", "d!q")+"R0\nt!\n", 2, "missing goal")
    run(opened+request("!")*3, opened+"R0\nt!\n")
    print("PASS: alpha, open goals, distinct free names, hypotheses")

    # Put another type before box, shifting its number from 3 to 4.
    # Convert the absolute references in the second block to distances.
    extra = box.replace("box", "bag").replace("pack", "fold").replace("BOX_REP", "BAG_REP")
    later = box[len(header):].replace("e)3!", "e)-B!").replace("e&2!", "e&-F!")
    later = later.replace("b2 0!fun", "b2-B!fun")
    assert "goal 1 at proof claim 6" in run(box+request("!"), extra+later)
    run(box+request("!"), box.replace("box", "bag"), 2, "unknown type operator")
    run(box+request("!"), box.split("D!\n", 1)[0], 2, "missing goal")
    run(box.replace("]pack]unpack]", "]unpack]pack]")+request("!"), box, 2, "A descriptor")
    print("PASS: D pins, extra type, type names and conversion order")

    suffix = Path(tmp)/"suffix"
    command = [args.binary, "--show-task", "--save-suffix", suffix, "tests/goals.50", "tests/truth.50"]
    shown = subprocess.check_output(command, text=True)
    assert shown.startswith("goal ") and "pin 1 constant T " in shown
    assert "accepted 2 goals with 1 declaration check\n" in shown
    data = suffix.read_text()
    assert data.startswith("b0bool\n") and "\nP" in data
    run(header, truth+data)
    assert subprocess.run(command, capture_output=True).returncode == 111
    assert suffix.read_text() == data
    suffix.unlink()
    assert subprocess.run(command[:-1]+["tests/box.50"], capture_output=True).returncode
    assert not suffix.exists()
    print("PASS: inspect task and save suffix only on success, without overwriting")

if args.example:
    base = Path("build/task-example")
    goals = base/"goals.50"
    assert sum(line.startswith(b"X") for line in goals.open("rb")) == 4
    for name in ("raw", "retained"):
        out = subprocess.check_output([args.binary, goals, base/f"{name}.50"], text=True)
        assert "20 declaration checks" in out and "goal 1 at proof claim" in out
        print(out, end="")
    for name in ("goals", "pruned"):
        result = subprocess.run([args.binary, goals, base/f"{name}.50"], capture_output=True)
        assert result.returncode == 2 and b"accepted" not in result.stdout, result
    print("PASS: stock CHEAT_TAC request, independent exports, missing declaration")
