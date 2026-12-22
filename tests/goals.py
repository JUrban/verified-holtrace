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
parser.add_argument("--multi", action="store_true", help="also use the two independent coin exports")
args = parser.parse_args()
header = "HOLTrace 1\n"


def fixture(name):
    return Path(f"tests/{name}.50").read_text()


def request(i):
    return f"X{i}\nt{i}\n"


def run(goals, proof, status=0, message="", flags=()):
    for path, data in [(g, goals), (p, proof)]:
        path.write_text(data)
    result = subprocess.run([args.binary, *flags, g, p], text=True, capture_output=True, timeout=30)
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
    run(header, header, flags=["--expect", "0"])
    run(header, truth, 2, "found 0", ["--expect", "1"])
    for bad in ["-1", "+0", "junk", "1x", "", "18446744073709551616"]:
        run(header, truth, 2, "nonnegative decimal", ["--expect", bad])
    print("PASS: zero requests still checks the entire proof")

    # The first requested theorem is in the middle. Reordering or
    # duplicating requests is allowed. No inference can be hidden at EOF.
    middle = truth+request("7")
    one = truth+request("9")
    assert "goal 1 at proof claim 2" in run(middle, truth)
    assert "goal 1 at proof claim 8" in run(one, truth)
    many = middle+request("9")+request("7")
    assert "goal 3 at proof claim 2" in run(many, truth)
    run(many, truth, flags=["--expect", "3"])
    run(many, truth, 2, "found 3", ["--expect", "2"])
    assert "65 goals" in run(truth+request("9")*65, truth)
    run(many, truth+"U9\nt9\n", 100, "rejected")
    run(many, truth.split("R#\n", 1)[0], 2, "missing goal 2")
    run(middle, middle, 2, "outside the fixed")
    run(middle+"X9\n", truth, 2, "unfinished inference")
    run(middle+"X9\nt7\n", truth, 2, "repeat the requested term")
    run(one.replace("c%T", "c$T"), truth, 2)
    print("PASS: middle, one, several, repeated, missing, malformed and illicit X")

    # Labels can point backwards. Check every alias, including labels
    # attached to earlier equivalent claims in the specification.
    named = middle+"/1 EARLY\n/!ALIAS\n"
    reported = run(named, truth+"/1 EARLY\n")
    assert 'goal 1 at proof claim 2 "ALIAS" "EARLY"' in reported
    run(named, truth+"/!EARLY\n", 2, 'label "EARLY"')
    run(named, truth+"U9\nt9 9\n/!ALIAS\n", 2, 'label "ALIAS"')
    run(named, truth+"/!UNRELATED\n")
    run(middle, truth, message="CHEAT_TAC")
    run(one, truth+"/1 OTHER\n")
    print("PASS: backward, absent, conflicting and unrelated labels, request count and warning")

    # T is only shared when requesting the identity equation. When
    # requesting T itself the pin is mandatory, even with the override.
    allow = ["--allow-unrelated-differences"]
    renamed = truth.replace("d%p", "d%q")
    run(header, renamed)
    run(middle, renamed, 2, 'shared definition of constant "T"')
    run(middle, renamed, 0, "allowed by", allow)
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
        run(spec+request("!"), other+"R$\nt!\n", 100, "next pin 1, constant T", allow)
        run(spec, other+"R$\nt!\n", 2, 'shared definition of constant "T"')
        run(spec, other+"R$\nt!\n", 0, "allowed by", allow)
        # A C with no published t still fixes the meaning of T.
        dropped = other.replace("t!\ne0@#\n", "e0@#\n")+"R$\nt!\n"
        run(spec, dropped, 2, 'shared definition of constant "T"')
        run(other, dropped)
        run(spec, header)
    # Same requested equation under two different declaration orders.
    def block(name):
        return truth.split("R&\n", 1)[0].split("\n", 1)[1].replace("T", name)

    run(header+block("u")+request("!")+block("v")+request("!"),
        header+block("v")+block("u"))
    # A policy symbol is mandatory even without requests. A bare header
    # leaves the same declaration unconstrained.
    policy = header+block("ONTO")
    run(header, policy)
    run(policy, header, 2, "proof lacks constant ONTO")
    assert "0 goals with 1 declaration check" in run(policy, policy)
    run(policy, policy.replace("d%p", "d%q"), 100, "constant ONTO", allow)
    print("PASS: exact C pins from goals, proof order, source consistency")

    # Both files prove the identity equation with different binders.
    run(alpha.replace("d$x", "d$r").replace("d$y", "d$s")+request("!"), alpha)
    opened = header+"b0bool\nd!p\nb2!!fun\nb2@!fun\nc!=\ne@!@\ne#!0\n"
    run(opened+request("!"), opened+"R0\nt!\n")
    run(opened+request("!"), opened+"U!\nt!!\n", 2, "missing goal")
    run(opened+request("!"), opened.replace("d!p", "d!q")+"R0\nt!\n", 2, "missing goal")
    run(opened+request("!")*3, opened+"R0\nt!\n")
    print("PASS: alpha, open goals, distinct free names, hypotheses")

    def poly(a, b):
        # x = x for x : a -> b. Two differently named variables must
        # stay distinct, even if a bijection swaps their spellings.
        return header+f"b0bool\na{a}\na{b}\nb2@!fun\nb2!0fun\nb2@!fun\nc!=\nd#x\ne@@!\ne0!@\n"

    poly_goal = poly("?21", "?22")+request("!")+"/!POLY\n"
    poly_proof = poly("?22", "?21")+"R#\nt!\n/!POLY\n"
    step = Path(tmp)/"renaming"
    assert '"POLY"' in run(poly_goal, poly_proof, flags=["--save-suffix", step])
    assert sum(line.startswith("T") for line in step.read_text().splitlines()) == 1
    run(poly_goal, poly("A", "A")+"R#\nt!\n", 2, "missing goal")
    run(poly("A", "A")+request("!"), poly_proof, 2, "missing goal")
    run(poly("A", "B")+request("!"), poly_proof)
    print("PASS: simultaneous type renaming, repeated variables and no specialization")

    # Put another type before box, shifting its number from 3 to 4.
    # Convert the absolute references in the second block to distances.
    extra = box.replace("box", "bag").replace("pack", "fold").replace("BOX_REP", "BAG_REP")
    later = box[len(header):].replace("e)3!", "e)-B!").replace("e&2!", "e&-F!")
    later = later.replace("b2 0!fun", "b2-B!fun")
    assert "goal 1 at proof claim 6" in run(box+request("!"), extra+later)
    run(box+request("!"), box.replace("box", "bag"), 2, "unknown type operator")
    run(box+request("!"), box.split("D!\n", 1)[0], 2, "missing goal")
    run(box.replace("]pack]unpack]", "]unpack]pack]")+request("!"), box, 2, "A descriptor")
    run(box.replace("A#@", "A!@")+request("!"), box, 2, "A descriptor")
    no_d = box.split("D!\n", 1)[0]
    run(no_d, no_d.replace("pack", "fold"), 2, 'shared definition of type "box"')
    run(no_d, no_d.replace("box", "bag"), 2, 'shared definition of constant "pack"')
    run(no_d, no_d.replace("pack", "fold"), 0, "allowed by", allow)
    def parameter(name):
        return no_d.replace("aA", "a"+name).replace("]A]", "]"+name+"]")

    run(parameter("?71"), parameter("?92"))
    run(parameter("?71"), parameter("?92").replace("]?92]", "]?32]"), 2, "shared definition")
    run(parameter("A"), parameter("B"), 2, "shared definition")
    run(box+request("!"), box.replace("aA", "a?9").replace("]A]", "]?9]"),
        100, "next pin 1", allow)
    print("PASS: D pins, extra type, type names and conversion order")

    suffix = Path(tmp)/"suffix"
    command = [args.binary, "--show-task", "--save-suffix", suffix, "tests/goals.50", "tests/truth.50"]
    shown = subprocess.check_output(command, text=True)
    assert shown.startswith("goal ") and "pin 1 constant T " in shown
    assert "accepted 2 goals with 1 declaration check\n" in shown
    assert 'goal 1 at proof claim 8 "TRUTH"' in shown and 'goal 2 at proof claim 2 "IDENTITY"' in shown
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
    # The unrequested BIT0 claim is absent from the ordinary prune.
    # Both files still contain the original C definition.
    out = subprocess.check_output([args.binary, "--expect", "0", base/"raw.50",
                                   base/"pruned.50"], text=True)
    assert "0 goals with 9 declaration checks" in out
    print("PASS: zero requests with nine axiom pins, BIT0 without t")

if args.multi:
    base = Path("build/task-example")
    with TemporaryDirectory() as tmp:
        suffix = Path(tmp)/"proof-suffix"
        out = subprocess.check_output([args.binary, "--expect", "2", "--save-suffix", suffix,
                                       base/"coin-goals.50", base/"coin-proof.50"], text=True)
        assert "accepted 2 goals" in out and '"COIN_INJECTIVE"' in out and '"COIN_EVAL"' in out
        assert any(line.startswith("T") for line in suffix.read_text().splitlines())
        print(out, end="")
