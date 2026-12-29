"""Small upstream manifests including a cut in the middle of a phrase."""
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"benchmark"))
import segments as records


with tempfile.TemporaryDirectory() as tmp:
    run = Path(tmp)
    manifest = run/"seg.manifest"
    lines = []
    for k in range(1, 4):
        path = run/f"seg.{k:04d}.50"
        path.write_bytes(b"HOLTrace 1\n")
        lines.append(f"SEG {k} {path} bytes=11 types=0 terms=0 thms=0 infs=0 alive=0 "
                     "named=0 hyp=0 imports=0 hypimports=0 redecl=0")
    manifest.write_text(f"{lines[0]}\n{lines[1]} inside\n{lines[2]} la")
    prefix = records.snapshot(run, None)["segments"]
    assert [row.get("cut") for row in prefix] == [None, "inside"]
    with manifest.open("a") as out:
        out.write("st\n")
    full = records.snapshot(run, None)["segments"]
    assert full[:2] == prefix and full[2]["cut"] == "last"
    for suffix in (" inside last", " last inside", " unknown", " bytes=11",
                   " last\n"+lines[1], " foo=1"):
        manifest.write_text(lines[0]+suffix+"\n")
        try:
            records.snapshot(run, None)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed manifest {suffix!r}")
print("PASS: regular, inside and last segment markers, partial writes and invalid manifests")


def final_run(run):
    """Negative tests use fabricated log fields and a tiny placeholder trace."""
    path = run/"seg.0001.50"
    path.write_bytes(b"HOLTrace 1\n")
    (run/"seg.manifest").write_text(
        f"SEG 1 {path} bytes=11 types=0 terms=0 thms=0 infs=0 alive=0 "
        "named=0 hyp=0 imports=0 hypimports=0 redecl=0 last\n")
    (run/"ccheck.txt").write_text(
        f"CHECK 1 {path} verified 11 bytes, 1 lines, 0 types, 0 terms, 0 infs, 0 thms, "
        "0 typedefs time=0.1s\n")
    (run/"replay.log").write_text(
        f"@@RESTORED seg=1 {path} names_HTL=0 axiom_lines_answered=0 table=0 "
        "axioms=3 definitions=0 typedef_thms=0 cpu=1.0 rss_kb=100@@\n"
        "@@NAMES written=0 used_by_a_later_segment=0 axiom_lines_answered=0 link_failed=0@@\n"
        "@@NAMES-CHECK listed=1 same=1 different=0 missing=0@@\n"
        f"@@FLT-EXPECTED {records.FLT}@@\n@@FLTTHM |- {records.FLT}@@\n"
        "@@FLT hypotheses=0 statement_equal=true statement_aconv=true@@\n"
        + "".join(f"@@AXIOM {a}@@\n" for a in records.AXIOMS)
        + "@@REPLAY-DONE ok=true segments=1 axioms=3 definitions=0 typedef_thms=0 cpu=2@@\n")
    (run/"link.log").write_text(f"SEG 1 {path} lines=1 thms=0 axiom_lines=3 "
                                "(HOL Light axioms 3, linked 0) names=1 (without hypotheses 1) "
                                "constants=0 types=0\n"
                                f"TOP FERMAT_LAST_THEOREM hypotheses=0 sha256={'a'*64}\n"
                                "LINK-OK segments=1 constants=0 types=0 statements_named=1 "
                                "axioms_of_HOL_Light_met=ETA_AX,INFINITY_AX,SELECT_AX\n")
    (run/"driver.log").write_text("GOOD END: FERMAT_LAST_THEOREM re-checked in 1 segments\n")


with tempfile.TemporaryDirectory() as tmp:
    run = Path(tmp)
    final_run(run)
    assert records.snapshot(run, run/"driver.log")["link"].startswith("LINK-OK ")
    for file, old, new in [
        ("driver", "GOOD END", "NO GOOD END"),
        ("link", "segments=1", "segments=2"),
        ("link", "ETA_AX", "OTHER"),
        ("link", "linked 0", "linked 1"),
        ("link", "hypotheses=0", "hypotheses=1"),
        ("replay", "ONE_ONE", "ONTO"),
        ("replay", "axiom_lines_answered=0", "axiom_lines_answered=1"),
        ("replay", "3 <= n", "2 <= n"),
        ("replay", "same=1", "same=0"),
        ("replay", "hypotheses=0", "hypotheses=1"),
        ("replay", "definitions=0", "definitions=1"),
    ]:
        path = run/(file+".log")
        text = path.read_text()
        assert old in text
        path.write_text(text.replace(old, new, 1))
        try:
            records.snapshot(run, run/"driver.log")
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted corrupted field {old!r} in {file}")
        path.write_text(text)
print("PASS: cross-check final statement, names, axioms, context and link report")
