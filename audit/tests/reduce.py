"""Exercise fresh and resumed proof production with real linked checkers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, "benchmark")
from reduce import reproduce, stages


assert [name for name,_,_ in stages("fermat","data")] == [
    "shortened","subsumed","instances","closed","lambda","atoms","data"]
layout = stages("fermat", "atoms-partitioned")
assert layout[:-1] == stages("fermat", "atoms")
assert layout[-1][2]["claims"] == 81168680

with TemporaryDirectory(dir="build") as directory:
    work = Path(directory)
    for name, n in (("shortened",89763),("atoms",84806),("atoms-partitioned",84806),
                    ("data",84994),("instances",82818),("lambda",79988)):
        report = reproduce("prime", name, work)
        assert report["claims"] == n, report
        assert report["checker"] == "accepted prime statement in trace context"
        assert reproduce("prime", name, work) == report
    last = Path(report["file"])
    last.write_bytes(b"HOLTrace 1\n")
    try:
        reproduce("prime","lambda",work)
    except ValueError as exc:
        assert "unrecognized existing file" in str(exc)
    else:
        raise AssertionError("accepted corrupted local certificate")
    assert last.read_bytes() == b"HOLTrace 1\n"
    # Reproduce the layout without any cached stage, then check a restart.
    clean = work/"fresh"
    clean.mkdir()
    padded = Path(reproduce("prime", "atoms-partitioned", clean)["file"])
    assert padded.read_bytes() == (work/padded.name).read_bytes()
    padded.unlink()
    padded.symlink_to((work/padded.name).resolve())
    try:
        reproduce("prime", "atoms-partitioned", clean)
    except ValueError as exc:
        assert "unrecognized existing file" in str(exc)
    else:
        raise AssertionError("accepted symlink in place of a local certificate")
print("PASS: sharing, specialization, term placement, restarts and altered or linked files")
