"""Exercise fresh and resumed proof production with real linked checkers."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, "benchmark")
from reduce import reproduce, stages


assert [name for name,_,_ in stages("fermat","data")] == [
    "shortened","subsumed","instances","closed","lambda","atoms","data"]
with TemporaryDirectory(dir="build") as directory:
    work = Path(directory)
    for name, n in (("shortened",89763),("atoms",84806),("data",84994),("instances",82818),("lambda",79988)):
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
print("PASS: sharing, specialization, resumed checks and rejection of altered cached proofs")
