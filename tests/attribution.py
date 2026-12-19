"""Selection order, file boundaries and the real pruner on prime.50."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

sys.path.insert(0, "benchmark")
from attribution import account, boundaries, reproduce, split_pid
from production import EXPORT, materialize, survivors


def reject(call):
    try:
        call()
    except ValueError:
        return
    raise AssertionError("invalid accounting data")


with tempfile.TemporaryDirectory(dir="build") as directory:
    work = Path(directory)
    log = work/"log"
    log.write_text("""@@FB /test/tree/a.ml cpu=1.0 seg=1 bytes=0@@
@@FB /test/hol-light-trace/b.ml cpu=2.0 seg=1 bytes=5@@
@@FE /test/hol-light-trace/b.ml ok=true cpu=3.0 seg=2 bytes=15 rss_kb=1@@
@@FE /test/tree/a.ml ok=true cpu=4.0 seg=2 bytes=18 rss_kb=1@@
""")
    limits = list(boundaries(log, [10, 20]))
    log.write_text(log.read_text().replace("ok=true", "ok=false"))
    reject(lambda: list(boundaries(log, [10, 20])))
    (work/"positions").write_bytes(struct.pack("=6Q", 1, 5, 10, 15, 19, 2**64-1))
    (work/"first.map").write_bytes(bytes([1,0,1,1,0,1]))
    (work/"last.map").write_bytes(bytes([0,1,1,1]))
    (work/"last.rules").write_bytes(b"EPS")

    def read():
        return account(work, limits, dict(joined=6, first=4, last=3), ("last",))

    out = read()
    assert out["tree/a.ml"]["first"] == 2 and out["tree/a.ml"]["last_P"] == 1
    assert out["hol-light-trace/b.ml"]["last_E"] == 1
    assert out["<outside>"]["joined"] == 1 and out["<outside>"]["last"] == 0
    assert out["<final INST>"]["last_S"] == 1
    for bad in ([0,1,1], [0,1,1,1,1], [1,2,1,0], [1,0,0,0]):
        (work/"last.map").write_bytes(bytes(bad))
        reject(read)
    # Intersect total and segment MB ranges across a segment break.
    log.write_text("""@@FB /test/tree/FLT/cyclotomic_class.ml cpu=1.0 seg=2 bytes=2500000@@
val CYCLOTOMIC_FIELD_PID_11 : thm =
@@HTMEM cpu=1 seg=2 seg_mb=1 total_mb=3 files=1 phrases=10@@
val CYCLOTOMIC_FIELD_PID_13 : thm =
@@HTMEM cpu=5 seg=3 seg_mb=1 total_mb=6 files=1 phrases=11@@
@@FE /test/tree/FLT/cyclotomic_class.ml ok=true cpu=5.0 seg=3 bytes=6250000 rss_kb=1@@
""")
    ends = [1500000, 5000000, 6400000]
    points = list(boundaries(log, ends))
    assert split_pid(log, ends, points) == (3000000, 3500000, 6250000)
    assert ("<boundary>", 3500000) in points and ("<PID_13>", 6250000) in points
    log.write_text(log.read_text().replace("phrases=11", "phrases=12"))
    reject(lambda: split_pid(log, ends, list(boundaries(log, ends))))
    # The EOF copy relies on a particular export and distances to the
    # referenced theorem and term. Refuse changes to that suffix.
    raw = b"P!@\nt@\nR&\ne0^&\nt!\nE1CBG!\ne1 0#\ne0!$\nt!\n" + EXPORT
    assert materialize(raw) == raw + b"S#\nt%\n"
    reject(lambda: materialize(raw.replace(b"/#", b"/!")))
    reject(lambda: materialize(raw.replace(b"e0!$\n", b"")))
    assert survivors([7,3,1], bytes([1,0,1])) == [7,1]
    reject(lambda: survivors([1], b""))
    reject(lambda: survivors([1,2], bytes([0,2])))

    # A fresh rewrite with recording enabled must still match both pinned
    # checker verdicts, the digest and the original claim count.
    result = reproduce("prime", "shortened", work, maps=work)
    bits = (work/"shortened.map").read_bytes()
    assert len(bits) == 91068 and bits.count(1) == result["claims"] == 89763
    with Path(result["file"]).open("rb") as src:
        tags = subprocess.check_output(["build/claim-rules"], stdin=src)
    assert len(tags) == result["claims"] and tags.count(b"X") == 3
    for bad in (b"t!\n", b"R!\nE@@\nt!\n", b"R!\n"):
        assert subprocess.run(["build/claim-rules"], input=bad).returncode
print("PASS: nested source files, slot retention, rule accounting and prime replay")
