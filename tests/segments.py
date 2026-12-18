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
