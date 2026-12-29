"""Exact one-hypothesis replacements and dependency accounting."""
import json
from pathlib import Path
import subprocess
import tempfile


def join(first, second, *, error=None):
    a.write_bytes(first)
    b.write_bytes(second)
    r = subprocess.run(["build/join-fermat","--splice",a,b], capture_output=True)
    if error:
        assert r.returncode and error in r.stderr, r.stderr
    else:
        assert r.returncode == 0, r.stderr
        assert b"splice NORM_1 0 3\n" in r.stderr
        assert r.stdout.endswith(b"Z@@\nt!\n/!FERMAT_LAST_THEOREM\n")
        subprocess.run(["build/holtrace-20261122/holtrace-verify"], check=True,
                       capture_output=True, input=r.stdout)


def cones(data, ids):
    a.write_bytes(data)
    b.write_text("".join(f"{n}\n" for n in ids))
    return json.loads(subprocess.check_output(["build/sequents",a,"--cones",b]))


with tempfile.TemporaryDirectory() as work:
    a, b = Path(work)/"a", Path(work)/"b"
    header = b"HOLTrace 1\nb0bool\n"
    axioms = b"d!p\nX!\nt!\nd!q\nX!\nt!\nd!r\nX!\nt!\n"
    export = header + axioms + b"d!s\nU!\nt!!\n/!NORM_1\n"
    main = header + b"d!s\nU!\nt!!\nb2!!fun\nb2@!fun\nc!=\ne@!0\ne#!0\nZ!!\nt!\n/!FERMAT_LAST_THEOREM\n"
    join(export, main)
    join(export.replace(b"t!!",b"t!"), main, error=b"invalid norm export")
    join(export.replace(b"t!!",b"t@!"), main, error=b"unmatched norm export")
    join(export, main.replace(b"d!s",b"d!x"), error=b"unmatched norm export")
    join(export+b"/!NORM_2\n", main, error=b"duplicate norm export")
    # Pure graph fixture. The two cuts each use the same parent.
    graph = header + b"d!s\nU!\nt!!\nS!\nt!!\nS@\nt!!\nZ@!\nt!\n/!top\n"
    stats = cones(graph, [1,2])
    assert stats["shared"] == 1 and stats["private"] == [1,1] and not stats["unused"]
    stats = cones(graph, [1])
    assert stats["private"] == [1] and stats["shared"] == 0
    stats = cones(graph+b"/$also\n", [1,2])
    assert stats["shared"] == 0 and stats["private"] == [1,1]
print("PASS: checked redirection, changed conclusion or hypothesis, shared and exported parents")
