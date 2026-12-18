"""Record closed FLT segments and corroborate upstream logs. Never a proof input."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def require(test, message):
    if not test:
        raise ValueError(message)


def complete_lines(path):
    if not path.exists():
        return []
    with path.open(encoding="utf-8", errors="replace") as stream:
        return [s.rstrip() for s in stream if s.endswith("\n")]


def entries(lines, pattern, prefix):
    found = {}
    for line in lines:
        if line.startswith(prefix):
            match = re.fullmatch(pattern, line)
            require(match is not None, f"unrecognized {prefix} record {line[:120]}")
            number = int(match[1])
            require(number == len(found)+1, f"out of order {prefix} record {number}")
            found[number] = match
    return found


def snapshot(run, final_log):
    manifest = complete_lines(run / "seg.manifest")
    checks = entries(complete_lines(run / "ccheck.txt"),
        r"CHECK (\d+) (\S+) verified (\d+) bytes, (\d+) lines, (\d+) types, (\d+) terms, "
        r"(\d+) infs, (\d+) thms, (\d+) typedefs time=([.\d]+)s(?: maxrss=(\d+)kB)?", "CHECK ")
    replay = [s for s in complete_lines(run / "replay.log") if s.startswith("@@")]
    require(not any(s.startswith(("@@LINK-FAILED", "@@REPLAY-REFUSED", "@@FOLLOW-GAVE-UP",
                                  "@@FLT-MISSING", "@@REPLAY-DONE ok=false")) for s in replay),
            "upstream replay failure")
    restored = entries(replay,
        r"@@RESTORED seg=(\d+) (\S+) names_HTL=(\d+) axiom_lines_answered=(\d+) table=(\d+) "
        r"axioms=(\d+) definitions=(\d+) typedef_thms=(\d+) cpu=([.\d]+) rss_kb=(\d+)@@",
        "@@RESTORED ")
    data = []
    table = 0
    for k, line in enumerate(manifest, 1):
        fields = line.split()
        require(fields[:2] == ["SEG", str(k)], f"bad segment order at {k}")
        # holtrace_save.ml marks a hard cut within a phrase with "inside".
        # Its HTL exports have the same meaning as at a phrase boundary.
        marker = fields.pop() if fields[-1] in ("inside", "last") else None
        require(marker != "last" or k == len(manifest), "segments after last")
        name = f"seg.{k:04d}.50"
        require(len(fields) >= 3 and Path(fields[2]).name == name, f"bad segment file at {k}")
        stat = {}
        for field in fields[3:]:
            key, _, count = field.partition("=")
            require(key and key not in stat and count.isdecimal(), f"bad field at {k}: {field}")
            stat[key] = int(count)
        require(stat.keys() == {"bytes", "types", "terms", "thms", "infs", "alive",
                "named", "hyp", "imports", "hypimports", "redecl"}, f"bad manifest fields at {k}")
        path = run / name
        require(path.stat().st_size == stat["bytes"], f"file length mismatch at {k}")
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        row = dict(file=name, sha256=digest, trace=stat)
        if marker:
            row["cut"] = marker
        if k in checks:
            c = checks[k]
            require(c[2] == fields[2] and all(int(c[i]) == stat[col]
                    for i, col in [(3,"bytes"),(5,"types"),(6,"terms"),(8,"thms")]),
                    f"C counts or filename mismatch at {k}")
            row["c"] = dict(lines=int(c[4]), inferences=int(c[7]), typedefs=int(c[9]),
                            seconds=float(c[10]), peak_kib=int(c[11]) if c[11] else None)
        if k in restored:
            r = restored[k]
            table += int(r[3])
            require(r[2] == fields[2] and table == int(r[5]) and int(r[6]) == 3,
                    f"replay filename, name count or axiom count mismatch at {k}")
            row["replay"] = dict(names=int(r[3]), answered=int(r[4]), table=table,
                                 axioms=int(r[6]), definitions=int(r[7]), typedef_thms=int(r[8]),
                                 seconds_cpu=float(r[9]), rss_kib=int(r[10]))
        data.append(row)
    report = dict(scope="closed segments only", segments=data)
    if final_log:
        n = len(data)
        require(n > 0 and manifest[-1].endswith(" last") and n == len(checks) == len(restored),
                "incomplete manifest, C verification or restore")
        require(f"GOOD END: FERMAT_LAST_THEOREM re-checked in {n} segments" in complete_lines(final_log),
                "full-run driver did not report success")
        require(any(s.startswith("LINK-OK ") for s in complete_lines(run / "link.log")),
                "missing independent link check")
        for marker in (f"@@REPLAY-DONE ok=true segments={n} axioms=3 ",
                       "@@FLT hypotheses=0 statement_equal=true statement_aconv=true@@",
                       "@@FLTTHM ", "@@FLT-EXPECTED "):
            require(sum(s.startswith(marker) for s in replay) == 1, f"missing/duplicate {marker}")
        require(sum(s.startswith("@@AXIOM ") for s in replay) == 3, "missing axiom statements")
        require(any(s.startswith("@@NAMES ") and s.endswith(" link_failed=0@@") for s in replay),
                "replay import resolution incomplete")
        report.update(scope="upstream full-run logs",
                      witnesses=[s for s in replay if s.startswith(("@@FLT","@@NAMES ","@@AXIOM ",
                                                                  "@@REPLAY-DONE "))])
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("run", nargs="?", type=Path, default=Path("build/flt/run"))
    cli.add_argument("--final-log", type=Path, help="require a successful full upstream run")
    args = cli.parse_args()
    print(json.dumps(snapshot(args.run, args.final_log), indent=2))
