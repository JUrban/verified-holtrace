"""Record closed FLT segments and corroborate upstream logs. Never a proof input."""
import argparse
import hashlib
import json
from pathlib import Path
import re


FLT = (r"forall n x y z. 3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0) "
       r"==> ~(x EXP n + y EXP n = z EXP n)")
AXIOMS = {r"exists f. ONE_ONE f /\ ~ONTO f", "forall P x. P x ==> P ((@) P)",
          r"forall t. (\x. t x) = t"}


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
            require(r[2] == fields[2] and stat["named"] == int(r[3]) and table == int(r[5]) and int(r[6]) == 3,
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
        last = data[-1]["replay"]
        log = complete_lines(run / "link.log")
        link = [s for s in log if s.startswith("LINK-")]
        require(len(link) == 1 and re.fullmatch(
            rf"LINK-OK segments={n} constants={last['definitions']} types={last['typedef_thms']//2} "
            r"statements_named=\d+ axioms_of_HOL_Light_met=ETA_AX,INFINITY_AX,SELECT_AX", link[0]),
            "missing or inconsistent independent link report")
        linked = entries(log, r"SEG (\d+) (\S+) lines=(\d+) thms=(\d+) axiom_lines=(\d+) "
            r"\(HOL Light axioms (\d+), linked (\d+)\) names=(\d+) \(without hypotheses (\d+)\) "
            r"constants=(\d+) types=(\d+)", "SEG ")
        require(set(linked) == set(range(1, n+1)), "incomplete link rows")
        for k, row in enumerate(data, 1):
            m = linked[k]
            c, r = row["c"], row["replay"]
            names = r["names"] + int(k == n)
            require(m[2] == checks[k][2] and
                    [int(m[i]) for i in (3, 4, 5, 7, 8, 9, 11)] ==
                    [c["lines"], c["inferences"], int(m[6])+r["answered"], r["answered"],
                     names, names, c["typedefs"]], f"independent linker mismatch at {k}")
            row["link"] = dict(axioms=int(m[6]), imports=int(m[7]), constants=int(m[10]))
        top = [s for s in log if s.startswith("TOP ")]
        require(len(top) == 1 and re.fullmatch(
            r"TOP FERMAT_LAST_THEOREM hypotheses=0 sha256=[0-9a-f]{64}", top[0]),
            "missing or incorrect linked theorem")
        done = (f"@@REPLAY-DONE ok=true segments={n} axioms=3 definitions={last['definitions']} "
                f"typedef_thms={last['typedef_thms']} ")
        require([s.startswith(done) for s in replay if s.startswith("@@REPLAY-DONE")] == [True],
                "missing or inconsistent replay report")
        for marker, expected in {
            "@@FLT ": ["@@FLT hypotheses=0 statement_equal=true statement_aconv=true@@"],
            "@@FLTTHM ": [f"@@FLTTHM |- {FLT}@@"],
            "@@FLT-EXPECTED ": [f"@@FLT-EXPECTED {FLT}@@"],
            "@@AXIOM ": sorted(f"@@AXIOM {a}@@" for a in AXIOMS),
            "@@NAMES-CHECK ": ["@@NAMES-CHECK listed=1 same=1 different=0 missing=0@@"],
        }.items():
            require(sorted(s for s in replay if s.startswith(marker)) == expected,
                    f"missing, duplicate or incorrect {marker}")
        answered = sum(r["replay"]["answered"] for r in data)
        names = [s for s in replay if s.startswith("@@NAMES ")]
        require(len(names) == 1 and re.fullmatch(
            rf"@@NAMES written={table} used_by_a_later_segment=\d+ "
            rf"axiom_lines_answered={answered} link_failed=0@@", names[0]),
            "replay import resolution incomplete")
        report.update(scope="upstream full-run logs", link=link[0], top=top[0],
                      witnesses=[s for s in replay if s.startswith(("@@FLT","@@NAMES ","@@NAMES-CHECK ","@@AXIOM ",
                                                                  "@@REPLAY-DONE "))])
    return report


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("run", nargs="?", type=Path, default=Path("build/flt/run"))
    cli.add_argument("--final-log", type=Path, help="require a successful full upstream run")
    args = cli.parse_args()
    print(json.dumps(snapshot(args.run, args.final_log), indent=2))
