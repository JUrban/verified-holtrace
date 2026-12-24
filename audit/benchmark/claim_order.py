"""Untrusted per-claim diagnostic. No generated source enters the proof or checker."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

upstream = Path("build/holtrace-20261122")
source = (upstream / "holtrace-verify.c").read_text()
hooks = [
    ("typedef long long num;", "#include <string.h>\nstatic int diagnostic_rename;\n", 1),
    ("// ===== theorem operations", Path("benchmark/claim_order.c").read_text(), 1),
    ("  hypotheses_merge(result,&h,&H);", "  diagnostic_union(&h,&H);\n", 1),
    ("  hypotheses_sort(hypotheses);", "  diagnostic_map(hypotheses);\n", 2),
    ("  vector_term_ptr_empty(&infhyp);", "  diagnostic_claim(lastinftag,&infhyp);\n", 1),
]
for anchor, code, count in hooks:
    if source.count(anchor) != count:
        raise ValueError(f"source mismatch at {anchor}")
    source = source.replace(anchor, code + anchor)
if source.count("    if (!collision) {") != 2:
    raise ValueError("unexpected capture handling")
source = source.replace("    if (!collision) {",
                        "    if (!collision) {\n      diagnostic_rename |= vprimes != 0;")
if source.count("  verify();\n") != 1:
    raise ValueError("unexpected verifier entry")
source = source.replace("  verify();\n", "  verify();\n  diagnostic_report();\n")
Path("build/claim_order.c").write_text(source)
subprocess.run(["gcc", "-O3", "-fwrapv", "-Wall", "-Wextra", "-I", upstream,
                "-o", "build/claim_order", "build/claim_order.c",
                upstream / "in.o", upstream / "maybesandbox.o"], check=True)

fields = ["tested", "order", "collapsed", "representative", "first_line", "renamed"]
results = []
for name in sys.argv[1:]:
    with open(name, "rb") as f:
        digest = hashlib.sha256()
        for block in iter(lambda: f.read(1 << 20), b""):
            digest.update(block)
        f.seek(0)
        data = subprocess.check_output(["build/claim_order"], stdin=f, text=True)
    by_rule = {}
    for line in data.splitlines():
        tag, *nums = line.split()
        by_rule[tag] = dict(zip(fields, map(int, nums), strict=True))
    totals = {k: sum(row[k] for row in by_rule.values()) for k in fields if k != "first_line"}
    totals["mismatches"] = sum(totals[k] for k in fields[1:4])
    if not by_rule:
        raise ValueError(f"no records in {name}")
    results.append(dict(file=Path(name).name, sha256=digest.hexdigest(), totals=totals, rules=by_rule))
print(json.dumps(results, indent=2))
