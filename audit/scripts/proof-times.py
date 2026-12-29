"""Summarize exclusive CPU timings from PROOF_TIMING=1 make prove."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re


def imports(module):
    source = Path("proof", module + ".ml").read_text()
    return set(re.findall(r'^needs "(?:\.\./)+proof/(\w+)\.ml";;', source, re.M))


def reachable(roots):
    unseen, done = set(roots), set()
    while unseen:
        name = unseen.pop()
        done.add(name)
        unseen.update(imports(name) - done)
    return done


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", nargs="?", type=Path, default=Path("build/machine.log"))
    args = parser.parse_args()
    measured = Counter()
    checked = False
    for line in args.log.read_text(errors="replace").splitlines():
        if re.search(r'^(?:# *)?(?:Error[: ]|Exception:)|Parse error|Unbound (value|module)', line):
            raise ValueError("failed proof replay")
        if re.fullmatch(r'(?:# *)?MACHINE_CHECKED', line):
            checked = True
        match = re.search(r'HT_LOAD ([0-9.]+) (.*)', line)
        if match:
            name = re.sub(r'^(?:\.\./)+proof/', 'proof/', match[2])
            measured[name] += float(match[1])
    if not checked or not measured:
        raise ValueError("need a completed, timed machine replay")
    # Keep every other top-level import, including common validator code.
    old = {s + "_semantic" for s in ("unary", "cached", "inference", "seven")}
    direct = imports("machine")
    exclusive = reachable(old) - reachable(direct - old)
    files = sorted("proof/" + s + ".ml" for s in exclusive)
    if not old <= direct or not set(files) <= measured.keys():
        raise ValueError("driver graph or timing log differs from expected build")
    unique = sum(measured[k] for k in files)
    total = sum(measured.values())
    print(json.dumps({
        "scope": "exclusive CPU seconds within timed HOL Light needs calls",
        "total_s": round(total, 6),
        "old_driver_only_s": round(unique, 6),
        "old_driver_only_percent": round(100 * unique / total, 5),
        "old_driver_only_files": {f: round(measured[f], 6) for f in files},
        "largest": {k: round(v, 6) for k, v in measured.most_common(10)},
    }, indent=2))


if __name__ == "__main__":
    main()
