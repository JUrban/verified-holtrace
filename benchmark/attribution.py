"""Trace surviving theorem slots back to the innermost source-file load."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from contextlib import ExitStack
import csv
from io import BytesIO
from itertools import accumulate, compress
import json
import mmap
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile

from reduce import reproduce, stages
from shortening import sha

RULES = "RUBEFPVZSTXCDA"
MARK = re.compile(rb"@@(FB|FE) (.+?) (ok=true )?cpu=[0-9.]+ seg=(\d+) bytes=(\d+)(?: rss_kb=\d+)?@@")
RUN = Path("build/flt/run")
RULE_STAGES = ("pruned", "atoms", "data")
CHAIN = stages("fermat", "data")
COUNTS = dict(joined=207386250, pruned=CHAIN[0][1]["sequents"]["claims"])
COUNTS.update((name, result["claims"]) for name, _, result in CHAIN)


def boundaries(log, segments):
    """Emit the file in scope just BEFORE each exporter byte boundary."""
    stack = []
    start = seg = 0
    with log.open("rb") as stream:
        for line in stream:
            if b"@@FB " not in line and b"@@FE " not in line:
                continue
            match = MARK.search(line)
            if not match:
                raise ValueError("unrecognized file marker")
            op, path, ok, cut, end = match.groups()
            cut, end = int(cut), int(end)
            if not (1 <= cut <= len(segments) and seg <= cut and start <= end <= segments[cut-1]
                    and (cut == 1 or end >= segments[cut-2])):
                raise ValueError(f"inconsistent cut {cut} or byte position {end}")
            if end > start:
                yield stack[-1] if stack else "<outside>", end
            start, seg = end, cut
            rel = re.search(rb"(?:^|/)((?:hol-light-trace|tree)/.+)$", path)
            if not rel:
                raise ValueError(f"unknown source {path!r}")
            name = str(PurePosixPath(rel[1].decode()))
            if op == b"FB" and not ok:
                stack.append(name)
            elif not (op == b"FE" and ok and stack and stack.pop() == name):
                raise ValueError(f"unmatched file marker for {name}")
    if stack or seg != len(segments):
        raise ValueError("incomplete exporter log")
    yield "<outside>", segments[-1]
    yield "<final INST>", 2**64


def split_pid(log, ends, limits):
    """Bound the final top-level phrase using the two rounded MB counters."""
    # The pinned driver runs the memory hook just after each phrase that
    # crosses its time threshold. Assert the observed consecutive numbers.
    marker = re.compile(rb"@@HTMEM .*?seg=(\d+) seg_mb=(\d+) total_mb=(\d+) .*?phrases=(\d+)@@")
    seq = []
    with log.open("rb") as stream:
        active = False
        for line in stream:
            if b"/FLT/cyclotomic_class.ml " in line and b"@@FB " in line:
                active = True
            if not active:
                continue
            if line.startswith(b"val CYCLOTOMIC_FIELD_PID_1"):
                seq.append(line.split()[1])
            found = marker.search(line)
            if found:
                seq.append(tuple(map(int, found.groups())))
            if b"/FLT/cyclotomic_class.ml " in line and b"@@FE " in line:
                break
    if (len(seq) != 4 or seq[::2] != [b"CYCLOTOMIC_FIELD_PID_11", b"CYCLOTOMIC_FIELD_PID_13"]
            or seq[1][-1]+1 != seq[3][-1]):
        raise ValueError("unexpected phrase markers")

    def interval(point):
        seg, offset, total, _ = point
        base = ends[seg-2] if seg > 1 else 0
        a, b = base + offset*10**6, total*10**6
        return max(a,b), min(a,b)+10**6

    lo, hi = interval(seq[1])
    last, stop = interval(seq[3])
    name = "tree/FLT/cyclotomic_class.ml"
    [i] = [j for j, (file, _) in enumerate(limits) if file == name]
    end = limits[i][1]
    if not (limits[i-1][1] <= lo < hi <= last <= end < stop):
        raise ValueError("phrase and file counters disagree")
    limits[i:i+1] = [(name, lo), ("<boundary>", hi), ("<PID_13>", end)]
    return lo, hi, end


def tally(row, name, codes):
    if codes.translate(None, RULES.encode()):
        raise ValueError("bad rule stream")
    for tag in RULES:
        row[name+"_"+tag] += codes.count(ord(tag))


def norm_rules(folder, actual, prefix):
    """Check that the original rule tags survive in exactly the selected order."""
    before = (folder/"data.rules").read_bytes()
    selection = (folder/"norms.map").read_bytes()
    if (len(before) != len(selection) or selection.translate(None, b"\x00\x01")
            or not 0 <= prefix <= len(actual)
            or bytes(compress(before, selection)) != actual[prefix:]):
        raise ValueError("rule stream disagrees with norm replacement map")
    return BytesIO(actual[prefix:])


def account(folder, limits, counts, rule_stages=RULE_STAGES, extra_rules=None):
    names = list(counts)
    result = defaultdict(Counter)
    with ExitStack() as context:
        def read(name):
            return context.enter_context((folder/name).open("rb"))
        indices = read("positions")
        buf = context.enter_context(mmap.mmap(indices.fileno(), 0, access=mmap.ACCESS_READ))
        offsets = context.enter_context(memoryview(buf).cast("Q"))
        if len(offsets) != counts["joined"]:
            raise ValueError("wrong number of input slots")
        masks = {name:read(name+".map") for name in names[1:]}
        rules = {name:read(name+".rules") for name in rule_stages}
        if extra_rules:
            rules.update(extra_rules)
        start = 0
        for file, end in limits:
            stop = bisect_left(offsets, end, lo=start)
            if start == stop:
                continue
            row = result[file]
            n = stop - start
            row["joined"] += n
            start = stop
            for name, stream in masks.items():
                bits = stream.read(n)
                remaining = bits.count(1)
                if len(bits) != n or remaining + bits.count(0) != n:
                    raise ValueError(f"bad {name} map")
                row[name] += remaining
                n = remaining
                if name in rules:
                    codes = rules[name].read(n)
                    if len(codes) != n:
                        raise ValueError("short rule stream")
                    tally(row, name, codes)
        if start != len(offsets) or any(stream.read(1) for stream in [*rules.values(), *masks.values()]):
            raise ValueError("unused slots")
    totals = Counter()
    for row in result.values():
        totals.update(row)
    if {name:totals[name] for name in names} != counts:
        raise ValueError("unexpected retained counts")
    return result


def concentration(amounts):
    sizes = sorted((n for n in amounts if n), reverse=True)
    total = sum(sizes)
    half = next((i for i,n in enumerate(accumulate(sizes), 1) if 2*n >= total), 0)
    return dict(claims=total, files=len(sizes), top_ten=sum(sizes[:10]), files_for_half=half)


def history(folder, counts, result, actual, prefix):
    """Compare the first and last producing opcode at each surviving old slot."""
    before = (folder/"pruned.rules").read_bytes()
    subsequent = list(counts)
    for stage in subsequent[subsequent.index("pruned")+1:]:
        mask = (folder/(stage+".map")).read_bytes()
        if len(mask) != len(before) or mask.translate(None, b"\x00\x01"):
            raise ValueError(f"invalid selection for {stage}")
        before = bytes(compress(before,mask))
        if len(before) != counts[stage]:
            raise ValueError(f"unexpected selection size for {stage}")
    pairs = Counter(zip(before.decode("ascii"), actual[prefix:].decode("ascii"), strict=True))
    files = [row for name,row in result.items() if not name.startswith("<")]
    summary = {}
    for tag in RULES:
        origins = {x:pairs[x,tag] for x in RULES if pairs[x,tag]}
        key = "norms_"+tag
        total = sum(row[key] for row in result.values())
        fresh = result["<new norm proofs>"][key]
        if fresh+sum(origins.values()) != total:
            raise ValueError(f"inconsistent sources of {tag}")
        summary[tag] = dict(total=total, new=fresh, pruned_tags=origins,
                            sources=concentration(row[key] for row in files))
    if sum(item["total"] for item in summary.values()) != len(actual):
        raise ValueError("unaccounted claims")
    return dict(sources=concentration(row["norms"] for row in files), rules=summary)


def collect(folder, paths):
    """Recreate sidecars from the cuts and fresh reductions, ignoring caches."""
    folder.mkdir()
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        tmp = Path(tmp)
        with (tmp/"joined").open("wb") as out:
            subprocess.run(["build/join-fermat","--origins",folder/"positions",*paths],
                           stdout=out, check=True)
        with (tmp/"joined").open("rb") as src, (tmp/"pruned").open("wb") as out:
            subprocess.run(["build/retained",folder/"pruned.map","FERMAT_LAST_THEOREM"],
                           stdin=src, stdout=out, check=True)
        if sha(tmp/"pruned") != CHAIN[0][1]["source"]:
            raise ValueError("different pruned proof")
        reproduce("fermat", "data", tmp, maps=folder)
        for stage in RULE_STAGES:
            path = tmp/("pruned" if stage == "pruned" else f"fermat-{stage}.50")
            with path.open("rb") as src, (folder/(stage+".rules")).open("wb") as out:
                subprocess.run(["build/claim-rules"], stdin=src, stdout=out, check=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--collect", action="store_true")
    parser.add_argument("--norms", action="store_true", help="show counts after reproving the norms")
    parser.add_argument("--rule-history", action="store_true",
                        help="compare pruned and final opcodes on surviving slots")
    parser.add_argument("--collect-norms", action="store_true",
                        help="generate the extra mask after --collect and make challenge")
    parser.add_argument("--pid", action="store_true",
                        help="also bound PID_13 when the two timed phrase markers exist")
    parser.add_argument("--dir", type=Path, default=Path("build/attribution"))
    args = parser.parse_args()
    cuts = json.loads(Path(__file__).with_name("segments-20.json").read_text())["segments"]
    paths = [RUN/item["file"] for item in cuts]
    ends = []
    total = 0
    for item, path in zip(cuts, paths, strict=True):
        if path.stat().st_size != item["trace"]["bytes"] or sha(path) != item["sha256"]:
            raise ValueError(f"wrong input {path}")
        total += path.stat().st_size
        ends.append(total)
    limits = list(boundaries(RUN/"trace.log", ends))
    if args.collect:
        collect(args.dir, paths)
    counts = dict(COUNTS)
    extra = {}
    if args.collect_norms or args.norms or args.rule_history:
        from norm_proof import generate, fragments, merge, OUTPUT, DATA
        new = json.loads(Path(__file__).with_name("challenge-norms.json").read_text())["proof"]
        prefix = json.loads(Path(__file__).with_name("norm-cost.json").read_text())["new"]["claims"]
        if sha(OUTPUT) != new["sha256"]:
            raise ValueError("different norm proof")
        if args.collect_norms:
            if sha(DATA) != CHAIN[-1][2]["sha256"]:
                raise ValueError("different source or candidate")
            with tempfile.TemporaryDirectory(dir="build") as work:
                tmp = Path(work)
                aux = fragments(generate((tmp/"session").resolve()), tmp)
                candidate, _ = merge(aux, DATA, tmp, trace=True)
                subprocess.run(["cmp", candidate, OUTPUT], check=True)
                saved = args.dir/"norms.map"
                if saved.exists():
                    subprocess.run(["cmp", saved, tmp/"norms.map"], check=True)
                else:
                    saved.hardlink_to(tmp/"norms.map")
        counts["norms"] = new["claims"] - prefix
        with OUTPUT.open("rb") as source:
            actual = subprocess.check_output(["build/claim-rules"], stdin=source)
        extra["norms"] = norm_rules(args.dir, actual, prefix)
    if args.pid:
        lo, hi, end = split_pid(RUN/"trace.log", ends, limits)
    result = account(args.dir, limits, counts, extra_rules=extra)
    if args.pid:
        definite, uncertain = result.pop("<PID_13>"), result.pop("<boundary>")
        print(f"CYCLOTOMIC_FIELD_PID_13 begins in [{lo}, {hi}), ends at {end}", file=sys.stderr)
        for stage in counts:
            if stage not in RULE_STAGES and stage != "norms":
                continue
            print(stage, definite[stage], definite[stage]+uncertain[stage], file=sys.stderr)
        result["tree/FLT/cyclotomic_class.ml"].update(definite + uncertain)
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    columns = [*COUNTS] + [stage+"_"+tag for stage in RULE_STAGES for tag in RULES]
    rank = "atoms"
    if "norms" in counts:
        result["<new norm proofs>"]["norms"] = prefix
        tally(result["<new norm proofs>"], "norms", actual[:prefix])
        if args.rule_history:
            print(json.dumps(history(args.dir, counts, result, actual, prefix), indent=2))
            return
        columns = ["data","norms"] + ["norms_"+tag for tag in RULES]
        rank = "norms"
    out.writerow(["file", *columns])
    for name in sorted(result, key=lambda x:(-result[x][rank], x)):
        out.writerow([name, *(result[name][key] for key in columns)])


if __name__ == "__main__":
    main()
