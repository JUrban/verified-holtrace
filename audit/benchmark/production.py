"""Measure regenerated proofs. Never use a diagnostic tag as proof input."""
import argparse
from collections import Counter
import csv
import hashlib
from itertools import compress
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

from attribution import COUNTS, RULE_STAGES, RUN
from shortening import sha, check_native, check_pruned, prepare, transform

MODES = ("baseline", "sym", "spec", "both", "reuse", "combined")
PREFIX = "75c924c7429c8ac8f003b613dfce847f1c3addfe0fe8f15c9c688cee22f01a8f"
EXPORT = b"/#ONE_OR_PRIME\n"


def prefix(raw):
    if not raw.endswith(EXPORT):
        raise ValueError("unexpected named export")
    body = raw[:-len(EXPORT)]
    if hashlib.sha256(body).hexdigest() != PREFIX:
        raise ValueError("unexpected baseline")
    return body


def materialize(raw):
    # The export names the third-last claim, a closed t@. Three more
    # terms have been added since then. Make that theorem last for EOF.
    if not re.search(rb"\nt@\nR&\ne[^\n]+\nt!\nE[^\n]+\ne[^\n]+\ne[^\n]+\nt!\n"
                     + re.escape(EXPORT) + rb"\Z", raw):
        raise ValueError("unexpected end of ONE_OR_PRIME export")
    return raw + b"S#\nt%\n"


def labels(dir):
    table = [("<unknown>",0,"-")]
    for line in (dir/"raw.50.tsv").read_text().splitlines():
        ident, file, row, name = line.split("\t")
        if int(ident) != len(table):
            raise ValueError("bad phrase index")
        table.append((file,int(row),name))
    codes = list(struct.iter_unpack(">II", (dir/"raw.50.ids").read_bytes()))
    if any(max(pair) >= len(table) for pair in codes):
        raise ValueError("unknown phrase")
    return table, codes


def survivors(codes, mask):
    if len(mask) != len(codes) or mask.count(0)+mask.count(1) != len(mask):
        raise ValueError("bad claim selection")
    return list(compress(codes, mask))


def reductions(tmp):
    """Price a regenerated proof again after exactly the FLT rewrite sequence."""
    costs = {}
    src = tmp/"pruned.50"
    for stage in tuple(COUNTS)[2:]:
        raw = tmp/(stage+".raw")
        if stage == "shortened":
            simple, reps, _, _ = prepare("prime", src, tmp)
            transform(raw, "build/redirect", simple, reps)
        else:
            mode = "subsume" if stage == "subsumed" else stage
            subprocess.run(["build/sequents", src, "--"+mode, raw],
                           stdout=subprocess.DEVNULL, check=True)
        check_native(raw, "prime")
        src = tmp/(stage+".50")
        costs[stage] = check_pruned(raw, src, "prime", "ONE_OR_PRIME")
    return costs


def measure(dir, tmp, baseline):
    raw = (dir/"raw.50").read_bytes()
    if baseline:
        prefix(raw)
    full = tmp/"all.50"
    full.write_bytes(materialize(raw))
    both = check_native(full, "prime")
    after = check_pruned(dir/"raw.50", tmp/"pruned.50", "prime", "ONE_OR_PRIME", tmp/"map")
    table, codes = labels(dir)
    chosen = survivors(codes, (tmp/"map").read_bytes())
    if len(codes)+1 != both["claims"] or len(chosen) != after["claims"]:
        raise ValueError("wrong number of tags")
    sites = Counter(pair[1] for pair in chosen)
    active = Counter(pair[0] for pair in chosen)

    def ranking(counts):
        return [dict(file=table[k][0], line=table[k][1], binding=table[k][2], claims=n)
                for k, n in counts.most_common(12)]

    return dict(raw_claims=len(codes), raw_bytes=len(raw), raw_sha256=sha(dir/"raw.50"),
                all_with_final_copy=both, pruned=after, reduced=reductions(tmp),
                top_sites=ranking(sites),
                top_phrases=ranking(active), unknown_sites=sites[0], unknown_phrases=active[0])


def same_history(traces):
    # Compare in a shared dictionary, including order and binder spellings.
    return subprocess.check_output(["build/join-fermat","--contexts",*traces], text=True).strip()


def report(base):
    results = {}
    raw, pruned = [], []
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        for mode in MODES:
            work = base/mode
            if not work.is_dir():
                location = subprocess.check_output([sys.executable,"scripts/producer.py",mode],
                                                   text=True).strip()
                Path(location).rename(work)
            folder = Path(tmp)/mode
            folder.mkdir()
            results[mode] = measure(work, folder, mode == "baseline")
            raw.append(work/"raw.50")
            pruned.extend(folder/(stage+".50") for stage in list(COUNTS)[1:])
        contexts = dict(raw=same_history(raw), pruned_and_reduced=same_history(pruned))
    return dict(image=sha(Path("build/verified-holtrace.image")), prefix=PREFIX,
                contexts=contexts, runs=results)


def linked(dir, folder):
    """Match directly recorded sites to their surviving slots in FLT."""
    data = prefix((dir/"raw.50").read_bytes())
    with (RUN/"seg.0001.50").open("rb") as first:
        if first.read(len(data)) != data:
            raise ValueError("different initial segment")
    table, codes = labels(dir)
    with (folder/"positions").open("rb") as positions:
        for i in re.finditer(rb"^t", data, re.M):
            if struct.unpack("=Q", positions.read(8))[0] != i.start():
                raise ValueError("claim did not survive joining in place")
        if positions.tell() != 8*len(codes) or struct.unpack("=Q", positions.read(8))[0] < len(data):
            raise ValueError("unexpected joined prefix")

    columns = {}

    def record(name):
        columns[name+"_active"] = Counter(a for a, _ in codes)
        columns[name+"_site"] = Counter(b for _, b in codes)

    for stage in COUNTS:
        if stage != "joined":
            with (folder/(stage+".map")).open("rb") as stream:
                codes = survivors(codes, stream.read(len(codes)))
        if stage == "joined" or stage in RULE_STAGES:
            record(stage)
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    out.writerow(["file","line","binding",*columns])
    for i, label in enumerate(table):
        counts = [col[i] for col in columns.values()]
        if any(counts):
            out.writerow([*label, *counts])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--dir", type=Path, default=Path("build/producer-study"))
    parser.add_argument("--link", type=Path, help="directory with the FLT maps")
    args = parser.parse_args()
    if args.link:
        linked(args.dir/"baseline", args.link)
    else:
        args.dir.mkdir(exist_ok=True)
        print(json.dumps(report(args.dir), indent=2))
