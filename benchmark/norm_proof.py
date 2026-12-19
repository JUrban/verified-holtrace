"""Reprove 62 ring sequents and splice their native derivations into FLT."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from challenge import IMAGE, score
from reduce import reproduce, stages
from shortening import sha

sys.path.insert(0, "scripts")
from norms import certificates, generate

DATA = Path("build/fermat-data.50")
OUTPUT = Path("build/fermat-norms.50")
PRUNER = "build/holtrace-20261122/holtrace-prune"
RAW = "062625bd3927dad149d5269be90788e79cd37a8a88de530995ecc0894ee42c9a"
AUX = "eb038db5f42517ae647d80273598adf0142165852f62683fb83b770f194dc229"


def fragments(export, folder):
    if sha(export) != RAW:
        raise ValueError("unexpected universal ring export")
    _, primes = certificates()
    # The norm proof uses ARB but needs no equation for it. FLT needs
    # the equation, so keep its proof available during the first prune.
    data, n = re.subn(rb"(\nC!ARB\n(?:[cdef][^\n]*\n)*t!\n)", rb"\1/!KEEP_ARB\n",
                      export.read_bytes())
    if n != 1:
        raise ValueError("expected one ARB declaration")
    keep = folder/"keep"
    keep.write_bytes(data)
    del data
    with keep.open("rb") as src:
        data = subprocess.check_output([PRUNER, "KEEP_ARB", *[f"NORM_{q}" for q in primes]],
                                       stdin=src)
    if data.count(b"/!KEEP_ARB\n") != 1:
        raise ValueError("missing ARB proof")
    data = data.replace(b"/!KEEP_ARB\n", b"")
    # HOL Light numbers inferred type variables in load order. Match
    # ring_sub and ring_pow in the locked main file by a bijective rename.
    for a,b in [(190466,1782985), (194342,1786981)]:
        old, new = (f"\na?{i}\n".encode() for i in [a,b])
        if data.count(old) != 1 or new in data:
            raise ValueError("expected a fresh inferred type name")
        data = data.replace(old,new)
    aux = folder/"lemmas"
    aux.write_bytes(data)
    if sha(aux) != AUX:
        raise ValueError("unexpected lemma proof")
    with aux.open("rb") as src:
        subprocess.run(["build/holtrace-20261122/holtrace-verify"],stdin=src,
                       stdout=sys.stderr, check=True)
    return aux


def retained_main(log, selection, total):
    """Undo prefix insertion and restore zeros at coalesced declarations."""
    size = int(re.search(r": \d+ terms, (\d+) claims read,", log)[1])
    dropped = [int(i) for i in re.findall(r"^coalesced (\d+) [XCAD]$", log, re.M)]
    if (len(selection) != size + total - len(dropped) or dropped != sorted(set(dropped))
            or selection.translate(None, b"\x00\x01") or selection[:size].count(1) != size
            or any(i >= total for i in dropped)):
        raise ValueError("unexpected splice map")
    # Insert markers in a single pass rather than moving the whole array.
    result = bytearray(total)
    last = 0
    for k,index in enumerate([*dropped,total]):
        result[last:index] = selection[size+last-k:size+index-k]
        last = index+1
    return result


def merge(aux, src, folder, trace=False):
    joined = folder/"joined"
    with joined.open("wb") as stream:
        r = subprocess.run(["build/join-fermat","--splice",aux,src], stdout=stream,
                           stderr=subprocess.PIPE, text=True)
    if r.returncode:
        raise RuntimeError(r.stderr)
    matches = [list(map(int,m)) for m in re.findall(r"^splice NORM_(\d+) (\d+) (\d+)$",
                                                    r.stderr, re.M)]
    if [q for q,_,_ in matches] != certificates()[1]:
        raise ValueError("not exactly one redirect per prime in order")
    dest = folder/"proof"
    with joined.open("rb") as inp, dest.open("wb") as out:
        cmd = ["build/retained",folder/"selection"] if trace else [PRUNER]
        subprocess.run([*cmd,"FERMAT_LAST_THEOREM"],stdin=inp,stdout=out,check=True)
    if trace:
        total = stages("fermat","data")[-1][2]["claims"]
        mask = retained_main(r.stderr, (folder/"selection").read_bytes(), total)
        (folder/"norms.map").write_bytes(mask)
    return dest, matches


def cost(src, ids, folder):
    roots = folder/"roots"
    roots.write_text("".join(f"{n}\n" for n in ids))
    return json.loads(subprocess.check_output(["build/sequents",src,"--cones",roots]))


def accounting(aux, src, matches, folder):
    qs, old, new = zip(*matches)
    a = cost(src, old, folder)
    b = cost(aux, new, folder)
    if a["unused"] or b["unused"]:
        raise ValueError("unexpected unreachable slots")
    roots = [dict(prime=q, old_slot=x, new_slot=y, old_private=n, new_private=m)
             for q,x,y,n,m in zip(qs, old, new, a.pop("private"), b.pop("private"), strict=True)]
    return dict(data=sha(src), export=RAW, lemmas=sha(aux), old=a, new=b, roots=roots)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--fresh", action="store_true", help="repeat generation even if the final file exists")
    args = parser.parse_args()
    expected = json.loads(Path(__file__).with_name("challenge-norms.json").read_text())
    if expected["programs"]["x86"]["image"] != IMAGE:
        raise ValueError("wrong release")
    have = os.path.lexists(OUTPUT)
    if have and (OUTPUT.is_symlink() or not OUTPUT.is_file() or sha(OUTPUT) != expected["proof"]["sha256"]):
        raise ValueError(f"unrecognized existing file {OUTPUT}")
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        folder = Path(tmp)
        candidate = OUTPUT
        if not have or args.fresh:
            if not DATA.exists():
                reproduce("fermat","data",Path("build"))
            if sha(DATA) != stages("fermat","data")[-1][2]["sha256"]:
                raise ValueError("wrong start file")
            print("Reproving cyclotomic norm identities in HOL Light", file=sys.stderr, flush=True)
            export = generate((folder/"session").resolve())
            aux = fragments(export, folder)
            print("Joining and pruning the complete FLT proof", file=sys.stderr, flush=True)
            candidate, matches = merge(aux, DATA, folder)
            profile = json.loads(Path(__file__).with_name("norm-cost.json").read_text())
            if accounting(aux, DATA, matches, folder) != profile:
                raise ValueError("unexpected dependency profile")
        # Timed checks run from scratch even on a cache hit.
        control = score(Path("build/fermat-pruned.50"), control=True)
        result = score(candidate, reverse=True)
        if control["programs"] != result["programs"] or result["proof"] != expected["proof"]:
            raise ValueError("checker changed or different candidate proof")
        if not have:
            os.link(candidate,OUTPUT)
        result["file"] = str(OUTPUT)
        print(json.dumps(dict(control=control,candidate=result), indent=2))


if __name__ == "__main__":
    main()
