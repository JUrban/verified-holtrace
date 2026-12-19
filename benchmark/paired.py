"""One core, same input, warm page cache and alternating order in successive pairs."""
import argparse
import json
from pathlib import Path
import statistics
import sys
from run import check_reference, digest, machine, run

info = machine()
parser = argparse.ArgumentParser()
modes = parser.add_mutually_exclusive_group()
modes.add_argument("--hint-c", action="store_true")
modes.add_argument("--library", choices=("prime", "multi"))
modes.add_argument("--base", action="store_true")
modes.add_argument("--snapshot", action="store_true")
modes.add_argument("--origin", action="store_true")
proof = parser.add_mutually_exclusive_group()
for key in ("instances", "closed", "lambda", "atoms", "atoms-partitioned", "sparse"):
    proof.add_argument("--"+key, dest="instances", action="store_const", const=key,
                       help="use the pinned Fermat proof from the "+key+" pass")
for field in ("c", "candidate", "path"):
    parser.add_argument(field)
args = parser.parse_args()
c, candidate, path = args.c, args.candidate, args.path
fingerprint = digest(path)
target = args.library or "fermat"
expected = None
linked = candidate in ("build/verified-holtrace", "build/checker-fused")
if args.instances == "sparse":
    from challenge import programs as release_programs
    if not (args.snapshot or args.base) or candidate != "build/verified-holtrace":
        raise ValueError("use --snapshot or --base with the released checker")
    data = json.loads(Path(__file__).with_name("challenge-sparse.json").read_text())
    after = data["proof"]
    if (fingerprint != after["sha256"] or path != "build/fermat-sparse.50"
            or release_programs()["x86"]["image"] != data["programs"]["x86"]["image"]):
        raise ValueError("wrong checker or sparse proof")
    expected = after["reference"]
    info.update(claims=after["claims"],page_advice=args.snapshot)
elif args.instances:
    if not (args.snapshot or args.base) or not linked:
        raise ValueError("use --snapshot or --base with a linked checker")
    stem = "partition-atoms" if args.instances == "atoms-partitioned" else args.instances
    data = json.loads(Path(__file__).with_name(f"{stem}-fermat.json").read_text())
    if (data["image"] != digest("build/verified-holtrace.image")
            or fingerprint != data["after"]["sha256"] or path != f"build/fermat-{args.instances}.50"):
        raise ValueError("wrong checker or instance proof")
    expected = data["after"]["reference"]
    info["claims"] = data["after"]["claims"]
elif fingerprint != {
        "prime": "dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631",
        "multi": "7d5960716543bdd12c7e2aaddbf97073527f657e8c5f9527a796b6dafc3a8710",
        "fermat": "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36",
}[target]:
    raise ValueError("unexpected proof")
if args.origin:
    if (c, candidate) not in [(f"build/{prefix}-control", f"build/{prefix}-direct")
                              for prefix in ("origin", "mask")]:
        raise ValueError("use a matched pair of projection probes")
    info["control"] = "compact with graph dump disabled"
elif args.snapshot:
    if c != "build/reference-snapshot/holtrace-verify" or candidate not in (
            "build/verified-holtrace",
            "build/checker-fused", "build/typed-start", "build/typed-mask-start", "build/typed-near-start", "build/typed-scan-start",
            "build/typed-late-start", "build/typed-refs-start", "build/typed-marker-start", "build/typed-quartet-start"):
        raise ValueError("use the reserved snapshot and the linked starter with page hints")
    info["c_variant"] = "reference-thp.py --snapshot"
elif args.library:
    if c != "build/holtrace-20261122/holtrace-verify" or candidate not in (
            "build/verified-holtrace", "build/typed-library", "build/typed-adapt"):
        raise ValueError("use unmodified C and the linked library binary")
    image = digest(candidate+".image")
    if image != {
            "build/verified-holtrace": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
            "build/typed-library": "c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc",
            "build/typed-adapt": "2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8",
    }[candidate]:
        raise ValueError("unexpected linked checker")
    info.update(target=target, checker_image=image, page_advice=False)
elif args.base:
    if c != "build/holtrace-20261122/holtrace-verify" or candidate not in (
            "build/verified-holtrace",
            "build/checker-fused", "build/typed-start-base", "build/typed-near-base", "build/typed-scan-base", "build/typed-late-base", "build/typed-refs-base", "build/typed-marker-base", "build/typed-quartet-base"):
        raise ValueError("use unmodified C and the linked starter without explicit page hints")
    info["page_advice"] = False
elif args.hint_c:
    if Path(c) != Path("build/reference-thp/holtrace-verify"):
        raise ValueError("use the separately built reference with page advice")
    info["c_variant"] = "reference-thp.py"
programs = [dict(binary=b, sha256=digest(b)) for b in (c, candidate)]
if args.base or args.snapshot:
    image = digest(candidate+".image")
    if image != {
            "build/checker-fused": "9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f",
            "build/verified-holtrace": "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f",
            "build/typed": "c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc",
            "build/typed-mask": "7815c641bcebe364abf05560924b757256e3d2e18ff6b2a6a080ee27e668c063",
            "build/typed-near": "2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8",
            "build/typed-scan": "60cb8cf93942531ed1f4bb9c970923841c080802a221a6c024ba8032dbf5d63b",
            "build/typed-quartet": "7bb1667bef311885d89290b543c0bac2db1492a6626c4929f5070b1fd643efc3",
            "build/typed-marker": "6bf2b259bdbb67d4ea9e40fe3e62d3db2975ca60a6789262456bdfbec835aee9",
            "build/typed-refs": "44347f7a37566b3f1c4cca6981e698a4abd3aff4aa8066c1b963baac2a1677a2",
            "build/typed-late": "83db34c2f53ba4ac31f5f4c63bea1406f17d72f442d8d2e985c180b7256e4092",
    }[candidate.removesuffix("-base").removesuffix("-start")]:
        raise ValueError("unexpected linked checker")
    info["checker_image"] = image
if not args.origin:
    variant = "snapshot" if args.snapshot else "hint" if args.hint_c else "original"
    programs[0]["image_sha256"] = check_reference(c, variant)
sample_pages = args.hint_c or args.base or args.snapshot
# Leave time to read smaps even if locality reduces the wall time below 65 s.
if args.instances:
    delay = 24 if args.instances == "sparse" else 30
elif linked or candidate.startswith(("build/typed-near-", "build/typed-scan-", "build/typed-late-",
                                     "build/typed-refs-", "build/typed-marker-", "build/typed-quartet-")):
    delay = 45
else:
    delay = 65
if delay != 65:
    info["page_sample_delay_s"] = delay
huge_pages = linked and args.snapshot
if linked:
    info["checker_arguments"] = (["--huge-pages"] if huge_pages else []) + [target, path]
pairs = []
rounds = 4 if args.instances == "sparse" else 25 if target == "prime" else 5
for i in range(rounds):
    order = [i % 2, 1 - i % 2]
    pair = []
    for j in order:
        program = programs[j]
        verdict, timing = run(program["binary"], path, bool(j) or args.origin, faults=sample_pages or bool(args.library),
                              sample_pages=sample_pages, sample_delay=delay, target=target,
                              huge_pages=bool(j) and huge_pages, reference_verdict=expected)
        if verdict != program.setdefault("verdict", verdict):
            raise ValueError("verdict changed")
        pair.append(dict(program=j, **timing))
        print(i+1, pair[-1], file=sys.stderr, flush=True)
    pairs.append(pair)
for j, program in enumerate(programs):
    if digest(program["binary"]) != program["sha256"]:
        raise ValueError("binary changed")
    times = [r["wall_s"] for pair in pairs for r in pair if r["program"] == j]
    program.update(median_s=statistics.median(times), range_s=[min(times), max(times)])
if digest(path) != fingerprint:
    raise ValueError("input changed")
ratios = []
for pair in pairs:
    wall = {r["program"]: r["wall_s"] for r in pair}
    ratios.append(wall[1]/wall[0])
info["direct_over_control" if args.origin else "candidate_over_c"] = ratios
print(json.dumps(dict(**info, programs=programs, pairs=pairs, file=path, size=Path(path).stat().st_size,
                      median_ratio=statistics.median(ratios),
                      sha256=fingerprint), indent=2))
