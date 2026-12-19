"""Check the score records and make sure a valid proof of another goal loses."""
from pathlib import Path
from statistics import median
import csv
import json
import subprocess
import sys
import tempfile

sys.path.insert(0, "benchmark")
from challenge import programs, score, CONTROL, IMAGE
from norm_proof import certificates, AUX, RAW, fragments, retained_main
from reduce import stages
from layout_time import LAYOUTS

profiles = []
for name in ("control","data","norms","shared","lifted","merged","share-control"):
    row = json.loads(Path(f"benchmark/challenge-{name}.json").read_text())
    profiles.append(row)
    assert row["programs"]["x86"]["image"] == IMAGE
    assert row["programs"] == profiles[0]["programs"]
    assert row["cpu"] == profiles[0]["cpu"] and not row["page_advice"]
    assert row["order"] == (["c","x86"] if name.endswith("control") else ["x86","c"])
    proof = row["proof"]
    assert proof["checker"] == "accepted fermat statement with 26 declaration checks"
    assert f'{proof["claims"]} thms' in proof["reference"]
    assert all(row["samples"][k]["wall_s"] > 0 and row["samples"][k]["rss_kib"] > 0
               for k in ("x86","c"))
repeat = json.loads(Path("benchmark/challenge-repeat.json").read_text())
for tag, original in [("control",profiles[0]), ("candidate",profiles[2])]:
    for k in ("cpu", "programs", "order", "page_advice", "proof", "file"):
        assert repeat[tag][k] == original[k]
    assert all(v["wall_s"] > 0 and v["rss_kib"] > 0 for v in repeat[tag]["samples"].values())
assert profiles[0]["proof"]["sha256"] == CONTROL
assert profiles[1]["proof"] == stages("fermat","data")[-1][2]
assert profiles[-1]["proof"] == profiles[0]["proof"]
for left,right in zip(profiles,profiles[1:-1]):
    assert right["proof"]["claims"] < left["proof"]["claims"]
    assert right["proof"]["bytes"] < left["proof"]["bytes"]
    assert right["proof"]["terms"] < left["proof"]["terms"]
assert programs()["x86"]["image"] == IMAGE
sparse = json.loads(Path("benchmark/challenge-sparse.json").read_text())
assert sparse["programs"] == profiles[0]["programs"] and not sparse["page_advice"]
assert sparse["cpu"] == profiles[0]["cpu"] and sparse["order"] == ["x86","c"]
assert sparse["proof"]["sha256"] == LAYOUTS["sparse"]
assert sparse["proof"]["checker"] == profiles[0]["proof"]["checker"]
assert sparse["proof"]["claims"] == profiles[5]["proof"]["claims"]
assert f'{sparse["proof"]["claims"]} thms' in sparse["proof"]["reference"]
assert all(v["wall_s"] > 0 and v["rss_kib"] > 0 for v in sparse["samples"].values())
for name,sha in {**LAYOUTS,"merged":profiles[5]["proof"]["sha256"]}.items():
    run = json.loads(Path(f"benchmark/typed-combined-profile-{name}.json").read_text())
    assert run["sha256"] == sha and run["image"] == IMAGE and run["full"]
    assert run["stats"]["claims"] == profiles[5]["proof"]["claims"]
    assert run["stats"]["ops"] == 26 and not run["stats"]["remaining"]
for file,other,pairs,advice in [("layout-huge","palette",2,True),
                                ("layout-baseline-huge","norms",4,True),
                                ("layout-baseline-plain","norms",4,False)]:
    study = json.loads(Path(f"benchmark/{file}.json").read_text())
    assert study["programs"] == profiles[0]["programs"] and study["page_advice"] == advice
    assert study["cpu"] == profiles[0]["cpu"]
    assert study["order"] == ["sparse",other,other,"sparse"] * (pairs//2)
    assert set(study["results"]) == {"sparse",other}
    for version,d in study["results"].items():
        sha = profiles[2]["proof"]["sha256"] if version=="norms" else LAYOUTS[version]
        assert d["verdict"] == profiles[0]["proof"]["checker"] and d["sha256"] == sha
        assert len(d["samples"]) == pairs
        for sample in d["samples"]:
            assert sample["wall_s"] > sample["pages"]["elapsed_s"] >= 24
            assert 0 <= sample["pages"]["anon_huge_kib"] <= sample["pages"]["anonymous_kib"]
            if advice:
                assert sample["pages"]["anon_huge_kib"] > .9999*sample["pages"]["anonymous_kib"]
            else:
                assert sample["pages"]["anon_huge_kib"] == 0
    if other=="norms":
        times = [[s["wall_s"] for s in study["results"][key]["samples"]]
                 for key in ("norms","sparse")]
        savings = [100*(1-y/x) for x,y in zip(*times,strict=True)]
        assert min(savings)>0
        assert [round(median(t),2) for t in times] == ([34.23,29.99] if advice else [42.50,37.30])
        assert round(median(savings),1) == (12.4 if advice else 12.2)
cost = json.loads(Path("benchmark/norm-cost.json").read_text())
assert cost["lemmas"] == AUX and cost["export"] == RAW
assert cost["data"] == profiles[1]["proof"]["sha256"]
assert [r["prime"] for r in cost["roots"]] == certificates()[1]
for group in ("old","new"):
    tree = cost[group]
    slots = [r[group+"_slot"] for r in cost["roots"]]
    assert slots == sorted(set(slots)) and max(slots) < tree["claims"]
    assert tree["shared"] + sum(r[group+"_private"] for r in cost["roots"]) <= tree["claims"]

# The auxiliary proofs occupy the prefix. Each other slot is attributed
# to an earlier file or to the synthetic copy at the end of the trace.
with Path("benchmark/fermat-norm-files.tsv").open() as stream:
    rows = list(csv.DictReader(stream, delimiter="\t"))
mix = json.loads(Path("benchmark/fermat-norm-history.json").read_text())
assert sum(int(r["data"]) for r in rows) == profiles[1]["proof"]["claims"]
assert sum(int(r["norms"]) for r in rows) == profiles[2]["proof"]["claims"]
assert all(sum(int(r["norms_"+tag]) for tag in mix["rules"]) == int(r["norms"]) for r in rows)
assert sum(t["new"] for t in mix["rules"].values()) == cost["new"]["claims"]
for tag, t in mix["rules"].items():
    assert sum(t["pruned_tags"].values()) + t["new"] == t["total"]
    assert t["total"] == sum(int(r["norms_"+tag]) for r in rows)
assert mix["rules"]["X"]["total"] == 3

# Two prefix claims and three uncoalesced original slots. The joiner skips
# original slots 0 and 3. Pruning keeps original slots 1 and 4.
events = "aux: 3 terms, 2 claims read,\ncoalesced 0 X\ncoalesced 3 C\n"
assert retained_main(events,bytes([1,1,1,0,1]),5) == bytes([0,1,0,0,1])
for bad in (bytes([1,1,0]), bytes([1,0,1,0,1]), bytes([1,1,2,0,1])):
    try:
        retained_main(events,bad,5)
    except ValueError:
        pass
    else:
        raise AssertionError("incorrect prefix mask")

with tempfile.TemporaryDirectory(dir="build") as directory:
    work = Path(directory)
    # A renamed export is sufficient for C. The fixed task must reject it.
    wrong = work/"renamed.50"
    data = Path("build/prime.50").read_bytes()
    assert data.endswith(b"ONE_OR_PRIME\n")
    wrong.write_bytes(data.removesuffix(b"ONE_OR_PRIME\n") + b"FERMAT_LAST_THEOREM\n")
    with wrong.open("rb") as stream:
        subprocess.run(["build/holtrace-20261122/holtrace-verify"],stdin=stream,
                       capture_output=True,check=True)
    try:
        score(wrong)
    except RuntimeError as err:
        assert err.args[0][0] == 100
    else:
        raise AssertionError("incorrect statement qualified")
    try:
        fragments(wrong, work)
    except ValueError as err:
        assert "unexpected universal ring export" in str(err)
    else:
        raise AssertionError("unrecognized fragment")
print("PASS: fixed task, published scores, dependency profile and wrong-goal control")
