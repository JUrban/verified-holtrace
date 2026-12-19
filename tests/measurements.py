"""Cross-check archived timing runs, including their control programs."""
from contextlib import redirect_stdout
import io
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, "benchmark")
import matched
import page_report

root = Path("benchmark")
elf = {
    "verified-holtrace": "b5c89f4575d6113d861264a63c9da70c96c9cf40976234dc8cbcf56d2f458c79",
    "checker-fused": "f8fa03c9d54c3eda3eb34833565526e33e46f4d58924e0bc38b0f7efc5eed025",
}
controls = {
    False: "e96ed5f01adbe5edd791340e8ee3d161664484ccdaa49ea58775b64bb8850877",
    True: "9d16235f8d5d7f03758a4361c9981711e1a774644376c0a5866d7d6d283f595c",
}


def require(test, label):
    if not test:
        raise ValueError(f"inconsistent measurement for {label}")


def read(name):
    return json.loads((root/(name+".json")).read_text())


def layout(report, hints):
    require(report["huge_pages"] is hints, "x86 memory policy")
    for run in report["treatments"]:
        name = Path(run["binary"]).name
        require(run["elf"] == elf[name] and run["image"] == matched.images[name], name)


def control(report, hints):
    c, x = report["programs"]
    require(c["image_sha256"] == controls[hints], "allocated C image")
    require(report["checker_arguments"] == (["--huge-pages"] if hints else [])
            + ["fermat", report["file"]], "x86 arguments")
    require(x["sha256"] == elf["checker-fused"], "fused ELF")
    require(report["checker_image"] == matched.images["checker-fused"], "fused section")


def reject(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise AssertionError("altered record passed")


def altered(check, report):
    with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()):
        path = Path(tmp)/"altered.json"
        path.write_text(json.dumps(report))
        reject(check, path)


layout(read("fused-no-hints"), False)
for name in ("fused-full", "partition-atoms-pairs"):
    layout(read(name), True)
for name in ("paired-fused-base", "paired-fused-atoms", "paired-fused-partition"):
    control(read(name), name != "paired-fused-base")

pair = read("partition-atoms-pairs")
a, b = pair["treatments"]
require(a["claims"] == b["claims"] and a["sha256"] != b["sha256"], "term placement")
for row, name in ((a, "paired-fused-atoms"), (b, "paired-fused-partition")):
    comparison = read(name)
    require((comparison["file"], comparison["sha256"], comparison["claims"])
            == (row["path"], row["sha256"], row["claims"]), name)
profile = read("typed-fused-profile-atoms")
matched.profile_summary(profile, a)
reject(matched.profile_summary, profile, b)
reject(matched.profile_summary, dict(profile, full=False), a)
reject(matched.profile_summary, dict(profile, total=0), a)
reject(matched.profile_summary, dict(profile, image="0"*64), a)
reject(layout, pair, False)
pair["pairs"][1].reverse()
altered(matched.summarize, pair)
pair["pairs"][1].reverse()
a["sha256"] = b["sha256"]
altered(matched.summarize, pair)

data = read("paired-fused-atoms")
reject(control, data, False)
data["programs"][0]["verdict"] = "verified"
altered(page_report.summarize, data)
data = read("paired-fused-base")
data["pairs"][0][0]["pages"]["elapsed_s"] = 0
altered(page_report.summarize, data)
print("PASS: matching images, input identities, page advice, order and sample times")
