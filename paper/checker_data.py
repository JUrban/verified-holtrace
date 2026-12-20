"""Audit the addendum against a fixed Git tree and generate its LaTeX numbers."""
import hashlib
import json
import re
import subprocess

REV = "b09e48823ffe3506508fa6d6ff6716291c85793e"


def get(path):
    return subprocess.check_output(["git", "show", f"{REV}:benchmark/{path}"])


def read(path):
    return json.loads(get(path + ".json"))


def sha(path):
    return hashlib.sha256(get(path)).hexdigest()


def require(ok, label):
    if not ok:
        raise ValueError(f"evidence mismatch in {label}")


def macro(name, value):
    if isinstance(value, int):
        value = f"{value:,}"
    print("\\newcommand{\\" + name + "}{" + value + "}")


def link(path, value):
    return r"\ev{benchmark/" + path + ".json}{" + value + "}"


def section(name, rows):
    macro(name, "\n" + "\n".join(label + " & " + " & ".join(items) + r" \\" for label, items in rows))


def clock(path, stats):
    return [link(path, f"{stats['wall_s']:,.2f}"),
            link(path, f"{stats.get('rss_kib', stats.get('peak_kib'))/2**20:.2f}")]


sums = {file: h for h, file in (line.split() for line in get("self/SHA256SUMS").decode().splitlines())}
cross = read("machine-cross")
statements = sha("candle/machine.statements")
proofs, manifests = [], []
for k, variant in enumerate(("machine", "machine-deep")):
    d = "self/" + ("deep/" if k else "")
    task = read(d + "machine")
    c = read(variant)
    h = read(variant + "-hol")
    e = read(variant + "-export")
    ca = read("candle/" + variant)
    updates = read("candle/" + variant + "-context")
    manifests.append(task)
    proofs.append((variant, c, h, e, ca))
    require(e["theorem"] == h["theorem"] == c["theorem"] == "HT_START_TASK_MACHINE", "theorem")
    require(e["checking_image"] == c["image"] and
            get(d + "image.txt").decode().endswith("26621 bytes matched, SHA-256 " + e["theorem_image"] + "\n"),
            "image")
    require((e["checking_image"] == e["theorem_image"]) == bool(k), "self-check")
    require(e["signature"]["ml_list_sha256"] == e["export"]["ml_list_sha256"], "proof scripts")
    require(e["pruned_sha256"] == sums[variant + "-pruned.50"] ==
            c["source"] == h["sha256"] == ca["sha256"], "pruned file")
    require(sha(d + "machine.json") == c["task"]["manifest_sha256"] and
            sha(d + "machine.goal") == cross["goal"] == h["goal_sha256"] == ca["goal_sha256"], "task data")
    require(e["task"] == task["task_sha256"] == updates["task_sha256"] == c["task"]["task_sha256"],
            "typed vectors")
    require(c["counts"]["claims"] == ca["theorems"] == h["claims"] == c["depth"]["claims"], "claims")
    require("axioms: 3 = matching 3 + creating 0" in h["totals"], "HOL Light")
    require(task["pins"] == updates["pins"] == len(task["required"]) and
            c["checker"]["verdict"] == f"accepted machine statement with {task['pins']} declaration checks",
            "x86 verdict")
    require(c["reference"]["verdict"].startswith(f"verified {c['depth']['bytes']} bytes, ") and
            f"{h['claims']} thms," in c["reference"]["verdict"], "C verdict")
    require(ca["exported_sha256"] == statements and ca["abbreviations"]["closed"] == 2, "Candle")
    require(f"{ca['abbreviations']['max_expanded_claim_nodes'] / 1e21:.2f}" == "9.86", "tree size")
    require(len(e["controls"]) == 3 and all("rejected" in v for v in e["controls"]), "controls")
    require("8173M" in c["model"], "host")

a, b = manifests
changed = [[x["pin"], *x["symbols"]] for x, y in zip(a["required"], b["required"], strict=True)
           if x["typed_sha256"] != y["typed_sha256"]]
require(changed == cross["changed"] and changed[0][1] == "c:ht_target_mc", "crossed definitions")
require(len(cross["cases"]) == 2 and
        {test["task"] for test in cross["cases"]} == {a["task_sha256"], b["task_sha256"]} and
        all(test["remaining"] == a["pins"] - changed[0][0] + 1 and test["exit_code"] == 100
            for test in cross["cases"]), "crossed rejections")
limit = read("machine-limit")
require(limit["image"] == proofs[0][3]["theorem_image"] and limit["source"] == proofs[0][1]["source"]
        and limit["pending_r14"] == 3072 and limit["symbol"] == "c:ht_dispatch_mc", "traversal limit")
require(proofs[0][1]["image"] == proofs[1][1]["image"], "executing image")
require(proofs[0][4]["abbreviations"]["cuts"] == proofs[1][4]["abbreviations"]["cuts"], "abbreviations")
macro("rev", REV)
macro("shortrev", REV[:7])
macro("pinCount", a["pins"])
macro("modelCount", sum(row["source"].startswith("s2n-bignum/") for row in a["required"]))
macro("changedCount", len(changed))
macro("firstPin", changed[0][0])
macro("cutCount", proofs[0][4]["abbreviations"]["cuts"])
section("producers", [(label, sum((clock(v+"-export", e[key]) for v,c,h,e,ca in proofs), []))
        for label,key in [("Record the statement", "signature"), ("Export the proof", "export"),
                          ("Prune the file", "prune")]])
section("replays", [(label, sum((clock(path, stat) for path,stat in entries), []))
        for label,entries in [
            ("Bernstein's C checker", [(v,c["reference"]) for v,c,h,e,ca in proofs]),
            ("Larger-stack x86 checker", [(v,c["checker"]) for v,c,h,e,ca in proofs]),
            ("HOL Light", [(v+"-hol",h) for v,c,h,e,ca in proofs]),
            ("Candle", [("candle/"+v,ca) for v,c,h,e,ca in proofs])]])
section("certificateRows", [(title, [link(path, f"{value:,}") for path,value in data])
        for title,data in [
            ("Claims before pruning", [(v+"-export",e["raw"]["claims"]) for v,c,h,e,ca in proofs]),
            ("Claims after pruning", [(v,c["counts"]["claims"]) for v,c,h,e,ca in proofs]),
            ("Bytes after pruning", [(v,c["depth"]["bytes"]) for v,c,h,e,ca in proofs])]])
