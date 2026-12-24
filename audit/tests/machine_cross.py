"""Swap the fixed proof files between the two successful self-check calls."""
import json
import os
from pathlib import Path
import re
import subprocess


def compare(release, deep):
    def manifest(directory):
        return json.loads((directory / "machine.json").read_text())

    def same(filename):
        return (release / filename).read_bytes() == (deep / filename).read_bytes()

    a, b = map(manifest, (release, deep))
    if not same("machine.goal") or not same("check-machine.image"):
        raise ValueError("the goal and executing image must agree")
    for field in ("operators", "roots", "pins", "vector_sha256"):
        if a[field] != b[field]:
            raise ValueError(f"unexpected {field} difference")
    changed = []
    for left, right in zip(a["required"], b["required"], strict=True):
        for field in ("pin", "symbols", "source", "uses"):
            if left[field] != right[field]:
                raise ValueError(f"unexpected declaration difference in {field}")
        if left["typed_sha256"] != right["typed_sha256"]:
            if left["vector_sha256"] == right["vector_sha256"]:
                raise ValueError("different definitions encoded identically")
            changed.append([left["pin"], *left["symbols"]])
        elif left != right:
            raise ValueError("unexpected encoding difference")
    if not changed:
        raise ValueError("identical tasks")
    first = changed[0][0]
    cases = []
    for task, proof in ((deep, release), (release, deep)):
        p = subprocess.run([task / "check-machine", "machine", proof / "machine-pruned.50"],
                           capture_output=True, text=True, env=dict(os.environ, HT_STATS="1"))
        remaining = re.findall(r"^required=(\d+)$", p.stderr, re.M)
        if p.returncode != 100 or p.stdout or remaining != [str(a["pins"] + 1 - first)]:
            raise ValueError((task, proof, p.returncode, p.stdout, p.stderr))
        cases.append(dict(task=manifest(task)["task_sha256"], proof=str(proof / "machine-pruned.50"),
                          exit_code=p.returncode, remaining=int(remaining[0])))
    return dict(goal=a["goal_sha256"], changed=changed, cases=cases)


if __name__ == "__main__":
    print(json.dumps(compare(Path("build/self"), Path("build/self-deep")), indent=2))
