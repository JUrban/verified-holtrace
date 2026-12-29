"""One full unpruned check, with hashes for the input and measured image."""
from pathlib import Path
import json
from run import digest, machine, run

info = machine()
binary, path = "build/verified-holtrace", "build/joined.50"
info.update(binary=binary, sha256=digest(binary), image=digest(binary+".image"),
            file=path, size=Path(path).stat().st_size, source=digest(path))
if info["source"] != "cbcc78988ae79518a2a15759b0d2c2f085ea616a8126a61fa10c1a37830b0a2a":
    raise ValueError("unrecognized joined file")
if info["image"] != "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f":
    raise ValueError("checker changed")
verdict, sample = run(binary, path, True, huge_pages=True, sample_pages=True)
print(json.dumps(dict(**info, verdict=verdict, huge_pages=True, sample=sample),indent=2))
