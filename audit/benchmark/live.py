"""Check the liveness analyzer's input and counts against recorded C runs."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

kind, = sys.argv[1:]
ref = {"pruned": "single-pruned", "joined": "single-full"}[kind]
source, = json.loads(Path("benchmark", ref+".json").read_text())["inputs"]
path = Path(source["file"])
with path.open("rb") as f:
    digest = hashlib.file_digest(f, "sha256").hexdigest()
if digest != source["sha256"]:
    sys.exit(f"unexpected SHA-256 for {path}")
r = json.loads(subprocess.check_output(["build/live", path]))
counts = (f"verified {r['bytes']} bytes, {r['lines']} lines, {r['types']} types, "
          f"{r['term_slots']['total']} terms, {r['instructions']} infs, "
          f"{r['theorem_slots']['total']} thms, {r['subsets']} typedefs")
if counts != source["verdict"]:
    sys.exit(f"unexpected totals for {path}: {counts}")
print(json.dumps(dict(sha256=digest, **r), indent=2))
