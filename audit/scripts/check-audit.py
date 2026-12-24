"""Catch stale theorem names before spending time on a full replay."""
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
pattern = re.compile(r"\bHT_[A-Z_0-9]+\b")
missing = set(pattern.findall((root / "scripts/prove.sh").read_text()))
for source in (root / "proof").glob("*.ml"):
    missing.difference_update(pattern.findall(source.read_text()))
if missing:
    raise SystemExit("Audit names absent from proof sources: " + ", ".join(sorted(missing)))
