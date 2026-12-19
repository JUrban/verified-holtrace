"""Check the HOL module closure before replaying a specialized proof."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

repo = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(repo/"scripts"))
import compact
import late
import marker
import neighbor
import project_mask
import quartet
import refs
import wide


def generate(root, mode="--typed", negative=False):
    command = [sys.executable, "scripts/export-modules.py", mode]
    if not negative:
        subprocess.run(command, cwd=root, check=True)
        return
    proc = subprocess.run(command, cwd=root, capture_output=True, text=True)
    if not proc.returncode or "unspecialized proof startup_model -> mask_verify" not in proc.stderr:
        raise ValueError("missed the original driver in the linked audit", proc.stderr)


with tempfile.TemporaryDirectory(dir=repo/"build") as directory:
    root = Path(directory)
    (root/"build").mkdir()
    shutil.copy(repo/"Makefile", root)
    for folder in ("proof", "scripts", "src"):
        shutil.copytree(repo/folder, root/folder)
    generate(root, "--opaque")
    wide.specialize(root)
    generate(root)
    compact.specialize(root)
    generate(root)
    # This accidental extra import used to reach the original drive.ml
    # after checking the typed machine theorem.
    startup = root/"proof/startup_model.ml"
    good = startup.read_text()
    startup.write_text(good.replace("../outer-proof/mask_verify.ml", "../../proof/mask_verify.ml"))
    generate(root, negative=True)
    startup.write_text(good)
    project_mask.specialize(root)
    generate(root)
    neighbor.machine(root)
    neighbor.proof(root)
    generate(root)
    wide.framing(root)
    generate(root)
    late.specialize(root)
    generate(root)
    refs.specialize(root)
    generate(root)
    alternate = root/"quartet"
    alternate.mkdir()
    shutil.copy(root/"Makefile", alternate)
    (alternate/"build").mkdir()
    for folder in ("proof", "scripts", "src"):
        shutil.copytree(root/folder, alternate/folder)
    quartet.specialize(alternate)
    generate(alternate)
    marker.specialize(alternate)
    generate(alternate)
    marker.specialize(root)
    generate(root)

print("PASS: outer, typed, compact, mask, locality, record, direct dispatch, shared operand, quartet, marker and combined proof imports and duplicate-driver rejection")
