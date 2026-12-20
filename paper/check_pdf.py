"""Check what a reader gets when copying the two command blocks from the PDF."""
from pathlib import Path
import re
import subprocess
from textwrap import dedent

here = Path(__file__).resolve().parent
text = subprocess.check_output(
    ["pdftotext", "-layout", "-nopgbrk", "verified-holtrace.pdf", "-"], cwd=here, text=True)
if "??" in text:
    raise ValueError("unresolved cross-reference")
blocks = re.findall(r"^ *\(\n.*?^ *\) *$", text, re.M | re.S)
if len(blocks) != 2:
    raise ValueError("expected two complete command blocks")
for script, block in zip(("check-fermat.sh", "reproduce.sh"), blocks):
    expected = (here / script).read_text().splitlines()[1:]  # omit the shebang
    if dedent(block).splitlines() != expected:
        raise ValueError(f"extracted text differs from {script}")
print("Both command blocks in the PDF match the scripts.")

note = subprocess.check_output(
    ["pdftotext", "-layout", "checker-proof.pdf", "-"], cwd=here, text=True)
program = (here / "checker-proof.tex").read_text().split(r"\begin{Verbatim}",1)[1]
program = program.split("\n",1)[1].split(r"\end{Verbatim}",1)[0].strip()
if note.count(program) != 1 or "??" in note:
    raise ValueError("the addendum command block or a cross-reference is broken")
subprocess.run(["bash","-n"], input=program, text=True, check=True)
print("The command block in the addendum matches its LaTeX source.")
