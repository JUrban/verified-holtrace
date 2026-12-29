"""Supply the exact 14 probe instructions to the pinned x86 simulator."""
from pathlib import Path
import re
import subprocess
import sys

source = Path("proof/sheet_code.ml").read_text().split("let HT_SHEET_EXEC")[0]
image = bytes(int(x, 16) for x in re.findall(r"0x[0-9a-f]{2}", source))
offsets = [92, 97, 101, 106, 111, 115, 120, 125, 131, 136, 142, 146, 150, 154, 159]
obj = subprocess.check_output(["objcopy", "-O", "binary", "-j", ".text", "build/sheet.o", "/dev/stdout"])
if obj != image or len(image) != 183:
    raise ValueError("unexpected declaration scan")
with Path(sys.argv[1]).open("w") as out:
    print("let iclasses_regreg : int list list = [];;", file=out)
    print("let iclasses_simplemem : int list list = [];;", file=out)
    print("let ht_probe_bytes = [", file=out)
    for start, end in zip(offsets, offsets[1:]):
        print("  ["+";".join(map(str, image[start:end]))+"];", file=out)
    print("];;", file=out)
