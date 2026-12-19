"""Isolate single-reference decoding in the dispatch candidate."""
from pathlib import Path
import hashlib
import subprocess
import tempfile


build = Path("build")
original = (build/"typed-late-start.image").read_bytes()
if hashlib.sha256(original).hexdigest() != "83db34c2f53ba4ac31f5f4c63bea1406f17d72f442d8d2e985c180b7256e4092":
    raise ValueError("unexpected dispatch candidate")
decoder = (build/"indexcode.bin").read_bytes()
if len(decoder) != 292 or original.count(decoder) != 17:
    raise ValueError("unexpected index placement")
for mode in (1, 2, 3):
    name = f"build/quick-{mode}"
    subprocess.run([name+"-test"], check=True)
    bs = Path(name+".bin").read_bytes()
    if len(bs) != len(decoder):
        raise ValueError("unexpected decoder size")
    image = original.replace(decoder, bs)
    wrapper = Path("src/startcall.S").read_text()
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        base = tmp+"/probe"
        Path(base+".bin").write_bytes(image[640:])
        Path(base+".S").write_text(wrapper.replace("build/typed-compact.bin", base+".bin"))
        subprocess.run(["make", "link-bucket", f"PROBE_FILE={base}.S", f"PROBE_OUT={name}"], check=True)
    if Path(name+".image").read_bytes() != image:
        raise ValueError("unexpected change to checker")
    subprocess.run(["python3", "tests/typed.py", "--binary", name, "--prime"], check=True)
    subprocess.run(["python3", "tests/anchors.py", name], check=True)
