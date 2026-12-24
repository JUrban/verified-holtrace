"""Vary only shift/mask immediates in the linked dispatch candidate."""
from pathlib import Path
import hashlib
import subprocess
import tempfile


build = Path("build")
original = (build/"typed-late-start.image").read_bytes()
if hashlib.sha256(original).hexdigest() != "83db34c2f53ba4ac31f5f4c63bea1406f17d72f442d8d2e985c180b7256e4092":
    raise ValueError("unexpected dispatch candidate")
small = bytes.fromhex("4869c131c0c36148c1e824")
large = bytes.fromhex("4181e1ff030000")
if original.count(small) != 14 or original.count(large) != 3:
    raise ValueError("unexpected interner count")


def probe(atom_bits, offset_bits):
    image = original.replace(small, small[:-1]+bytes([64-atom_bits]))
    image = image.replace(large, large[:-4]+((1 << offset_bits)-1).to_bytes(4,"little"))
    name = f"build/bucket-{atom_bits}-{offset_bits}"
    wrapper = Path("src/startcall.S").read_text()
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        base = tmp+"/probe"
        Path(base+".bin").write_bytes(image[640:])
        Path(base+".S").write_text(wrapper.replace("build/typed-compact.bin", base+".bin"))
        subprocess.run(["make", "link-bucket", f"PROBE_FILE={base}.S", f"PROBE_OUT={name}"], check=True)
    if Path(name+".image").read_bytes() != image:
        raise ValueError("unexpected change to checker")
    subprocess.run([name, "prime", "build/prime.50"], check=True)
    subprocess.run(["python3", "tests/anchors.py", name], check=True)


for width in (25, 22, 20):
    probe(width,10)
for offset in (4, 6, 7, 8, 12, 15):
    probe(28,offset)
