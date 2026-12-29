"""Place a word-at-a-time record reader in unused argument padding."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile


original = Path("build/typed-refs-start.image").read_bytes()
if sha256(original).hexdigest() != "44347f7a37566b3f1c4cca6981e698a4abd3aff4aa8066c1b963baac2a1677a2":
    raise ValueError("unexpected operand decoder image")
args = Path("build/fast_args.bin").read_bytes()
slot = 640+1126
call = 640+114+27
if len(args) != 419 or args[-144:] != b"\x90"*144 or original.count(args) != 2 or original.index(args)+275 != slot:
    raise ValueError("unexpected argument layout")
if original[call:call+5] != bytes.fromhex("e86e000000"):
    raise ValueError("unexpected reader call")


def probe(span):
    name = f"build/octets-{span}"
    reader = Path(name+".bin").read_bytes()
    if len(reader) != 144:
        raise ValueError("unexpected reader size")
    image = bytearray(original)
    image[call+1:call+5] = (slot-call-5).to_bytes(4,"little")
    image[slot:slot+144] = reader
    # Keep both argument subroutines identical.
    second = original.rindex(args)+275
    image[second:second+144] = reader
    with tempfile.TemporaryDirectory(dir="build") as tmp:
        base = tmp+"/probe"
        Path(base+".bin").write_bytes(image[640:])
        wrapper = Path("src/startcall.S").read_text()
        Path(base+".S").write_text(wrapper.replace("build/typed-compact.bin", base+".bin"))
        subprocess.run(["make", "link-bucket", f"PROBE_FILE={base}.S", f"PROBE_OUT={name}"], check=True)
    if Path(name+".image").read_bytes() != image:
        raise ValueError("unexpected change to checker")
    subprocess.run([name, "prime", "build/prime.50"], check=True)
    subprocess.run(["python3", "tests/anchors.py", name], check=True)


for width in (4,8):
    probe(width)
