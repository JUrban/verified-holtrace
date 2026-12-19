"""Time alternative lambda marker bits in the shared-operand image."""
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile


original = Path("build/typed-refs-start.image").read_bytes()
if sha256(original).hexdigest() != "44347f7a37566b3f1c4cca6981e698a4abd3aff4aa8066c1b963baac2a1677a2":
    raise ValueError("unexpected operand decoder image")


def replace(data, before, after, count=1):
    before, after = bytes.fromhex(before), bytes.fromhex(after)
    if len(before) != len(after) or data.count(before) != count:
        raise ValueError("unexpected projection code")
    return data.replace(before, after)


def probe(bit):
    # Both the projection traversal and recursive close set this bit
    # at a lambda. Save two bytes in the variable case for BT imm8.
    image = replace(original, "0fbaea1f", f"0fbaea{bit:02x}", 2)
    image = replace(image, "eb12 488d4b01 4889ce 48c1e61f", "eb10 488d4b01 4889ce 48c1e61f")
    image = replace(image, "ba01000000 d3e2 85d2 782f", f"31d2 0fabca 0fbae2{bit:02x} 722f")
    name = f"build/marker-{bit}"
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


for marker in (31, 0, 15, 19):
    probe(marker)
