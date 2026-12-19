"""Change only the record reader in the linked locality image."""
from pathlib import Path
import hashlib
import subprocess

build = Path("build")
original = (build/"typed-near-start.image").read_bytes()
if hashlib.sha256(original).hexdigest() != "2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8":
    raise ValueError("unexpected control image")
old = (build/"recordcode.bin").read_bytes()
if len(old) != 87 or original.count(old) != 1 or original.index(old) != 640+114+142:
    raise ValueError("unexpected record slot")
wrapper = Path("src/startcall.S").read_text()
for variant in ["byte", "quad"]:
    base = "build/frame-"+variant
    code = Path(base+".bin").read_bytes()
    if len(code) != len(old):
        raise ValueError("frame length changed")
    expected = original.replace(old, code)
    Path(base+".core").write_bytes(expected[640:])
    Path(base+".S").write_text(wrapper.replace("build/typed-compact.bin", base+".core"))
    with Path(base+".mk").open("w") as f:
        print(f"""include Makefile
frame-link:
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_THP -o {base} src/typed_launch.c {base}.S
	objcopy -O binary -j .ht_start {base} {base}.image""", file=f)
    subprocess.run(["make", "-f", base+".mk", "frame-link"], check=True)
    if Path(base+".image").read_bytes() != expected:
        raise ValueError("changed image outside the record reader")
    subprocess.run(["python3", "tests/anchors.py", base], check=True)
    subprocess.run([base, "prime", "build/prime.50"], check=True)
