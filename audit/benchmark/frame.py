"""Change the record reader and optionally route common tags via its padding."""
from pathlib import Path
import hashlib
import subprocess
import sys


def link(base, expected):
    wrapper = Path("src/startcall.S").read_text()
    Path(base+".core").write_bytes(expected[640:])
    Path(base+".S").write_text(wrapper.replace("build/typed-compact.bin", base+".core"))
    with Path(base+".mk").open("w") as f:
        print(f"""include Makefile
frame-link:
	$(CC) $(CFLAGS) $(OPAQUE_CFLAGS) -DHT_TYPED_DRIVER -DHT_WIDE -DHT_STARTUP -DHT_THP -o {base} src/typed_launch.c {base}.S
	objcopy -O binary -j .ht_start {base} {base}.image""", file=f)
    subprocess.run(["make", "-f", base+".mk", "frame-link"], check=True)
    if Path(base+".image").read_bytes() != expected:
        raise ValueError("changed image outside the experimental slots")
    subprocess.run(["python3", "tests/anchors.py", base], check=True)
    subprocess.run([base, "prime", "build/prime.50"], check=True)


build = Path("build")
original = (build/"typed-near-start.image").read_bytes()
if hashlib.sha256(original).hexdigest() != "2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8":
    raise ValueError("unexpected control image")
old = (build/"recordcode.bin").read_bytes()
if len(old) != 87 or original.count(old) != 1 or original.index(old) != 640+114+142:
    raise ValueError("unexpected record slot")
for variant in ["byte", "quad"]:
    base = "build/frame-"+variant
    code = Path(base+".bin").read_bytes()
    if len(code) != len(old):
        raise ValueError("frame length changed")
    expected = original.replace(old, code)
    link(base, expected)

if sys.argv[1:] in (["--shortcut"], ["--late"]):
    control = (build/"frame-byte.image").read_bytes()
    if hashlib.sha256(control).hexdigest() != "60cb8cf93942531ed1f4bb9c970923841c080802a221a6c024ba8032dbf5d63b":
        raise ValueError("unexpected frame control")
    for mode in (range(1, 4) if sys.argv[1] == "--shortcut" else range(3, 6)):
        base = f"build/shortcut-{mode}"
        subprocess.run(["gcc", "-I.", "-Isrc", "-c", f"-DHT_SHORTCUT={mode}",
                        "-o", base+".o", "benchmark/shortcut.S"], check=True)
        subprocess.run(["objcopy", "-O", "binary", "-j", ".text", base+".o", base+".bin"], check=True)
        patch = Path(base+".bin").read_bytes()
        if len(patch) != 229 or patch[49:54] != bytes.fromhex("e889000000"):
            raise ValueError("unexpected call")
        image = bytearray(control)
        for a,b in ((49,54),(191,229)):
            image[754+a:754+b] = patch[a:b]
        link(base, image)
elif sys.argv[1:]:
    raise ValueError("unexpected frame option")
