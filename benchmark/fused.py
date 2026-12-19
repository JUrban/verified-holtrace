"""Time reductions in calling overhead against an identical control launcher."""
import hashlib
from pathlib import Path
import subprocess
import tempfile

build = Path("build")
original = (build/"verified-holtrace.image").read_bytes()
if hashlib.sha256(original).hexdigest() != "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f":
    raise ValueError("unexpected combined checker")
offset = 640+404
for mode in range(4):
    name = f"build/fused-{mode}"
    image = original
    with tempfile.TemporaryDirectory(dir=build) as tmp:
        base = tmp+"/handler"
        if mode:
            subprocess.run(["gcc", f"-DMODE={mode}", "-c", "benchmark/fused.S",
                            "-o", base+".o"], check=True)
            subprocess.run(["objcopy", "-O", "binary", "-j", ".text", base+".o",
                            base+".bin"], check=True)
            body = Path(base+".bin").read_bytes()
            if len(body)!=722 or body[273:]!=original[offset+273:offset+722]:
                raise ValueError("unexpected embedded routines or application offset")
            image = original[:offset]+body+original[offset+722:]
        Path(base+".bin").write_bytes(image[640:])
        wrapper = Path("src/startcall.S").read_text()
        Path(base+".S").write_text(wrapper.replace("build/typed-compact.bin", base+".bin"))
        subprocess.run(["make", "link-bucket", f"PROBE_FILE={base}.S", f"PROBE_OUT={name}"], check=True)
    if Path(name+".image").read_bytes()!=image:
        raise ValueError("unexpected linked bytes")
    subprocess.run([name, "prime", "build/prime.50"], check=True)
    subprocess.run(["python3", "tests/anchors.py", name], check=True)
