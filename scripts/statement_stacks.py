"""Assemble the fixed stack variants and check each path in the linked ELF."""
from hashlib import sha256
from pathlib import Path
import os
import shlex
import struct
import subprocess
import sys


# Largest first. Each digest covers the character tables and the full
# 26,621-byte engine image, including every stack displacement.
ENGINES = {
    2097152: "dd507b92a0c4a07fb147183ae8fd5c32eeafa57ecd45ea34203428811e9cdc70",
    1397760: "a207acf2ec4e1a42c4fef9956e175dee653753fdd5bb9540a303c84e4cdde69c",
    698368: "45771301c6138c56a60bd37d362f0998c3071382e2487cf21532cb42b1830333",
    349184: "fe181786e968daa957a162a7881e316b6ee528b77e6a3dc90c0ec8db25cd3d73",
    174080: "eaea801fea0ff7dbdc809a88911dba0998036a9cedaad5a1b8eeed1ee0cea327",
    87040: "508cc675ba49af9c2d46700ba7ebd32767a59e839e3fdbdeeea575d880dddc31",
    43008: "77a5a075843f6ab35bdf7de1dc2e521a52f27edb05d1dafd3ff781f86374e5d2",
    21504: "abe83ea38e6bba08aa0c0d5ffaecef528265d1a981a0bb290fd7e747ca7b4ef0",
    10240: "6d418e8e57b7073429f1bde9eb62b34b76e35fb3270316b86a95acd0fc1fca37",
}


def suffix(frames):
    return "" if frames == max(ENGINES) else f"_{frames}"


def assemble(root, base, expected):
    subprocess.run(["make", "build/reserve.bin", "build/scale_relay.bin"], cwd=root, check=True)
    objects = []
    entries = []
    for frames, digest in ENGINES.items():
        tail = suffix(frames)
        entries.append(f"HT_ENGINE({frames}, ht_scale_call{tail})\n")
        if not tail:
            continue
        image = expected(base, frames, True, long_close=True, long_decl=True)
        if sha256(image).hexdigest() != digest:
            raise ValueError(f"unrecognised image for {frames} frames")
        path = f"build/stack{tail}.image"
        (root/path).write_bytes(image)
        names = ("ht_scale_call", "ht_reserve", "ht_scale_relay", "ht_class_data")
        objects.append(f"build/stack{tail}.o")
        subprocess.run([*shlex.split(os.environ.get("CC", "cc")), "-DHT_LARGE_STACK",
                        "-DHT_RESERVE", "-DHT_INTRO", "-DHT_SHEET",
                        f'-DHT_PROFILE_IMAGE="{path}"', *(f"-D{s}={s}{tail}" for s in names),
                        "-c", "src/scale_call.S", "-o", objects[-1]], cwd=root, check=True)
    (root/"build/statement-engines.inc").write_text("".join(entries))
    return ["SHEET_READER=-DHT_STATEMENTS -DHT_STACK_ARCHIVE",
            "SHEET_LARGE=-DHT_LARGE_STACK -DHT_STACK_ARCHIVE -DHT_STACK_BYTES=101711872",
            "SHEET_OBJECTS="+" ".join(objects)]


def audit(exe):
    """Check all the code, table digests, fall-throughs and call targets."""
    binary = exe.read_bytes()
    symbols, sections = {}, []
    for line in subprocess.check_output(["nm", "-S", "--defined-only", exe], text=True).splitlines():
        fields = line.split()
        if len(fields) == 4:
            symbols[fields[3]] = (int(fields[0], 16), int(fields[1], 16))
    for line in subprocess.check_output(["objdump", "-h", exe], text=True).splitlines():
        fields = line.split()
        if len(fields) >= 7 and fields[1] in (".text", ".ht_scale", ".rodata"):
            size, start, offset = (int(fields[i], 16) for i in [2, 3, 5])
            sections.append((start, start+size, offset))

    def read(address, size):
        for start, end, offset in sections:
            if start <= address and address+size <= end:
                pos = address-start+offset
                return binary[pos:pos+size]
        raise ValueError(f"missing section at {address:#x}")

    def check(name, size, digest):
        address, n = symbols[name]
        if n != size or sha256(read(address, n)).hexdigest() != digest:
            raise ValueError(f"unexpected {name} in {exe}")
        return address

    deck = check("ht_deck_start", 173, "a586423b27b6ccba724b615e6937e94f00ac43c632ef0747205f31458606a79e")
    scan = check("ht_sheet_start", 183, "dcff118657927956fcdb54b0e858d52b7f490b8dda7d769c9d31a1e84acdda03")
    vm = check("rq_check", 940, "c8cf3bfeca39f6149e6882ae5832185a6108bdfb88d38ba09b83ea6b2fbed5c7")
    if deck+173 != scan or scan+183 != vm:
        raise ValueError("the reader stages must be contiguous")
    check("general_program", 78200, "a720f75b0196f1ce32d279f1e6f0112f509de6c4394c7b052ad7df4035663b58")
    check("program", 78200, "d9dfaf0fa90b87bcf4fee115a05fd0f37f8d41a63158b0f4713a031ef93fd4f3")
    for frames, digest in ENGINES.items():
        tail = suffix(frames)
        reserve = check("ht_reserve"+tail, 920, "d42c65021d50916abc0bfdad2fbc55d10881138ea7e854a9b13ed9aca6ae34af")
        relay = check("ht_scale_relay"+tail, 23, "e01fc419b41cf940016cbd7d06007ccb4e1abdb0e5f35ad6d55857b17ea91a3e")
        engine = check("ht_class_data"+tail, 26621, digest)
        if reserve+920 != relay or relay+64 != engine or \
           read(reserve-5, 5) != b"\xe8"+struct.pack("<i", deck-reserve):
            raise ValueError(f"bad continuation for {frames} frames")
        print(f"checked {frames:7} frames  {digest}")


if __name__ == "__main__":
    if sys.argv[1:] == ["--list"]:
        print(*ENGINES)
    else:
        audit(Path(sys.argv[1] if len(sys.argv)>1 else "build/holtrace-statements"))
