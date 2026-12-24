"""Generate and independently check the experimental wide section layout."""
from pathlib import Path
import struct
import sys

build = Path("build")
original = (build/"typed.bin").read_bytes()
bind = (build/"bindcode.bin").read_bytes()
probe = (build/"filter.bin").read_bytes()
assert len(bind) == 77 and len(probe) == 76 and original.count(bind) == 18
assert bind[12:16] == bytes.fromhex("ffffff0f")
assert bind[22:] == (build/"fastcode.bin").read_bytes()
pieces = original.split(bind)
if sys.argv[1:] == ["prepare"]:
    launch = Path("src/typed_launch.c").read_text()
    seed = "types->heads[0]=types->used=2;"
    assert launch.count(seed) == 1
    # The seeded types Bool and private Ind have keys 0 and 1.
    (build/"try-launch.c").write_text(launch.replace(
        seed, "types->used=2; types->heads[0]=(3ULL<<32)|2;"))
    prefix, _ = Path("src/inference.S").read_text().split("ht_inference:\n")
    with (build/"try-wrapper.S").open("w") as out:
        out.write(prefix + "ht_inference:\n")
        start = 0
        for piece in pieces[:-1]:
            print(f'    .incbin "build/typed.bin",{start},{len(piece)+22}', file=out)
            print('    jmp .Lrun\n    .fill 50,1,0x90', file=out)
            start += len(piece)+77
        print(f'    .incbin "build/typed.bin",{start}', file=out)
        print('.size ht_inference,.-ht_inference\n.Lrun:', file=out)
        print('    .incbin "build/filter.bin"', file=out)
        print('.section .note.GNU-stack,"",@progbits', file=out)
elif sys.argv[1:] == ["check"]:
    expected = bytearray(original)
    for i in range(len(original)):
        if original.startswith(bind, i):
            struct.pack_into("<Bi", expected, i+22, 0xe9, len(original)-i-27)
            expected[i+27:i+77] = b"\x90"*50
    assert (build/"try-filter.bin").read_bytes() == expected + probe
else:
    raise SystemExit("use prepare or check")
