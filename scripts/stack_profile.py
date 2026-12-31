"""Build a separate two-file checker with its own HOL Light replay.

All source substitutions are in a fresh directory. A custom build requires
a full replay. The one fixed retry build uses a pinned image digest.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import re
import resource
import shutil
import subprocess
import tempfile

import deep
import intro
from wide import once, install


RETRY_IMAGE = "dd507b92a0c4a07fb147183ae8fd5c32eeafa57ecd45ea34203428811e9cdc70"


def expected(image, frames, long_walk, visit_shift=0, long_close=False, long_decl=False):
    """Predict the image from the pinned small build, independently of assembly."""
    buf = bytearray(image)
    scale = deep.frame_scale(frames)
    # Offsets include the character tables. All stack operands are imm32.
    slots = {
        -49152: [7475, 7866, 9336, 10522, 18149, 18926, 19921, 24027, 24180],
        -24576: [18318, 20090],
        24576: [19057, 19088, 24311, 24342],
        3071: [19191, 24445],
        3072: [18245, 18357, 19043, 19256, 20017, 20129, 24120, 24297, 24510],
        6144: [7639, 7970, 9561, 9633, 9786, 10656],
        1024: [8210],
    }
    for old, positions in slots.items():
        new = 3072 * scale - 1 if old == 3071 else old * scale
        for i in positions:
            if int.from_bytes(buf[i:i+4], "little", signed=True) != old:
                raise ValueError(f"unexpected stack operand at {i}")
            buf[i:i+4] = new.to_bytes(4, "little", signed=True)
    for i in (7874, 9344, 10530, 18159, 18951, 19931, 24038, 24205):
        bound = 1 << (26 if i == 9344 else 24)
        if buf[i-1:i+4] != b"\xbd" + bound.to_bytes(4, "little"):
            raise ValueError(f"unexpected initial visit budget at {i}")
        buf[i:i+4] = (bound << visit_shift).to_bytes(4, "little")
    if long_walk:
        for i in (7903, 9357, 9710, 10543):
            if buf[i:i+3] != b"\x48\xff\xcd":
                raise ValueError(f"unexpected visit operand at {i}")
            buf[i:i+3] = b"\x48\x89\xed"
    if long_decl:
        # Both copies of scheme use CMP in place of SUB. Both copies
        # of seal and the one mention use MOV in place of DEC.
        for i in (18163, 19935):
            if buf[i:i+4] != bytes.fromhex("4883ed01"):
                raise ValueError(f"unexpected scheme budget at {i}")
            buf[i+2] = 0xfd
        for i in (18964, 24218, 24047):
            if buf[i:i+3] != bytes.fromhex("48ffcd"):
                raise ValueError(f"unexpected declaration budget at {i}")
            buf[i:i+3] = bytes.fromhex("4889ed")
    if long_close:
        if buf[8397:8408] != bytes.fromhex("48837f4000743948ff4f40"):
            raise ValueError("unexpected projection budget")
        buf[8397:8408] = bytes.fromhex("eb09") + bytes([0x90])*9
    return bytes(buf)


def scale_visits(root, shift):
    """Scale the six 32-bit visit operands, including duplicated callees."""
    for unit, source in [("tmatch", "tmatch"), ("smatch", "smatch"),
                         ("visit", "visit"), ("seal", "auxiliary_bytes"),
                         ("mention", "mention_code"), ("scheme", "scheme")]:
        bound = 1 << (26 if unit == "tmatch" else 24)
        new = bound << shift
        once(root/f"src/{unit}.S", f"mov ${bound},%ebp", f"mov ${new},%ebp")
        # The proof checks a literal instruction encoding against the ELF.
        path = root/f"proof/{source}.ml"
        pattern = r"0xbd;\s*0x00;\s*0x00;\s*0x00;\s*0x%02x" % (bound >> 24)
        text, count = re.subn(pattern, lambda m: m[0][:-2] + f"{new >> 24:02x}",
                              path.read_text())
        if count != 1:
            raise ValueError(f"unexpected visit literal count in {path}")
        path.write_text(text)
    # The other three walks are proved structurally, for any initial fuel.
    for name in ("seal_decode", "seal_return", "mention", "mention_code", "scheme_return"):
        path = root/f"proof/{name}.ml"
        body = path.read_text()
        if body.count("16777216") != (2 if name == "scheme_return" else 1):
            raise ValueError(f"unexpected visit parameter count in {path}")
        path.write_text(body.replace("16777216", str(1 << (24+shift))))
    for unit, test, n in [("tmatch", "i < 24;", 24), ("smatch", "i < 23;", 23),
                          ("visit", "i<23;", 23)]:
        once(root/f"tests/{unit}.c", test, test.replace(str(n), str(n+shift)))


def remove_declaration_budgets(root):
    """Keep RBP positive. Structural induction bounds all continuations."""
    once(root/"src/scheme.S", "sub $1,%rbp", "cmp $1,%rbp")
    once(root/"proof/scheme.ml", "0x48;0x83;0xed;0x01;", "0x48;0x83;0xfd;0x01;")
    for unit, literal in [("seal", "auxiliary_bytes"), ("mention", "mention_code")]:
        once(root/f"src/{unit}.S", "dec %rbp", "mov %rbp,%rbp")
        path = root/f"proof/{literal}.ml"
        body, count = re.subn(r"0x48;\s*0xff;\s*0xcd;", "0x48;0x89;0xed;", path.read_text())
        if count != 1:
            raise ValueError(f"unexpected decrement count in {path}")
        path.write_text(body)
    once(root/"proof/scheme.ml", "word_sub fuel (word 1)", "fuel")
    once(root/"tests/scheme.py", "test(fun(x, x), fun(y, y), False)", "test(fun(x, x), fun(y, y), True)")


def remove_close_budget(root):
    """The existing induction uses the frame count. Drop the fuel test.

    A two-byte jump skips nine padding bytes to preserve all other offsets.
    The original memory word stays in place but the routine never touches it.
    """
    once(root/"src/close.S",
         "    cmpq $0,LP_FUEL(%rdi)\n    je .Lno\n    decq LP_FUEL(%rdi)",
         "    jmp .Lunmetered\n    .fill 9,1,0x90\n.Lunmetered:")
    for unit in ("close", "mask_code"):
        once(root/f"proof/{unit}.ml",
             "0x48;0x83;0x7f;0x40;0x00;0x74;0x39;\n   0x48;0xff;0x4f;0x40;",
             "0xeb;0x09;" + "0x90;" * 9)
    for unit in ("close", "mask_inspect"):
        once(root/f"proof/{unit}.ml", r"n = word 0 \/ fuel = word 0", "n = word 0")
        once(root/f"proof/{unit}.ml", "word_sub fuel (word 1)", "fuel")
    path = root/"proof/close.ml"
    body = path.read_text()
    start = body.index("\n  X86_STEPS_TAC exec [7;8] THEN\n  ASM_CASES_TAC `fuel:")
    end = body.index("\n  ASM_CASES_TAC `2 <=", start)
    # Keep the original state labels for the instructions at unchanged offsets.
    body = body[:start] + "\n  X86_STEPS_TAC exec (9--18) THEN" + body[end:]
    path.write_text(body)


def size_boundary_cases(root, frames, shift, long_walk):
    # The pending-sibling test is a spine with two visits per level
    # plus a final leaf. With a very large work stack the visit counter
    # can run out first. Exercise the nearer boundary and the next node.
    if not long_walk and 12 * frames + 1 > 1 << (24 + shift):
        depth = (1 << (23 + shift)) - 1
        for name in ("smatch", "visit"):
            once(root/f"tests/{name}.c", "6144", str(depth))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frames", type=int)
    parser.add_argument("--long-walk", action="store_true")
    parser.add_argument("--long-close", action="store_true")
    parser.add_argument("--long-decl", action="store_true")
    parser.add_argument("--statements", action="store_true", help="read only the statements and signature of the first file")
    parser.add_argument("--retry", action="store_true", help="build pinned images without HOL Light")
    parser.add_argument("--visit-shift", type=int, choices=range(6), default=0)
    args = parser.parse_args()
    frames = args.frames
    deep.frame_scale(frames)
    label = str(frames) + ("-long" if args.long_walk else "")
    if args.long_close:
        label += "-close"
    if args.long_decl:
        label += "-decl"
    if args.visit_shift:
        label += f"-v{args.visit_shift}"
    if args.retry and label != "2097152-long-close-decl":
        parser.error("--retry requires 2097152 --long-walk --long-close --long-decl without a visit shift")
    if args.statements:
        if label != f"{frames}-long-close-decl":
            parser.error("--statements requires all three structural walks and no visit shift")
        label = "statements"
    elif args.retry:
        label = "retry"
    base = Path(__file__).resolve().parents[1]
    build = base / "build"
    root = Path(tempfile.mkdtemp(prefix=f"profile-{label}-", dir=build))
    print("Profile work directory", root, flush=True)
    for name in ("src", "tests", "proof", "scripts", "benchmark"):
        shutil.copytree(base/name, root/name, ignore=shutil.ignore_patterns("__pycache__"))
    shutil.copy(base/"Makefile", root)
    if args.statements:
        for src, dst in (("statements", "sheet"), ("statement_general", "intro_general")):
            shutil.copyfile(root/f"src/{src}.inc", root/f"src/{dst}.inc")
        once(root/"Makefile", "--large-stack --compose --sheet",
             "--large-stack --compose --sheet --statements")
    out = root/"build"
    out.mkdir()
    if not args.retry:
        for entry in ("local", "hol-light", "holtrace-20261122"):
            (out/entry).symlink_to(build/entry)
        shutil.copytree(build/"s2n-bignum", out/"s2n-bignum", symlinks=True)
    once(root/"scripts/deep.py", "LARGE_FRAMES = 65536", f"LARGE_FRAMES = {frames}")
    if args.long_close:
        remove_close_budget(root)
    size_boundary_cases(root, frames, args.visit_shift, args.long_walk)
    if args.visit_shift:
        scale_visits(root, args.visit_shift)
    if args.long_decl:
        remove_declaration_budgets(root)
    if args.long_walk:
        once(root/"scripts/deep.py", "LONG_PROFILE = False", "LONG_PROFILE = True")
    for name, old, large in (("verified-holtrace", intro.BASE, intro.LARGE_BASE),
                             ("intro", intro.IMAGE, intro.LARGE_IMAGE)):
        image = (build/(name+".image")).read_bytes()
        if sha256(image).hexdigest() != old:
            raise ValueError(f"wrong reference {name}")
        predicted = expected(image, frames, args.long_walk, args.visit_shift,
                             args.long_close, args.long_decl)
        digest = sha256(predicted).hexdigest()
        if args.retry and args.statements and name == "verified-holtrace":
            (out/"checker-large.image").write_bytes(predicted)
        once(root/"scripts/intro.py", large, digest)
        print(f"{name} expected SHA-256 {digest}", flush=True)

    if args.retry and args.statements:
        # Link from the small checker, then compare every path in the ELF
        # with its pinned images. No synthetic tests on a 98 MiB C stack
        # are needed to build this executable on a small machine.
        import statement_stacks
        options = statement_stacks.assemble(root, (build/"intro.image").read_bytes(), expected)
        subprocess.run(["make", "link-holtrace-goals-large", *options], cwd=root, check=True)
        statement_stacks.audit(out/"holtrace-goals-large")
        install(out/"holtrace-goals-search", build/"holtrace-goals-search")
        install(out/"holtrace-goals-large", build/"holtrace-statements")
        return

    # The synthetic unit tests call the individual assembly routines
    # directly. The resulting executable uses its own private stack.
    reserve = frames * 48 + 2**20
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < reserve + 2**20:
        resource.setrlimit(resource.RLIMIT_STACK, (reserve + 2**20, hard))
    target = "large-checker" if args.retry else "prove-goals-large"
    subprocess.run(["make", target], cwd=root, check=True)
    subtree, = out.glob("wide28-*")
    subprocess.run(["make", "link-holtrace-goals-large",
                    *(["SHEET_READER=-DHT_STATEMENTS"] if args.statements else []),
                    f"SHEET_LARGE=-DHT_LARGE_STACK -DHT_STACK_BYTES={reserve}"],
                   cwd=root, check=True)
    engine = (out/"intro-large.image").read_bytes()
    if args.retry:
        if sha256(engine).hexdigest() != RETRY_IMAGE:
            raise ValueError("unexpected retry engine")
    elif engine != (subtree/"build/intro.image").read_bytes():
        raise ValueError("launcher image differs from proof input")
    subprocess.run(["python3", "tests/goals-profile.py", "build/holtrace-goals-large",
                    str(frames), "--visit-shift", str(args.visit_shift),
                    *(["--long-decl"] if args.long_decl else []),
                    *(["--long-walk"] if args.long_walk else [])],
                   cwd=root, check=True)
    subprocess.run(["python3", "tests/close-profile.py", subtree/"build", "--image", out/"intro-large.image",
                    *(["--long-close"] if args.long_close else [])],
                   cwd=root, check=True)
    subprocess.run(["python3", "tests/declaration-profile.py", subtree/"build", "--image", out/"intro-large.image",
                    "--visit-shift", str(args.visit_shift), *(["--long-decl"] if args.long_decl else [])],
                   cwd=root, check=True)
    dest = build/(f"holtrace-statements-{frames}" if args.statements else "holtrace-goals-"+label)
    if args.statements:
        import statement_stacks
        pinned = statement_stacks.ENGINES.get(frames)
        if pinned and sha256(engine).hexdigest() != pinned:
            raise ValueError(f"unrecognised statements engine for {frames} frames")
    install(out/"holtrace-goals-search", build/"holtrace-goals-search")
    install(out/"holtrace-goals-large", dest)
    print("Pinned retry build" if args.retry else "Proved profile", dest, flush=True)


if __name__ == "__main__":
    main()
