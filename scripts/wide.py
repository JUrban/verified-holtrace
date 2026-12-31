#!/usr/bin/env python3
"""Build a separate typed driver with a 28-bit maximum table width.

The width change affects dictionary array sizes, the low-bit mask and its
encoding. The optional builds below select other proved modules in a
private directory. Keep the original sources intact.
"""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import tempfile


def once(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"{path}: expected exactly one instance of {old}")
    path.write_text(text.replace(old, new))


def install(source, target):
    # A benchmark may already be executing this output. Avoid ETXTBSY
    # and keep partially written executables out of subsequent runs.
    if target.is_file() and source.read_bytes() == target.read_bytes() and (
            source.stat().st_mode == target.stat().st_mode):
        return
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        staged = Path(tmp)/target.name
        shutil.copy(source, staged)
        os.replace(staged, target)


def goals_basis(root):
    """Select the combined test, including operator renumbering.

    Its proof transports derivations back to the original numbering
    before the shared machine theorem uses them.
    """
    gate = root/"proof/echo_gate.ml"
    once(gate, 'needs "../../proof/echo_test.ml"', 'needs "../../proof/goals_test.ml"')
    once(root/"proof/echo_bridge.ml", 'needs "../../proof/echo_sound.ml"',
         'needs "../../proof/goals_sound.ml"')
    rules = root/"proof/echo_rules.ml"
    once(rules, 'needs "../../proof/echo_gate.ml"', 'needs "../../proof/reader_echo.ml"')
    once(rules, "@ ht_scale_rules;;",
         "@ ht_goals_rules @ ht_scale_rules;;\n\n"
         "let ht_echo_rules = ht_reader_scope (ht_index_rules @ ht_echo_rules);;")
    program = root/"proof/echo_program.ml"
    once(program, "Array.length code <> 8872", "Array.length code <> 9080")
    once(program, "../../src/echo.inc", "../../src/goals.inc")
    # Keep the standalone requests build and its historical table intact.
    general = root/"proof/rq_program.ml"
    once(general, "proof/rq_link.ml", "proof/binder_rules.ml")
    once(general, "rq_discover `", "rq_discover_with ht_reader_rules `")
    once(general, "Array.length code <> 9467", "Array.length code <> 9326")
    once(general, "../../src/requests.inc", "../../src/general.inc")
    for path in [general, root/"proof/rq_machine.ml"]:
        text = path.read_text().replace("ht_check_requests", "ht_binder_requests")
        text = text.replace("HT_REQUEST_COUNT", "HT_BINDER_COUNT")
        text = text.replace("HT_CHECK_REQUEST_HISTORY", "HT_BINDER_HISTORY")
        path.write_text(text.replace("HT_CHECK_REQUESTS", "HT_BINDER_REQUESTS"))


def specialize(root):
    once(root/"src/bind.S", "and $0xffffff,%eax", "and $0xfffffff,%eax")
    once(root/"src/bind.S", "2^24 initialized chain heads", "2^28 initialized chain heads")
    once(root/"src/bind.S", "32..55 of the product are masked by the low 24",
         "32..59 of the product are masked by the low 28")
    once(root/"Makefile", "-DHT_TYPED_DRIVER -o $@ src/typed_launch.c",
         "-DHT_TYPED_DRIVER -DHT_WIDE -o $@ src/typed_launch.c")
    once(root/"Makefile", "-DHT_TYPED_DRIVER -DHT_SAMPLE", "-DHT_TYPED_DRIVER -DHT_WIDE -DHT_SAMPLE")
    once(root/"Makefile", "-DHT_TYPED_DRIVER -DHT_MULTI", "-DHT_TYPED_DRIVER -DHT_WIDE -DHT_MULTI")
    # Keep other proof targets' launchers compatible with the new region size.
    once(root/"src/unary_launch.c", "allocate(1u<<24,sizeof(uint64_t))",
         "allocate(1u<<28,sizeof(uint64_t))")
    once(root/"src/unary_launch.c", "(mask-n)&0xffffffu", "(mask-n)&0xfffffffu")
    once(root/"proof/bind.ml", "0x25;0xff;0xff;0xff;0x00;", "0x25;0xff;0xff;0xff;0x0f;")
    for path in (root/"proof").glob("*.ml"):
        src = out = path.read_text()
        if path.name in ("bind.ml", "hash_mask.ml"):
            out = out.replace("16777215", "268435455")
        if path.name == "hash_mask.ml":
            out = out.replace("2 EXP 40 * 2 EXP 24", "2 EXP 36 * 2 EXP 24")
            out = out.replace("MIN 64 24 = 24", "MIN 64 28 = 28").replace("b <= 24", "b <= 28")
        # No changes to visit budgets or other 24-bit quantities.
        for line in src.splitlines():
            if "2 EXP 24" in line and path.name != "hash_mask.ml":
                if path.name == "startup_preserve.ml" and re.search(r"[id] < 2 EXP 24", line):
                    continue  # type head bounds, with and without the seeded bucket
                if not re.search(r"heads|tbl|ht_dict|ht_hash|8\s*\*", line):
                    raise ValueError(f"unclassified bound in {path}: {line}")
        out = re.sub(r"2 EXP 24\b", "2 EXP 28", out)
        if src != out:
            path.write_text(out)


def framing(root):
    """Use the verified fused record reader in the same 87-byte slot."""
    once(root/"src/drive.S", "build/recordcode.bin", "build/frame-byte.bin")
    path = root/"Makefile"
    old = "src/drive.S build/headercode.bin build/recordcode.bin"
    if path.read_text().count(old) != 4:
        raise ValueError("unexpected record reader dependencies")
    path.write_text(path.read_text().replace(old, old+" build/frame-byte.bin"))
    for name in ("drive", "typed_drive", "typed_program"):
        path = root/"proof"/(name+".ml")
        if name != "typed_drive":
            once(path, "concl ht_record_mc", "concl ht_frame_mc")
        if name != "typed_program":
            once(path, "142,ht_record_mc", "142,ht_frame_mc")
            once(path, "HT_RECORD_SUBROUTINE", "HT_FRAME_SUBROUTINE")
    once(root/"proof/drive.ml", "proof/record.ml", "proof/frame.ml")
    once(root/"scripts/prove.sh", "HT_START_ARITH_MACHINE;", "HT_START_ARITH_MACHINE;HT_FRAME_SUBROUTINE;")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--prove", action="store_true")
    mode.add_argument("--compose", action="store_true")
    mode.add_argument("--prepare", action="store_true",
                      help="prepare a fresh combined proof tree for a separate HOL process")
    mode.add_argument("--profile", action="store_true")
    mode.add_argument("--filter", action="store_true")
    parser.add_argument("--compact", action="store_true")
    parser.add_argument("--mask", action="store_true", help="use direct projection in the compact tree")
    parser.add_argument("--near", action="store_true", help="group term keys by their larger child")
    parser.add_argument("--frame", action="store_true", help="use fused printable record reader")
    parser.add_argument("--checker", action="store_true", help="build the combined standalone checker")
    parser.add_argument("--quartet", action="store_true", help="use the four-byte record reader")
    parser.add_argument("--marker", action="store_true", help="use lambda marker bit 15")
    parser.add_argument("--refs", action="store_true", help="share a decoder through the e/f operands")
    parser.add_argument("--late", action="store_true", help="use direct dispatch for e and ordinary t")
    mode.add_argument("--thp", action="store_true", help="ask Linux for huge pages in the launcher")
    mode.add_argument("--multi", action="store_true")
    parser.add_argument("--fused", action="store_true", help="fuse application declaration steps")
    parser.add_argument("--long-walk", action="store_true", help="deep build without T/S/F visit cutoffs")
    parser.add_argument("--large-stack", action="store_true", help="use a 3 MiB work stack")
    parser.add_argument("--deep", action="store_true", help="use a 384 KiB work stack")
    parser.add_argument("--framer-task", action="store_true", help="prove and emit the framer task")
    parser.add_argument("--requests", action="store_true", help="prove the raw-file streaming checker")
    parser.add_argument("--many", action="store_true", help="prove the streaming checker for distinct requests")
    parser.add_argument("--arena", action="store_true", help="include the assembly arena builder")
    parser.add_argument("--goals", action="store_true", help="prove both modes at the shared x86 entry")
    parser.add_argument("--intro", action="store_true", help="prove the separate pruned-declaration engine")
    parser.add_argument("--sheet", action="store_true", help="prove the streaming declaration scan and combined checker")
    parser.add_argument("--statements", action="store_true", help="instantiate --sheet with the statements reader")
    args = parser.parse_args()
    if args.statements and not args.sheet:
        parser.error("--statements needs --sheet")
    if args.large_stack:
        args.deep = True
        if args.long_walk or args.framer_task:
            parser.error("--large-stack requires a separate build")
    if args.long_walk:
        args.deep = True
        if args.framer_task:
            parser.error("--long-walk has no framer task")
    if args.prepare:
        if not args.checker:
            parser.error("--prepare needs --checker")
        args.compose = True
    if args.fused and (not args.checker or args.deep or args.framer_task):
        parser.error("--fused requires --checker without --deep or --framer-task")
    if args.deep and (not args.checker or args.profile):
        parser.error("--deep requires --checker without profiling")
    if args.framer_task and not (args.checker and args.compose):
        parser.error("--framer-task needs --checker --compose")
    if args.sheet:
        args.intro = True
    if args.intro:
        args.goals = True
    if args.goals:
        args.arena = True
    if args.arena:
        args.many = True
    if args.many:
        args.requests = True
    if args.requests and (not args.checker or not args.compose or args.fused or
                          (args.deep and not (args.large_stack and args.sheet)) or
                          args.framer_task or args.prepare):
        parser.error("--requests needs --checker --compose, with --large-stack only for --sheet")
    if args.checker:
        if args.filter or args.multi or args.thp or args.prove:
            parser.error("--checker supports a standalone build, --profile or --compose")
        args.compact = args.mask = args.near = args.frame = args.late = True
        args.refs = args.marker = args.quartet = True
    elif args.quartet and (not args.refs or args.marker or args.profile):
        parser.error("--quartet requires --refs without --marker or --profile")
    if args.marker and not args.refs:
        parser.error("--marker requires --refs")
    if args.refs and not args.late:
        parser.error("--refs requires --late")
    if args.late and not args.frame:
        parser.error("--late requires --frame")
    if args.frame and not args.near:
        parser.error("--frame requires --near")
    if args.profile and args.frame and not args.refs:
        parser.error("linked profiles support --near and --refs")
    if args.near and not args.mask:
        parser.error("--near requires --mask")
    if args.mask and not args.compact:
        parser.error("--mask requires --compact")
    if args.compact and (args.filter or (args.profile and not args.near) or args.multi or args.prove):
        parser.error("--compact supports standalone build or --compose")
    base = Path(__file__).resolve().parents[1]
    build = base/"build"
    build.mkdir(exist_ok=True)
    root = Path(tempfile.mkdtemp(prefix="wide28-", dir=build))
    print(f"Wide build {root}", flush=True)
    shutil.copy(base/"Makefile", root)
    for name in ("src", "tests", "proof", "scripts", "benchmark"):
        shutil.copytree(base/name, root/name)
    specialize(root)
    if args.goals:
        goals_basis(root)
    if args.compact:
        import compact
        compact.specialize(root)
        if args.mask:
            import project_mask
            project_mask.specialize(root)
            if args.near:
                import neighbor
                neighbor.machine(root)
                neighbor.proof(root)
                if args.frame:
                    framing(root)
                    if args.late:
                        import late
                        late.specialize(root)
                        if args.refs:
                            import refs
                            refs.specialize(root)
                            if args.quartet:
                                import quartet
                                quartet.specialize(root)
                            if args.marker:
                                import marker
                                marker.specialize(root)
    if args.fused:
        import fused
        fused.specialize(root)
    if args.deep:
        import deep
        deep.specialize(root, deep.frame_scale(deep.LARGE_FRAMES) if args.large_stack else 8)
        if args.long_walk or (args.large_stack and deep.LONG_PROFILE):
            deep.long_walk(root)
        if args.large_stack:
            stack = 48 * deep.LARGE_FRAMES + 2**20
            once(root/"Makefile", "-o build/verified-holtrace src/typed_launch.c",
                 f"-DHT_LARGE_STACK -DHT_STACK_BYTES={stack} -o build/verified-holtrace src/typed_launch.c")
    if args.thp:
        once(root/"Makefile", "-DHT_WIDE -o $@ src/typed_launch.c",
             "-DHT_WIDE -DHT_THP -o $@ src/typed_launch.c")
    out = root/"build"
    out.mkdir()
    subprocess.run(["make", "-j2", "build/typed", "audit"], cwd=root, check=True)
    if args.deep:
        for unit in ("smatch", "tmatch", "visit"):
            binary = "build/" + unit + "-test"
            subprocess.run(["make", binary], cwd=root, check=True)
            subprocess.run([binary], cwd=root, check=True)
    if args.filter:
        subprocess.run(["make", "build/try-filter"], cwd=root, check=True)
        for suffix in ("", ".bin", ".classes"):
            shutil.copy(out/("try-filter"+suffix), out/("typed"+suffix))
        if (build/"fermat-pruned.50").exists():
            (out/"fermat-pruned.50").symlink_to(build/"fermat-pruned.50")
            subprocess.run(["python3", "tests/anchors.py"], cwd=root, check=True)
    if (build/"prime.50").exists():
        (out/"prime.50").symlink_to(build/"prime.50")
        subprocess.run(["make", "test-typed"], cwd=root, check=True)
    else:
        subprocess.run(["python3", "tests/typed.py"], cwd=root, check=True)
    if args.multi:
        subprocess.run(["make", "build/typed-multi"], cwd=root, check=True)
        for suffix in ("", ".bin"):
            install(out/("typed-multi"+suffix), build/("typed-multi"+suffix))
        return
    if args.profile and not args.near:
        subprocess.run(["make", "build/typed-profile"], cwd=root, check=True)
        with (build/"typed-wide-profile.json").open("w") as log:
            subprocess.run(["python3", "benchmark/typed-profile.py",
                            build/"fermat-pruned.50", "full"], cwd=root, stdout=log, check=True)
        return
    target = "typed-filter" if args.filter else "typed-wide"
    if args.compact:
        target = "typed-mask" if args.mask else "typed-compact"
        binder = (out/"bindcode.bin").read_bytes()
        core = (out/"typed.bin").read_bytes()
        count = 17 if args.mask else 18
        if args.near:
            target = "typed-frame" if args.frame else "typed-near"
            if args.late:
                target = "typed-quartet" if args.quartet else "typed-marker" if args.marker else "typed-refs" if args.refs else "typed-late"
            if args.checker:
                target = "typed-large" if args.large_stack else "typed-long" if args.long_walk else "typed-deep" if args.deep else "typed-fused" if args.fused else "typed-combined"
            count = 14
            pair = (out/"near.bin").read_bytes()
            if len(pair) != 115 or core.count(pair) != 3:
                raise ValueError("unexpected linked locality binder count")
        if len(binder) != 77 or core.count(binder) != count:
            raise ValueError("unexpected linked compact binder count")
    if args.thp:
        target += "-thp"
    for suffix in ("", ".bin", ".classes"):
        install(out/("typed"+suffix), build/(target+suffix))
    if args.mask or (args.compact and args.compose):
        shutil.copy(out/"typed.bin", out/"typed-compact.bin")
        subprocess.run(["make", "link-start", "build/mask_project.bin", "build/near.o"], cwd=root, check=True)
        # Run on the exact linked executables too. This covers the actual
        # startup path and each compiled version of the manifest scanner.
        tests = ["python3", "tests/typed.py", "--binary"]
        def test_linked(name):
            subprocess.run(tests + ["build/"+name] + (["--prime"] if (out/"prime.50").exists() else []),
                           cwd=root, check=True)
        test_linked("typed-start")
        starter = target+"-start" if args.mask else "typed-start"
        for suffix in ("", ".bin", ".image"):
            install(out/("typed-start"+suffix), build/(starter+suffix))
        if args.near:
            subprocess.run(["make", "link-start-base"], cwd=root, check=True)
            test_linked("typed-start-base")
            for suffix in ("", ".image"):
                install(out/("typed-start-base"+suffix), build/(target+"-base"+suffix))
            install(out/"typed.bin", build/(target+"-base.bin"))
            if args.checker:
                subprocess.run(["make", "link-checker"], cwd=root, check=True)
                test_linked("verified-holtrace")
                dest = "checker-large" if args.large_stack else "checker-long" if args.long_walk else "checker-deep" if args.deep else "checker-fused" if args.fused else "verified-holtrace"
                for suffix in ("", ".image", ".bin"):
                    install(out/("verified-holtrace"+suffix), build/(dest+suffix))
            if args.frame and not args.late:
                subprocess.run(["make", "link-hint-scan"], cwd=root, check=True)
                for mode in ("scan-start", "scan-base"):
                    test_linked(mode)
                    for suffix in ("", ".image"):
                        install(out/(mode+suffix), build/("typed-"+mode+suffix))
                    install(out/"typed.bin", build/("typed-"+mode+".bin"))
            if args.profile:
                subprocess.run(["make", "link-near-profile"], cwd=root, check=True)
                name = target+"-profile"
                mode = "--checker" if args.checker else "--marker" if args.marker else "--refs" if args.refs else "--near"
                if args.fused:
                    mode = "--fused"
                size = os.environ.get("PROFILE_MIB", "full")
                if size != "full":
                    size = str(int(size))
                    name += "-"+size
                source = build/"fermat-pruned.50"
                if args.checker:
                    proof = os.environ.get("PROFILE_PROOF",
                        "shortened" if os.environ.get("PROFILE_SHORT") == "1" else "pruned")
                    if proof not in ("pruned", "shortened", "subsumed", "instances", "closed", "aligned", "separated", "partitioned",
                                     "lambda", "poly", "atoms", "atoms-partitioned", "data", "norms", "norms-partitioned",
                                     "shared", "lifted", "merged", "palette", "sparse"):
                        raise ValueError("unexpected proof variant")
                    if proof != "pruned":
                        name += "-"+proof
                        source = build/f"fermat-{proof}.50"
                with (build/(name+".json")).open("w") as log:
                    subprocess.run(["python3", "benchmark/typed-profile.py",
                                    source, size, mode], cwd=root,
                                   stdout=log, check=True)
                return
    if args.prove or args.compose:
        for directory in ("local", "hol-light", "holtrace-20261122"):
            (out/directory).symlink_to(build/directory)
        subprocess.run(["cp", "-R", "--reflink=auto", build/"s2n-bignum", out], check=True)
        if args.compose:
            subprocess.run(["make", "-j2", "check"], cwd=root, check=True)
            if args.requests:
                objects = ["build/requests.o", "build/scale_relay.o"]
                target = "requests-many" if args.many else "requests-large"
                if args.arena:
                    objects.append("build/reserve.o")
                    target = "holtrace-goals" if args.goals else "requests-arena"
                if args.intro:
                    import intro
                    intro.prepare(root, large=args.large_stack)
                    once(root/"scripts/prove.sh", "HT_ECHO_GATE;HT_ECHO_SOUND;HT_ECHO_BACK;HT_ECHO_MACHINE;HT_MANY_GOALS_MACHINE;HT_RESERVE_WRITE;",
                         "HT_ECHO_GATE;HT_ECHO_SOUND;HT_ECHO_BACK;HT_ECHO_MACHINE;HT_MANY_GOALS_MACHINE;"
                         "HT_INTRO_STANDARD;HT_INTRO_NAMES;HT_INTRO_SPLIT;HT_LAW_END;"
                         "HT_AN_FETCH_C;HT_AN_FETCH_D;HT_TD_MONITOR_SOURCE;HT_RESERVE_WRITE;")
                if args.sheet:
                    # Use the same typed engine as --intro. Replace the
                    # manifest-based gate and the request runtime bound.
                    with (root/"scripts/catalog.patch").open("rb") as patch:
                        subprocess.run(["patch","-p1","--fuzz=0","--batch","--forward"],
                                       cwd=root, stdin=patch, check=True)
                    objects.extend(["build/deck.o", "build/sheet.o", "build/sheet-rq.o"])
                    once(root/"scripts/prove.sh", "HT_INTRO_NAMES;HT_INTRO_SPLIT;",
                         "HT_SHEET_MAP;HT_SHEET_LENGTH;HT_SHEET_LINES;HT_SHEET_ALL;"
                         "HT_SHEET_BASIS;HT_SHEET_TRANSPORT;HT_SHEET_STEP;HT_SHEET_LOOP;"
                         "HT_SHEET_CODE;HT_SHEET_ENTRY;HT_SHEET_WINDOW;HT_SHEET_PROBE;"
                         "HT_DECK_FIXED;HT_DECK_LOOP;HT_DECK_CODE;HT_DECK_ENTRY;")
                    once(root/"scripts/prove.sh", "file=../../proof/goals_machine.ml",
                         "file=../../proof/goals_example.ml")
                    once(root/"scripts/prove.sh", "HT_GENERAL_GOALS;HT_GOALS_CHECKER]",
                         "HT_GENERAL_GOALS;HT_GOALS_CHECKER;HT_ROW_ONE;HT_ROW_JOIN;HT_ROW_AGREE;"
                         "HT_ROW_EXISTS;HT_ROW_READ;HT_ROW_KEEP;HT_ROW_HALF;HT_ROW_BYTES;"
                         "HT_ROW_DECODE;HT_ROW_LIST;HT_ROW_IMAGE;HT_SHEET_ROWS;HT_GENERAL_ROWS;"
                         "HT_FLAT_BUFFER;HT_FLAT_INDEX;HT_FLAT_NATIVE;HT_FLAT_OCTETS;"
                         "HT_FLAT_VECTORS;HT_FLAT_EDGE;HT_FLAT_ARRAY;HT_FLAT_DIRECTORY;"
                         "HT_FLAT_SOURCE;HT_FLAT_ROWS;HT_FLAT_BUILD;HT_FLAT_SCAN;HT_FLAT_PROTECT;"
                         "HT_FLAT_HEAD;HT_FLAT_MAPPED;HT_FLAT_FIRST;HT_FLAT_FIXED;HT_FLAT_READER;"
                         "HT_FLAT_AFTER_BUILD;HT_FLAT_VIEW;HT_FLAT_GAP;HT_FLAT_DECK;"
                         "HT_GOALS_FLAT_ENTRY;HT_GOALS_FLAT_MACHINE;HT_FLAT_SORTED;HT_FLAT_LOADS;"
                         "HT_FLAT_MEMORY;HT_FLAT_INPUT;HT_FLAT_PLACED;HT_FLAT_ZERO;"
                         "HT_FLAT_ZERO_WORD;HT_FLAT_REGISTERS;HT_FLAT_POPULATE;"
                         "HT_EXAMPLE_GENERAL_SPACE;HT_EXAMPLE_GENERAL;HT_EXAMPLE_SHORTS;"
                         "HT_EXAMPLE_STREAM_SPACE;HT_EXAMPLE_SITE;HT_EXAMPLE_STATE;"
                         "HT_GOALS_STREAM_EXAMPLE;HT_GOALS_GENERAL_EXAMPLE;HT_GOALS_FLAT_EXISTS;"
                         "HT_GOALS_ENTRY_EXISTS]")
                    if args.statements:
                        import statements
                        statements.specialize(root)
                subprocess.run(["make", "audit", *objects], cwd=root, check=True)
                subprocess.run(["scripts/prove.sh", target], cwd=root, check=True)
                return
            if args.prepare:
                # The combined modules must be local to this exact build.
                subprocess.run(["python3", "scripts/export-modules.py", "--typed"],
                               cwd=root, check=True)
                return
            if args.framer_task:
                prove = root/"scripts/prove.sh"
                task = "frame_task" if args.deep else "pruned_frame_task"
                once(prove, "file=../../proof/startup_model.ml", f"file=../../proof/{task}.ml")
                audit = ("HT_FRAMER_DECODE;HT_FRAMER_TOKENS;HT_FRAMER_FIELDS;HT_FRAMER_SOUND;"
                         "HT_FRAMER_MACHINE;HT_START_FRAMER_MACHINE;")
                export = 'ht_write_framer "../framer.tokens"; '
                if not args.deep:
                    audit += audit.replace("FRAMER", "PRUNED_FRAMER")
                    export += 'ht_write_pruned_framer "../pruned-framer.tokens"; '
                once(prove, "HT_START_ARITH_MACHINE;", "HT_START_ARITH_MACHINE;" + audit)
                once(prove, 'print_endline "TYPED_CHECKED"',
                     '(' + export + 'print_endline "TYPED_CHECKED")')
            subprocess.run(["scripts/prove.sh", "typed"], cwd=root, check=True)
            if args.framer_task:
                install(out/"framer.tokens", build/("deep-framer.tokens" if args.deep else "framer.tokens"))
                if not args.deep:
                    install(out/"pruned-framer.tokens", build/"pruned-framer.tokens")
        else:
            subprocess.run(["make", "-j2", "prove-outer"], cwd=root, check=True)


if __name__ == "__main__":
    main()
