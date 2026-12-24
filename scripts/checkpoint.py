#!/usr/bin/env python3
"""Local incremental HOL Light development. Never used by make prove."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import select
import subprocess as sp
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"
BIN = BUILD / "dmtcp-local/bin"
HOL = BUILD / "hol-light"
S2N = BUILD / "s2n-bignum"
CACHE = BUILD / "checkpoints"
SUCCESS = "HT_DEVELOPMENT_READY"
END = "HT_DEVELOPMENT_END"
ERROR = re.compile(r"(^|# *)(Error|Exception)(:| in)|Parse error|Unbound (value|module)", re.M)
UNSAFE_IMAGE = b"Inconsistent JAlloc"
REQUEST_TABLE = "src/requests.inc"
GENERAL_TABLE = "src/general.inc"
SCALE_TABLE = "src/scale.inc"
ECHO_TABLE = "src/echo.inc"
GOALS_TABLE = "src/goals.inc"
INTRO_TABLE = "src/intro.inc"
INTRO_GENERAL = "src/intro_general.inc"


def save_image(proc, work, env):
    """Wait for publication and retry if DMTCP expanded its allocator mid-snapshot."""
    port = (work/"port").read_text().strip()
    for attempt in range(3):
        start = (work/"log").stat().st_size
        sp.run([BIN/"dmtcp_command", "-p", port, "-bc"], env=env, check=True, timeout=90)
        # A coordinator acknowledgement can precede the image rename.
        deadline = time.monotonic() + 90
        while not any(work.glob("*.dmtcp")):
            if proc.poll() is not None or time.monotonic() >= deadline:
                raise SystemExit("checkpoint did not finish")
            time.sleep(.1)
        image, = work.glob("*.dmtcp")
        # Wait for the worker to resume and finish logging any diagnostics.
        marker = f"HT_CHECKPOINT_RESUMED_{attempt}"
        proc.stdin.write(f'print_endline "{marker}";;\n'.encode())
        proc.stdin.flush()
        with (work/"log").open("rb") as stream:
            stream.seek(start)
            output = b""
            while marker.encode() not in output:
                if proc.poll() is not None or time.monotonic() >= deadline:
                    raise SystemExit("checkpoint worker did not resume")
                output += stream.read()
                time.sleep(.05)
        if UNSAFE_IMAGE not in output:
            return image
        print("DMTCP reported inconsistent JAlloc. Discarding image and retrying.", flush=True)
        image.unlink()
    raise SystemExit("DMTCP allocator remained inconsistent")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def with_program_table(files):
    # rq_program.ml reads the table with string_of_file. HOL's loaded_files
    # only lists ML sources. Include the table on restore as well so that a
    # checkpoint made before this dependency was tracked cannot bypass it.
    files = set(files)
    if "proof/rq_program.ml" in files:
        files.add(INTRO_GENERAL if "proof/intro_test.ml" in files else
                  GENERAL_TABLE if "proof/binder_general.ml" in files else REQUEST_TABLE)
    if "proof/scale_program.ml" in files:
        files.add(SCALE_TABLE)
    if "proof/echo_program.ml" in files:
        files.add(INTRO_TABLE if "proof/intro_test.ml" in files else
                  GOALS_TABLE if "proof/goals_test.ml" in files else ECHO_TABLE)
    return files


def stamp(files):
    files = with_program_table(files)
    pins = {}
    for repo in [HOL, S2N, BUILD / "Zarith", BUILD / "dmtcp"]:
        sp.run(["git", "diff", "--exit-code", "--quiet", "HEAD"], cwd=repo, check=True)
        pins[repo.name] = sp.check_output(["git", "rev-parse", "HEAD"], cwd=repo,
                                          text=True).strip()
    return dict(root=str(ROOT), pins=pins, files={f: digest(ROOT / f) for f in sorted(files)})


def proof_directories():
    return [ROOT / "proof", *(BUILD / name for name in ("exp-proof", "spec-proof", "outer-proof"))]


def dependencies(loaded):
    # HOL Light records basename and content digest for each successful needs.
    files = {"build/hol-light/ocaml-hol", "build/dmtcp-local/bin/dmtcp_restart"}
    for row in loaded.read_text().splitlines():
        name, md5 = row.split("\t")
        for directory in proof_directories():
            path = directory / name
            if not path.is_file() or hashlib.md5(path.read_bytes()).hexdigest() != md5:
                continue
            files.add(str(path.relative_to(ROOT)))
            for obj in re.findall(r'"\.\./([a-z0-9_]+\.o)"', path.read_text()):
                files.add("build/" + obj)
    if "proof/combined.ml" in files:
        files.update(["build/modelset.ml", "build/semantics.ml"])
    return with_program_table(files)


def checkpoint_name(value):
    if not re.fullmatch(r"[a-zA-Z0-9_-]+", value):
        raise argparse.ArgumentTypeError("use a simple checkpoint name")
    return CACHE / value


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--from", type=checkpoint_name, dest="parent")
    cli.add_argument("--save", type=checkpoint_name)
    cli.add_argument("--repl", action="store_true",
                     help="continue in a private HOL session after checking the prefix")
    cli.add_argument("proofs", nargs="*", type=Path)
    opt = cli.parse_args()
    os.umask(0o077)
    CACHE.mkdir(exist_ok=True)
    env = dict(PATH=str(BIN)+":"+os.environ["PATH"], HOME=str(Path.home()),
               USER=os.environ["USER"], LANG="C.UTF-8", OCAMLPATH=str(BUILD/"local"),
               CAML_LD_LIBRARY_PATH=str(BUILD/"local/zarith"), HOLLIGHT_DIR=str(HOL),
               HOLLIGHT_DEBUG_INFO="1", HOLLIGHT_USE_MODULE="0")
    paths = []
    for path in opt.proofs:
        path = path.resolve(strict=True)
        if path.parent != ROOT/"proof" or not re.fullmatch(r"[a-z0-9_]+\.ml", path.name):
            cli.error("expected proof/*.ml")
        paths.append(path)
    flags = ["--new-coordinator", "--coord-port", "0"]
    if opt.parent:
        if not (opt.parent/"manifest.json").is_file():
            cli.error(f"missing or incomplete checkpoint: {opt.parent}")
        meta = json.loads((opt.parent/"manifest.json").read_text())
        if not meta.get("checked_allocator") and UNSAFE_IMAGE in (opt.parent/"log").read_bytes():
            cli.error("DMTCP reported an inconsistent allocator, rebuild from an earlier checkpoint")
        if stamp(meta["sources"]["files"]) != meta["sources"]:
            cli.error("checkpoint inputs changed, rebuild from an earlier stage")
        image = opt.parent/meta["image"]
        if digest(image) != meta["sha256"]:
            cli.error("checkpoint image changed")
        command = [BIN/"dmtcp_restart", *flags]
        tail = [image]
    else:
        command = [BIN/"dmtcp_launch", *flags, "--no-gzip"]
        tail = [HOL/"ocaml-hol", "-init", HOL/"hol.ml", "-I", HOL]
    if opt.save:
        if opt.save.exists():
            cli.error(f"checkpoint directory already exists: {opt.save}")
        work = opt.save
        work.mkdir()
    else:
        work = Path(tempfile.mkdtemp(prefix="run-", dir=CACHE))
    command += ["--port-file", work/"port", "--ckptdir", work, *tail]
    loaded = work/"loaded"
    phrases = [f'Sys.chdir "{S2N}";;', 'needs "x86/proofs/base.ml";;',
               'if not (List.mem ".." !load_path) then load_path := !load_path @ [".."];;']
    phrases += [f'needs "../../proof/{p.name}";;' for p in paths]
    phrases.append(f'let ch = open_out "{loaded}" in List.iter (fun (n,d) -> '
                   'Printf.fprintf ch "%s\\t%s\\n" n (Digest.to_hex d)) !loaded_files; close_out ch;;')
    phrases.append(f'check_axioms(); print_endline "{SUCCESS}";;')
    phrases.append(f'print_endline "{END}";;')
    initial = {str(f.relative_to(ROOT)): digest(f)
               for directory, pattern in [*((p, "*.ml") for p in proof_directories()),
                                          (BUILD,"*.o"), (ROOT,REQUEST_TABLE), (ROOT,SCALE_TABLE),
                                          (ROOT,ECHO_TABLE), (ROOT,GOALS_TABLE), (ROOT,INTRO_TABLE),
                                          (ROOT,INTRO_GENERAL), (ROOT,GENERAL_TABLE)]
               for f in directory.glob(pattern)}
    print("Development log", work/"log", flush=True)
    start = time.monotonic()
    with (work/"log").open("wb") as out:
        proc = sp.Popen(command, env=env, cwd=work if opt.parent else S2N, stdin=sp.PIPE, stdout=out, stderr=sp.STDOUT)
        try:
            proc.stdin.write(("\n".join(phrases)+"\n").encode())
            proc.stdin.flush()
            with (work/"log").open("rb") as stream:
                buf = b""
                while proc.poll() is None:
                    buf = buf[-128:] + stream.read()
                    if END.encode() in buf:
                        break
                    time.sleep(.1)
            raw = (work/"log").read_bytes()
            log = raw.decode(errors="replace")
            if proc.poll() is not None:
                raise SystemExit(f"HOL worker exited during load (status {proc.returncode})\n"+log[-800:])
            if not re.search(rf"^(# *)?{SUCCESS}$", log, re.M) or ERROR.search(log):
                raise SystemExit("HOL development load failed\n"+log[-800:])
            files = dependencies(loaded)
            if any(digest(ROOT/file) != initial[file] for file in files & initial.keys()):
                raise SystemExit("loaded files changed during the proof run")
            for path in paths:
                if str(path.relative_to(ROOT)) not in files:
                    raise SystemExit(f"file missing from successful loads: {path}")
            if opt.save:
                image = save_image(proc, work, env)
                meta = dict(image=image.name, sha256=digest(image), sources=stamp(files),
                            checked_allocator=True)
                (work/"manifest.json").write_text(json.dumps(meta, indent=2)+"\n")
            if opt.repl:
                # Only the checked prefix can be saved. User phrases run on
                # this worker after the checkpoint, never in the proof audit.
                def follow():
                    with (work/"log").open("rb") as stream:
                        stream.seek(len(raw))
                        while proc.poll() is None:
                            data = stream.read()
                            if data:
                                sys.stdout.buffer.write(data)
                                sys.stdout.buffer.flush()
                            else:
                                time.sleep(.05)
                        sys.stdout.buffer.write(stream.read())
                        sys.stdout.buffer.flush()
                print("Prefix ready. Enter HOL phrases ending in ;; and EOF to quit.", flush=True)
                reader = threading.Thread(target=follow, daemon=True)
                reader.start()
                while proc.poll() is None:
                    if not select.select([sys.stdin], [], [], .25)[0]:
                        continue
                    data = os.read(sys.stdin.fileno(), 65536)
                    if not data:
                        break
                    proc.stdin.write(data)
                    proc.stdin.flush()
        finally:
            proc.stdin.close()
            result = proc.wait(timeout=45)
    if opt.repl:
        reader.join()
    if result:
        raise SystemExit(f"HOL worker exited with status {result}")
    print(f"Development load passed in {time.monotonic()-start:.2f} s")


if __name__ == "__main__":
    main()
