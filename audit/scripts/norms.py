#!/usr/bin/env python3
"""Regenerate universal-ring subproofs for the cyclotomic certificates."""
import argparse
import hashlib
import os
import re
from pathlib import Path
import subprocess

from producer import truncate


def certificates():
    src = Path("build/Fermat/FLT/cyclotomic_class.ml").read_bytes()
    if hashlib.sha256(src).hexdigest() != "130b7b0782351e24254aa66c72d5b7f90ffada2591b12e3bdd3f697ca09f1335":
        raise ValueError("unexpected Fermat source")
    _, tail = src.decode().split("let CYCLOTOMIC_FIELD_PID_13 = CYCLOTOMIC_PID_RULE 13 5950")
    primes = [int(q) for q in re.findall(r"(\d+), \[", tail)]
    if len(primes) != 62 or primes != sorted(set(primes)):
        raise ValueError("unexpected witness list")
    return tail.strip(), primes


def prepare(work):
    base = Path("build").resolve()
    src = base/"flt/hol-light-trace"
    work.mkdir()
    hol = work/"hol"
    subprocess.run(["cp","-R","--reflink=auto",src,hol], check=True)
    truncate(hol/"hol.ml", "#install_printer pp_print_num;;")
    ring = hol/"Library/ringtheory.ml"
    text = ring.read_text()
    i = text.index("let ring_homomorphism = new_definition")
    j = text.index("  let RING_WORD_UNIVERSAL =")
    k = text.index("  let RING_RING_WORD =", j)
    ring.write_text(text[:i] + "\nlet NORM_WORD =\n" + text[j:k] + "\n  RING_WORD_UNIVERSAL;;\n")
    init = work/"init.ml"
    init.write_text('''#use "hol.ml";;
needs "Library/ringtheory.ml";;
''')
    env = dict(os.environ, HOLLIGHT_DIR=str(hol), HOLLIGHT_DEBUG_INFO="0",
               HOLTRACE_SAVE=str(work/"norm.50"), CAML_LD_LIBRARY_PATH=str(base/"local/zarith"),
               OCAMLPATH=str(base/"local"))
    for name in ("HOLLIGHT_USE_MODULE","HOLTRACE_CUT_MB","HOLTRACE_CUT_HARD_MB"):
        env.pop(name, None)
    return [hol/"ocaml-hol","-init",init,"-I",hol], hol, env


def generate(work):
    command, folder, env = prepare(work)
    body, primes = certificates()
    run = work/"run.ml"
    run.write_text("let ht_nr_certs = " + body + """
let () =
  do_list (fun p -> ignore(ht_nr_prove p)) ht_nr_certs;
  check_axioms();
  holtrace_stop();
  print_endline "NORM_DONE";;
""")
    files = [Path("scripts/norms.ml").resolve(), run]
    with (work/"init.ml").open("a") as out:
        for path in files:
            out.write(f'#use "{path}";;\n')
    with (work/"log").open("w") as log:
        proc = subprocess.run(command, cwd=folder, env=env, stdin=subprocess.DEVNULL,
                              stdout=log, stderr=subprocess.STDOUT)
    text = (work/"log").read_text(errors="replace")
    found = [int(q) for q in re.findall(r"^NORM (\d+) ", text, re.M)]
    problem = re.search(r"Exception:|Error:|ok=false", text)
    if proc.returncode or found != primes or "NORM_DONE" not in text.splitlines() or problem:
        # The challenge cleans up the temporary HOL directory on failure.
        end = problem.end()+800 if problem else len(text)
        raise RuntimeError(f"norm export failed (exit {proc.returncode}, {len(found)} roots)\n"
                           + text[max(0,end-1600):end])
    return work/"norm.50"


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("work", type=Path)
    print(generate(cli.parse_args().work.resolve()))
