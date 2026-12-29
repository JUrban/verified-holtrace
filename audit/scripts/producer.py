#!/usr/bin/env python3
"""Regenerate ONE_OR_PRIME with the same cut exporter as the FLT run."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from wide import once


def truncate(path, text):
    src = path.read_text()
    if src.count(text) != 1:
        raise ValueError(f"expected a unique stopping point in {path}")
    path.write_text(src[:src.index(text)])


def prepare(src, work, mode):
    hol = work/"hol"
    subprocess.run(["cp", "-R", "--reflink=auto", src, hol], check=True)
    subprocess.run(["ocamlc", "-I", "+compiler-libs", "-c",
                    Path("scripts/origin.ml").resolve(), "-o", "origin.cmo"], cwd=hol, check=True)
    once(hol/"holtrace_loader.ml", "Toploop.execute_phrase true ppf ph",
         "Origin.execute s true ppf ph")
    once(hol/"holtrace_save.ml", "    trace 't' (map termid2compress ids)",
         "    Origin.claim ();\n    trace 't' (map termid2compress ids)")
    truncate(hol/"hol.ml", "#install_printer pp_print_num;;")
    truncate(hol/"hol_lib.ml", 'loads "sets.ml";;')
    truncate(hol/"int.ml", "let ONE_OR_PRIME_DIVIDES_OR_COPRIME = prove")
    if mode in ("sym", "both", "combined"):
        # Derive a reusable symmetry equivalence with the original SYM.
        # Instantiate its type first, then its two term variables together.
        once(hol/"equal.ml", "let ALPHA tm1 tm2 =", """let SYM =
  let x = `htx:A` and y = `hty:A` in
  let p = mk_eq(x,y) and q = mk_eq(y,x) in
  let lemma = DEDUCT_ANTISYM_RULE (SYM(ASSUME q)) (SYM(ASSUME p)) in
  fun th ->
    let l,r = dest_eq(concl th) in
    let ty = type_of l in
    let instance = INST_TYPE [ty,aty] lemma in
    EQ_MP (INST [l,mk_var("htx",ty); r,mk_var("hty",ty)] instance) th;;

let ALPHA tm1 tm2 =""")
    if mode in ("spec", "both", "reuse", "combined"):
        # Keep the universal as a hypothesis of the template. Discharge
        # that hypothesis with a single Z and P after specialization.
        once(hol/"bool.ml", "    DISCH_ALL (EQT_ELIM th3) in", "    EQT_ELIM th3 in")
        once(hol/"bool.ml", """        CONV_RULE BETA_CONV
         (MP (PINST [snd(dest_var(bndvar abs)),aty] [abs,P; tm,x] pth) th)""",
             """        let inst = PINST [snd(dest_var(bndvar abs)),aty] [abs,P; tm,x] pth in
        CONV_RULE BETA_CONV (EQ_MP (DEDUCT_ANTISYM_RULE th inst) th)""")
    if mode in ("reuse", "combined"):
        # Open at the binder once. The exporter shares equal sequents, so
        # subsequent uses can specialize this proof with one INST.
        once(hol/"bool.ml", "let SPECL tms th =", """let SPEC tm th =
  let v = bndvar(rand(concl th)) in
  if tm = v || type_of tm <> type_of v || exists (vfree_in v) (hyp th)
  then SPEC tm th
  else INST [tm,v] (SPEC v th);;

let SPECL tms th =""")
    init = work/"init.ml"
    init.write_text('''#directory "+compiler-libs";;
#load "origin.cmo";;
#use "hol.ml";;
#use "report_origin.ml";;
''')
    (hol/"report_origin.ml").write_text('''let () =
  let expected = `!p. p = 1 \\/ prime p <=> !n. n divides p ==> n = 1 \\/ n = p` in
  if hyp ONE_OR_PRIME <> [] || not(aconv expected (concl ONE_OR_PRIME)) ||
     subtract (axioms()) [INFINITY_AX; SELECT_AX; ETA_AX] <> [] then
    failwith "wrong statement or axiom";
  holtrace_nameonethm ("ONE_OR_PRIME",ONE_OR_PRIME);
  holtrace_stop();
  Origin.finish();
  print_endline "PRODUCED";;
''')
    return hol, init


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("baseline","sym","spec","both","reuse","combined"))
    args = parser.parse_args()
    base = Path("build").resolve()
    src = base/"flt/hol-light-trace"
    work = Path(tempfile.mkdtemp(prefix="producer-"+args.mode+"-", dir=base))
    print(work, flush=True)
    hol, init = prepare(src, work, args.mode)
    trace = work/"raw.50"
    env = dict(os.environ, HOLLIGHT_DIR=str(hol), HOLLIGHT_DEBUG_INFO="0",
               HOLTRACE_SAVE=str(trace), CAML_LD_LIBRARY_PATH=str(base/"local/zarith"),
               OCAMLPATH=str(base/"local"))
    for name in ("HOLLIGHT_USE_MODULE","HOLTRACE_CUT_MB","HOLTRACE_CUT_HARD_MB"):
        env.pop(name, None)
    with (work/"trace.log").open("w") as log:
        subprocess.run([hol/"ocaml-hol", "-init", init, "-I", hol], cwd=hol, env=env,
                       stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT, check=True)
    lines = (work/"trace.log").read_text(errors="replace").splitlines()
    if "PRODUCED" not in lines or any("Error:" in ln or "Exception:" in ln or
                                      "ok=false" in ln for ln in lines):
        raise RuntimeError(f"check {work}/trace.log")


if __name__ == "__main__":
    main()
