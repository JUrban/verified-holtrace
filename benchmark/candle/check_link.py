"""Use the prime theorem as a stand-in to test final-export selection."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

base = Path(__file__).parent
src = Path("build/prime.50").read_bytes()
ref = json.loads((base/"results.json").read_text())["prime"]
assert hashlib.sha256(src).hexdigest() == ref["sha256"]
assert src.endswith(b"/!ONE_OR_PRIME\n")
body = b"".join(line for line in src.splitlines(keepends=True) if not line.startswith(b"/"))
label = b"/!FERMAT_LAST_THEOREM\n"
Path("build/prime-named.50").write_bytes(body+label)
Path("build/prime-unnamed.50").write_bytes(body)
Path("build/prime-duplicate.50").write_bytes(body+2*label)
command = (base/"boot.ml").read_text() + """
#use "../../benchmark/candle/flt.ml";;
#use "../../benchmark/candle/link.ml";;
let check_link () =
  let replay = start_segments () in
  let check name text = replay ("../prime-" ^ name ^ ".50",597,176338,91068,0,Some text) in
  let rejects name text expected =
    try let th = check name text in false with Failure msg ->
      let n = String.length msg in let m = String.length expected in
      if n >= m && String.sub msg (n-m) m = expected then true else failwith msg in
  require (rejects "named" flt_target "wrong FLT target") "wrong target not rejected";
  require (rejects "unnamed" prime "missing FLT target") "accepted missing name";
  require (rejects "duplicate" prime "unexpected name") "accepted repeated name";
  let p = check "named" prime in
  require (hyp p = [] && ht_tm (concl p) = prime) "wrong exported theorem";
  require (rejects "named" prime "after last") "accepted after last";
  Kernel.print_thm p;
  print_endline "FINAL_SELECTION_TEST_OK";;
check_link ();;
"""
env = dict(os.environ, CML_HEAP_SIZE="1536", CML_STACK_SIZE="128")
p = subprocess.run(["./candle.sh"], cwd="build/candle", env=env, input=command.encode(),
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
Path("build/candle-check-link.log").write_bytes(p.stdout)
if (p.returncode or b"FINAL_SELECTION_TEST_OK" not in p.stdout or b"(Sequent " not in p.stdout
        or p.stdout.count(b"(NewAxiom") != 3 or b"EXCEPTION:" in p.stdout or b"ERROR:" in p.stdout):
    raise SystemExit("inspect build/candle-check-link.log")
print("PASS: Candle requires the requested statement and a unique final name")
