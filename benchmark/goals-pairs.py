#!/usr/bin/env python3
"""Attribute streaming goals VM pair bytes to the procedure issuing PAIR.

Run make holtrace-goals in the chosen tree first. Supply hints from
--save-hints on these inputs. This instrumented copy is for profiling
only. Check verdicts and overall counts on the ordinary binary separately.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

# Entry PCs from rq_assemble. See goals-index.txt for extracting the map.
names = ("ht_stamp", "TYPE_SUBST", "ht_reader_mark", "RACONV", "typeof",
         "ht_wt", "ht_localize", "ht_in_language")
tables = {
    "1c8c1a6b4458b6cede000f6fcbaf423e987c97d71e8963b64c4d1c96739d5d01":
        (4171, 5627, 2621, 6162, 2729, 1555, 4651, 1652),
    "d1127ce406310b84175208810bf5deb9d5628b5d6578ece54ab525d9d80c1859":
        (3551, 5422, 2176, 5660, 2650, 4402, 4046, 4351),
}

# The assembler shares instruction tails. Track the active procedure at
# CALL/RETURN rather than assigning a PC range to each procedure. RBX
# and RBP are scratch at those instructions and at PAIR.
hooks = {
    "rq_check": """
    mov [rip+pair_base], rdx
    mov [rip+fuel], r9
    mov QWORD PTR [rip+frames+8], 6
    mov QWORD PTR [rip+depth], 1""",
    "rq_enter": """
    mov [rip+file_end], rdi""",
    "rq_op16": """
    mov rbx, [rip+depth]
    inc rbx
    cmp rbx, 16777216
    jae .Loverflow
    lea rbp, [rip+frames]
    mov [rbp+rbx*8], r8
    mov [rip+depth], rbx""",
    "rq_op17": """
    sub QWORD PTR [rip+depth], 1
    jc .Loverflow""",
    "rq_op5": """
    mov rbx, [rip+depth]
    lea rbp, [rip+frames]
    mov rbx, [rbp+rbx*8]
    lea rbp, [rip+sites]
    add QWORD PTR [rbp+rbx*8], 16""",
    "rq_exit": """
    mov [rip+heap_end], rdi
    sub [rip+fuel], r9""",
}
report = r"""
#include <stdio.h>
unsigned long pair_base, file_end, heap_end, fuel, depth, frames[16777216], sites[65536];
__attribute__((destructor)) static void report(void) {
    fprintf(stderr, "vm %lu %lu %lu\n", fuel, heap_end-pair_base, file_end-pair_base);
    for (unsigned i=0; i<65536; ++i)
        if (sites[i]) fprintf(stderr, "%u %lu\n", i, sites[i]);
}
"""
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--root", type=Path, default=Path("."))
parser.add_argument("goals")
parser.add_argument("proof")
parser.add_argument("hints")
args = parser.parse_args()
src, build = args.root/"src", args.root/"build"
digest = sha256((src/"sheet.inc").read_bytes()).hexdigest()
if digest not in tables:
    raise SystemExit("unknown table, update procedure map first")
runtime = (src/"requests.S").read_text()
for label, hook in hooks.items():
    if runtime.count(label+":") != 1:
        raise SystemExit("missing or ambiguous label " + label)
    runtime = runtime.replace(label+":", label+":"+hook)
with TemporaryDirectory(dir=build) as temp:
    tmp = Path(temp)
    (tmp/"vm.S").write_text('#include "deck.S"\n#include "sheet.S"\n' +
                            runtime + "\n.text\n.Loverflow: ud2\n")
    (tmp/"report.c").write_text(report)
    subprocess.run(["gcc", "-O3", "-I"+str(src), "-DHT_SHEET", tmp/"report.c",
                    tmp/"vm.S", build/"sheet-large-launch.o", build/"sheet-large-call.o",
                    build/"sheet-diagnostic.o", "-o", tmp/"profile"], check=True)
    run = subprocess.run([tmp/"profile", "--hints", args.hints, "--mib", "49152",
                          "--ticks", "500000000000", args.goals, args.proof],
                         capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(f"profile failed ({run.returncode})\n{run.stderr[:300]}")
    header, *rows = run.stderr.splitlines()
    ticks, total, files = map(int, header.split()[1:])
    counts = {int(pc): int(cost) for pc, cost in map(str.split, rows)}
    if files + sum(counts.values()) != total:
        raise SystemExit("pair totals disagree")
    print(f"sheet.inc {digest}\n{ticks} instructions, {total} pair bytes")
    print(f"     {'input lists':19} {files:12}")
    for pc, name in zip(tables[digest], names):
        print(f"{pc:4} {name:19} {counts.pop(pc, 0):12}")
    print(f"     {'other procedures':19} {sum(counts.values()):12}")
