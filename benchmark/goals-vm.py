#!/usr/bin/env python3
"""Attribute VM instruction fetches on two fixed goals files.

Run make reference holtrace-goals first. Builds an unverified, temporary
instrumented copy. No verdict from this copy is used as proof evidence.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess as sp
import os

os.chdir(Path(__file__).resolve().parents[1])
# The positions below are specific to this generated table. See
# goals-vm.txt for how to recover them from HOL Light's assembler.
digest = "7fc816446165b52c27e2843768fe1d03a147770c0b82c121e2f61dc60a4faea9"
if sha256(Path("src/goals.inc").read_bytes()).hexdigest() != digest:
    raise SystemExit("different VM program, regenerate the procedure map first")
lists = {1994: "LENGTH terms", 4510: "EL terms", 1536: "LENGTH claims", 6137: "EL claims"}
names = {**lists, 4617: "typeof", 8083: "APPEND numbers", 8131: "ht_expected_type",
         139: "ht_goals_swaps", 522: "ht_swap_cons", 516: "ht_move_entry",
         1288: "ht_move_term", 1962: "ht_move_type", 1314: "ht_swaps numbers",
         3932: "ht_swaps types"}
vm = Path("src/requests.S").read_text()

# R9 counts down. At a call or return, debit the old procedure and credit
# the new one. RBP and RBX are scratch at both hooks. Save RAX and RCX.
# frames[0] starts at 0 (HALT), frames[1] at the root entry, 6.
# Each CALL fetch is charged to its caller, each RETURN to the callee.
charge = """
    push rax
    push rcx
    lea rax, [rip + costs]
    lea rcx, [rip + frames]
    mov rbp, [rip + depth]
    mov rbx, [rcx + rbp*8]
    sub [rax + rbx*8], r9
"""
resume = """
    mov [rip + depth], rbp
    mov rbx, [rcx + rbp*8]
    add [rax + rbx*8], r9
    pop rcx
    pop rax
"""
vm = vm.replace("rq_enter:", """rq_enter:
    mov [rip + costs + 6*8], r9
    mov QWORD PTR [rip + frames + 8], 6
    mov QWORD PTR [rip + depth], 1
""").replace("rq_op16:", "rq_op16:\n" + charge + """
    inc rbp
    cmp rbp, 1048576
    jae .Loverflow
    cmp r8, 9467
    jae .Loverflow
    mov [rcx + rbp*8], r8
""" + resume).replace("rq_op17:", "rq_op17:\n" + charge + """
    sub rbp, 1
    jc .Loverflow
""" + resume).replace("rq_exit:", """rq_exit:
    sub [rip + costs], r9
""")
vm += """
.text
.Loverflow: ud2
.bss
.balign 8
.global costs
costs: .zero 8*9467
depth: .zero 8
frames: .zero 8*1048576
"""
code = """
#include <stdio.h>
extern unsigned long costs[9467];
__attribute__((destructor)) static void report(void) {
    for (int i=0;i<9467;++i) if (costs[i]) fprintf(stderr,"%d %lu\\n",i,costs[i]);
}
"""
with TemporaryDirectory(dir="build") as directory:
    tmp = Path(directory)
    (tmp/"vm.S").write_text(vm)
    (tmp/"report.c").write_text(code)
    sp.run(["gcc", "-c", tmp/"vm.S", "-o", tmp/"vm.o"], check=True)
    sp.run(["gcc", "-c", tmp/"report.c", "-o", tmp/"report.o"], check=True)
    sp.run(["g++", "-O3", "-std=c++17", "-Ibuild", "-DHT_GOALS", "src/echo_propose.cpp",
            "build/goals-launch.o", "build/goals-call.o", tmp/"vm.o", tmp/"report.o",
            "build/requests-diagnostic.o", "-o", tmp/"profile"], check=True)
    for spec, count, ticks in [("real-prime-goals", 9, 148138643), ("real-requests", 4, 11499706689)]:
        result = sp.run([tmp/"profile", "--expect", str(count), "tests/"+spec+".50",
                         "build/hol_lib.50"], capture_output=True, text=True)
        if result.returncode:
            raise SystemExit(result.stderr)
        counts = {int(pc): int(cost) for pc, cost in map(str.split, result.stderr.splitlines())}
        if sum(counts.values()) != ticks:
            raise SystemExit(f"{spec} differs from the GDB tick count in holtrace-goals-order.txt")
        print(f"{spec}.50  {ticks:,} VM instructions", flush=True)
        for pc in sorted(names, key=lambda n: -counts[n]):
            print(f"{pc:4}  {names[pc]:20}  {counts[pc]:14,}  {counts[pc]/ticks:9.4%}")
        subtotal = sum(counts[pc] for pc in lists)
        print(f"LENGTH and EL, terms and claims together {subtotal:,} ({subtotal/ticks:.2%})\n")
