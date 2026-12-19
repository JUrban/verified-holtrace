# A verified x86-64 HOLTrace checker and a single-core check of Fermat’s Last Theorem

## Result

[HT_TASK_MACHINE](proof/typed_assembly.ml#L128) is a HOL Light theorem
about a 25,981-byte x86-64 checker. It quantifies over the input bytes
and a task specifying a closed goal, three allowed axiom statements and
required declarations. For every call meeting the memory and data
contract, a return value of 1 implies a derivation of the specified
goal with empty hypotheses in the checked theory. The proof covers
the parser, all ten inference rules, definitions, subset types and
the final sequent comparison. No part of the proof trace is assumed
correct.

[Two clean replays](RESULTS.md#generalized-call-replay) verified this
theorem and three corollaries for two different interners. With no
page advice, the compact checker and its 125-byte initializer checked
109,639,392 claims in a pruned proof of Fermat’s Last Theorem in
**129.22 seconds median on one core**. Bernstein’s unmodified C
checker took **139.24 seconds**. All ten samples showed zero
anonymous huge pages. With huge pages and a modified C allocator, the
same verified image took **86.54 seconds** against **115.28 seconds**
for C. The [combined entry proof](proof/startup_machine.ml)
and [complete image audit](RESULTS.md#linked-startup-trial) passed in a
fresh HOL Light process.

A [later build](RESULTS.md#inline-locality-build) appends certain
binder-free projections directly and groups hash buckets by the larger
child ID. `make prove-near` passed from scratch at `8ecac1b`. The linked
image and the ELF were identical to those used in [five matched pairs](RESULTS.md#matched-runs-with-bucket-locality).
With proof load on other cores the locality build took 74.129 s median
and the modified C control 122.051 s. At 45 s both had over 99.72%
huge-page coverage. These are separate runs from the compact comparison.

## The call theorem

The following is [the theorem](proof/typed_assembly.ml#L128) with
memory, capacity and saved-register parameters abbreviated.

```text
!job bs ...
  ht_task_layout job ... bs (pc+114) ...
  ==> hoare x86 (ht_task_startup job ... bs pc ...)
       (\s. ht_drive_return ... (read RAX s) s /\
            (read RAX s = word 0 \/
             read RAX s = word 1 /\
             ?ds. ht_task_check job (MAP val bs) = SOME ds /\
                  ht_task_result job (MAP ht_translate ds)))
```

This core entry is `ht_inference`. For the timed build,
[HT_START_TASK_MACHINE](proof/startup_machine.ml#L14) gives the same
postcondition starting at `ht_startup` with `ht_start_layout` and
`ht_start_entry`. HT_START_MACHINE specializes it to Fermat.
The 114-byte offset locates the driver
after the initial declaration check. The machine proof covers both.
The s2n-bignum `hoare` predicate requires eventual arrival at the
postcondition. [ht_drive_return](proof/drive.ml) specifies the return
address, stack pointer, preserved registers and result. Zero can mean
malformed input, a mismatched task or exhausted capacity. Neither
acceptance of every valid trace nor a time bound is claimed. In
particular, the type-instantiation matcher can reject above 2^26 visits
after unfolding shared subterms. The [input profile](SOUNDNESS.md#one-inference-per-claim)
requires a claim before the next ordinary inference.

[ht_task_check and ht_task_result](proof/typed_requirements.ml) connect
acceptance to a functional checker and then to a direct calculus with
[explicit type applications](proof/type_translation.ml). Every fresh
definition and subset type is checked against the earlier theory.
Introducing a subset requires a derivation of a witness satisfying its
predicate. Constant requirements fix exact equations. General subset
requirements check the operator number, representation predicate,
parameters and conversion functions. The external display name can be
absent from the comparison. The reserved indices for `prod` and `num`
recover both names for the Fermat task.

The proof maintains a correspondence between consumed records and
the reference state. ID decoding checks bounds before lookup. Named
terms retain their wire representation. Locally nameless projections
implement alpha-equivalence, including capture-avoiding comparisons
for term and type substitution. Hypotheses are compared in both
directions. The [compact interner](proof/compact.ml) uses a bit mask
to exclude impossible bucket hits and checks full keys on collisions.
Each claim is validated before publication. At EOF no request may
remain and all declaration requirements must have been met.
[The composition](SOUNDNESS.md#composition-of-the-typed-driver)
discharges every record handler.

## Three specializations

[HT_TYPED_MACHINE](proof/typed_assembly.ml#L148) specifies this [closed goal](proof/plain_fermat.ml).

```ocaml
!(n:num) (x:num) (y:num) (z:num).
  3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
  ==> ~(x EXP n + y EXP n = z EXP n)
```

It fixes eta, choice and infinity, together with all 26 required
declarations. The [independent specification](proof/fermat_goal.ml)
fixes 22 constant equations and the types `prod` and `num` for the
statement, plus `ONE_ONE` and `ONTO` for the axiom policy. This is
syntactic derivability in the [checked HOL theory](proof/plain_theory.ml).
[HT_FLT_CHECK_VALID](proof/fermat_model.ml) additionally proves the
formula true in every model of that history and its three axioms.
[HT_START_MODEL_MACHINE](proof/startup_model.ml) adds model existence
relative to a [universe](proof/universe.ml) with an infinite small domain.
Both [machine corollaries](SOUNDNESS.md#semantic-corollaries) passed
[fresh HOL Light replays](RESULTS.md#generalized-call-replay). The
universe assumption applies only to the semantic implication.

A further [arithmetic corollary](SOUNDNESS.md#fermat-in-host-arithmetic)
under that same assumption derives the displayed formula in HOL Light’s
own natural numbers. The proof uses the pinned subset
defining `num` and the recursive arithmetic definitions. The functional
proof passed a clean replay at `d93b6b0` and the machine corollaries
passed incremental checking at `f8785d8`.
[Replay status](STATUS.md) distinguishes it from the earlier model results.

[HT_PRIME_MACHINE and HT_JORDAN_MACHINE](SOUNDNESS.md#library-instances)
specialize the same theorem to ONE_OR_PRIME and JORDAN_SCHOENFLIES_S2
with the same axiom policy. These tasks specify exact formulas and
empty declaration requirement lists. Their conclusions concern the
definitions checked in those files. Conventional meanings for their
library symbols would require additional declaration checks.

## Trust boundary

The result relies on the HOL Light kernel and foundations, its OCaml
implementation and runtime, and the correspondence of the pinned
s2n-bignum x86 model with the processor. The caller must load the
identified code and task vectors, provide memory and the stack in the
specified layout, and keep the input accessible and immutable. The
adapter proposes a declaration manifest. The checker validates it.
The C launcher, register-saving wrapper, allocation, file selection,
printing, OS failure handling and hardware remain external. The
[trust table](SOUNDNESS.md#fermat-trust-boundary) details the contract.

The [instruction inventory](SOUNDNESS.md#which-x86-instructions-are-used)
lists 90 forms and explains the overlapping error return in the compact
interner. The separate `make test-cosim` target compares representative
instructions with native hardware using the pinned upstream simulator.
All [146 sampled cases](tests/cosim-results.txt) passed on this host.

The [GDB test](tests/entry.py) reads actual process memory at entry.
On pruned FLT, the startup test poisons 104 bytes at 13 destinations
before the first instruction, then checks the initialized state and 60
disjoint ranges. This tests a concrete launch. The machine theorem
applies to arbitrary inputs meeting its premises.

## Experiment

An untrusted converter joined [20 upstream segments](benchmark/segments-20.json)
by resolving references to earlier claims. Pruning retained the proof
of the requested target. The machine checker reads the resulting single
file from the beginning with no theorem imports. The wide checker
also accepted the [unpruned file](RESULTS.md#single-file-fermat-proof)
with 207,386,250 claims. A [separate HOL Light replay](RESULTS.md#independent-kernel-replay-of-the-pruned-file)
checked every pruned claim without imports and confirmed the same
closed goal and unchanged axioms.

[Five alternating pairs](benchmark/paired-base.json) used one logical CPU
(17) of an Intel Xeon Platinum 8173M. Each sample ran a fresh process
on the same warm 3,915,837,298-byte file. Time includes startup, input
access and exit. Proof jobs ran on other cores. C reads stdin and permits
supplied axioms. The x86 checker additionally enforces the goal,
axioms and declaration policy. All ten runs accepted.

| Program | Median wall s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C, 20261122 | 139.241 | 136.334–144.334 | 123.090 | 16.061 | 23,052,332 |
| `typed-start-base` | 129.222 | 127.612–129.728 | 114.720 | 14.227 | 22,041,684 |

The median within-pair wall-time ratio was 0.9302. The checker used
6.98% less time and finished first in all five pairs. The
[page measurements](benchmark/PAGES.md#neither-program-requests-huge-pages)
show zero anonymous huge pages in both processes at 65 seconds in each pair.

A [second five-pair series](benchmark/paired-snapshot.json) gave C
a [modified allocator](benchmark/reference-thp.py) that reserves the
vectors and input buffer. It retained C’s growth and clearing logic.
The [samples](benchmark/PAGES.md#c-vectors-and-input-snapshot-reserved)
at 65 seconds showed 99.7944–99.7952% huge-page coverage for C and
99.9979% for the compact checker. This addresses the coverage gap in
the [earlier comparison](RESULTS.md#page-advice-for-both-programs).

| Program | Median wall s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Modified C, reserved vectors and input | 115.279 | 114.556–121.342 | 107.514 | 7.439 | 23,073,356 |
| `typed-start` | 86.544 | 86.334–87.218 | 82.656 | 3.817 | 22,064,920 |

The median paired ratio was 0.7550, or 24.50% less time. The long
proof jobs were paused for the second series. Differences in background
load and allocation policy limit comparisons across the two series.

Both launchers use the same [26,621-byte image](RESULTS.md#linked-startup-trial)
with SHA-256 `c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc`.
The default `typed-start` uses `MADV_HUGEPAGE` on large allocations.
The [base launcher](RESULTS.md#no-page-advice-in-either-program) uses `calloc`.

## Reproduction

Use the [tested toolchain](README.md#reproduce) and [locked sources](README.md#source-lock).
Choose available CPUs and allow space for the [trace pipeline](README.md#fermat).
Proof replay runs separately from timed checking.

```bash
set -e
git clone https://github.com/JUrban/verified-holtrace.git
cd verified-holtrace
git checkout --detach d5b90f801de73a832db62dccb51110aee1be8ddd
make setup
make prove-compact
objcopy -O binary -j .ht_start build/typed-start build/extracted.bin
cmp build/extracted.bin build/typed-start.image
cmp build/typed-compact.bin build/typed-start.bin
sha256sum build/typed-start{,.image,.bin}
build/typed-start prime build/prime.50
make fermat > build/fermat.log 2>&1
CPU=18 make join-fermat
CPU=18 make prune-fermat
sha256sum build/fermat-pruned.50
taskset -c 17 python3 tests/entry.py --compact --startup build/typed-start build/fermat-pruned.50
taskset -c 17 build/typed-start fermat build/fermat-pruned.50
CPU=17 make bench-base
cmp build/typed-start.image build/typed-start-base.image
CPU=17 make bench-snapshot
```

Require successful commands, `TYPED_CHECKED` in the fresh proof log,
`ENTRY_CHECKED` for the launcher test, and `accepted fermat statement
with 26 declaration checks` for the checker. The [proof script](scripts/prove.sh)
rejects load failures and checks axioms, theorem closure and checker
bytes. For independent kernel replay run `make replay` followed by
`CPU=18 make replay-single`. The clean replays to date used the same
host. No checkpoint is required.

| Artifact | SHA-256 |
|---|---|
| Pruned input | `6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36` |
| Compact checker, 25,981 bytes | `00ffe3237e45d4c4f0cea8aede452fbc802f2d8cce07b6a82cbc3dd5c63d0fed` |
| `.ht_start` with 515 bytes of data and 125-byte prefix | `c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc` |
| ELF including launcher | `26212ad3d218c3e765f10617eaf27cd3d2093133f69bf5a6dda1966f0287db98` |
| C control with advice | `97dec35e3a5f6e6d41f7e48db13c1801a9f438859cb7b94f2593ed6a958dce94` |
