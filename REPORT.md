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

[Clean HOL Light replays](RESULTS.md#semantic-proof-replay) verified
the generic call and its three specializations. The [linked entry](proof/startup_machine.ml)
includes a 125-byte initializer. On one core, the [locality build](RESULTS.md#inline-locality-build)
checked 109,639,392 claims in a pruned proof of Fermat’s Last Theorem
in **88.41 seconds median**. Bernstein’s unmodified C checker took
**136.00 seconds**. Neither requested huge pages. The verified checker
finished first in all five pairs.

With huge pages and a modified C allocator the same verified image took
**74.13 seconds** against **122.05 seconds** for C. Both programs had
over 99.72% anonymous huge-page coverage at the sample point in each pair.
The [measurements](#experiment) separate the two memory policies.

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
The [locality variant](proof/term_hash.ml)
groups buckets by the larger child ID. It also appends some binder-free
projections directly. Each claim is validated before publication. At EOF no request may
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
proof passed a clean replay at `d93b6b0`. [Four clean machine replays](RESULTS.md#semantic-proof-replay)
passed at `f8785d8`, including the linked compact and locality images.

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

The [instruction inventory](tests/forms-near.md) lists 93 forms.
The [overlapping error return](SOUNDNESS.md#which-x86-instructions-are-used)
in the compact interner reuses three bytes of an immediate operand.
The proof checks both decodings. `make test-near-cosim` compares
representative instructions with native hardware using the pinned
upstream simulator. All [149 sampled cases](tests/cosim-near-results.txt)
passed on this host. This finite test leaves the x86 model trusted.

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

[Five alternating pairs](benchmark/paired-near-base.json) used one
logical CPU (17) of an Intel Xeon Platinum 8173M. Each sample ran a
fresh process on the same warm 3,915,837,298-byte file. Time includes
startup, input access and exit. Proof jobs ran on other cores. C reads
stdin and permits supplied axioms. The x86 checker additionally enforces
the goal, axioms and declaration policy. All ten runs accepted.

| Program | Median wall s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C, 20261122 | 136.002 | 135.585–136.368 | 119.092 | 16.717 | 23,052,332 |
| `typed-near-base` | 88.415 | 87.212–88.721 | 74.683 | 13.391 | 21,641,172 |

The median within-pair wall-time ratio was 0.64946, or 35.05% less time.
The [45-second samples](benchmark/PAGES.md#locality-without-page-advice)
showed zero anonymous huge pages in both processes in each pair.

A [second five-pair series](benchmark/paired-near-snapshot.json) used a
[modified C allocator](benchmark/reference-thp.py) that reserves vectors
and an input buffer. It retained C’s growth and clearing logic. The
[samples at 45 seconds](benchmark/PAGES.md#locality-against-the-reserved-c-snapshot)
showed 99.7291–99.7309% huge-page coverage for C and 99.9973% for the
locality checker. This addresses the coverage gap in the [earlier
comparison](RESULTS.md#page-advice-for-both-programs).

| Program | Median wall s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Modified C, reserved vectors and input | 122.051 | 121.269–126.030 | 116.120 | 5.794 | 23,073,628 |
| `typed-near-start` | 74.129 | 73.591–74.773 | 70.208 | 3.815 | 22,064,920 |

The median paired ratio was 0.6068. Background proof load and allocation
policy limit comparisons across the two series. Both launchers use the
same [26,621-byte image](RESULTS.md#inline-locality-build).
`typed-near-start` uses `MADV_HUGEPAGE` on large allocations.
`typed-near-base` uses `calloc`.

## Reproduction

Use the [tested toolchain](README.md#reproduce) and [locked sources](README.md#source-lock).
Choose available CPUs and allow space for the [trace pipeline](README.md#fermat).
Proof replay runs separately from timed checking.

```bash
set -e
git clone https://github.com/JUrban/verified-holtrace.git
cd verified-holtrace
git checkout --detach 1c3b0542162a2dada41cd32a97fecebb193c3f26
make setup
make prove-near
objcopy -O binary -j .ht_start build/typed-near-start build/extracted.bin
cmp build/extracted.bin build/typed-near-start.image
cmp build/typed-near-base.bin build/typed-near-start.bin
sha256sum build/typed-near-{base,start}{,.image,.bin}
build/typed-near-start prime build/prime.50
make fermat > build/fermat.log 2>&1
CPU=18 make join-fermat
CPU=18 make prune-fermat
sha256sum build/fermat-pruned.50
CPU=17 make test-near-base test-near-start
taskset -c 17 build/typed-near-base fermat build/fermat-pruned.50
CPU=17 make bench-near-base
cmp build/typed-near-start.image build/typed-near-base.image
CPU=17 make bench-near-snapshot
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
| Locality checker, 25,981 bytes | `138b1cb55a8f2017bc06746156deaa76e77794c29fbb92f671419de3b3c41e68` |
| `.ht_start` with 515 bytes of data and 125-byte prefix | `2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8` |
| `typed-near-base` ELF | `1c438f360b7ec93b33b9ef22c47d894c1ccdb8417d9218134d00c7f26ff643c3` |
| `typed-near-start` ELF | `8cb9395c10053ad327db55768b36ab4535d4aea79375815c8e3726f6e099bc90` |
| Unmodified C, allocated image without build ID | `e96ed5f01adbe5edd791340e8ee3d161664484ccdaa49ea58775b64bb8850877` |
| Modified C, allocated image without build ID | `9d16235f8d5d7f03758a4361c9981711e1a774644376c0a5866d7d6d283f595c` |
