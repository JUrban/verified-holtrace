# A verified x86-64 HOLTrace checker and a single-core check of Fermat’s Last Theorem

This report connects the statement proved about the checker to the
programs and files we measured. For a worked example and a guided
reading of the theorem, see [How it works](HOW_IT_WORKS.md).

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

[Clean HOL Light replays](RESULTS.md#combined-checker) verified
the generic call and its three specializations. The [linked entry](proof/startup_machine.ml)
includes a 125-byte initializer. On one core, the [combined checker](RESULTS.md#combined-checker)
checked 109,639,392 claims in a pruned proof of Fermat’s Last Theorem
in **72.89 seconds median**. Bernstein’s unmodified C checker took
**136.87 seconds**. Neither requested huge pages. The verified checker
finished first in all five pairs.

With huge pages and a modified C allocator the same verified image took
**58.75 seconds** against **127.92 seconds** for C. Both programs had
over 99.73% anonymous huge-page coverage at the sample point in each pair.
The [measurements](#experiment) separate the two memory policies.

[Reproving cyclotomic norm identities](#where-the-shortened-proof-spends-its-claims)
after seven reductions brought the proof down to **63,586,720 claims**.
On this file the release took 45.27 s and 42.58 s in
[two pairs without page advice](CHALLENGE.md#measurements).
[Sharing and merging learned proofs](CHALLENGE.md#merging-the-learned-proofs)
then gave **52,629,113 claims**. [Sparse placement](CHALLENGE.md#variable-placement)
reduced binder visits by 29.4% at that claim count. In [paired runs
against C](RESULTS.md#published-fermat-certificate) on this certificate,
the release took **29.89 s median** with huge pages and **37.47 s**
without page advice. A separate [comparison with the norm proof](CHALLENGE.md#the-30-second-run)
found that shortening and placement together saved about 12% under
each memory policy.
[Other experiments](#later-experiments-on-the-same-flt-task) cover a
second proved image and term placement on earlier proofs.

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
The [bucket function](proof/term_hash.ml) groups compound terms by
the larger child ID. Some binder-free projections can be appended
directly. The [record reader](proof/quartet.ml) checks printability
and locates the terminating line feed in groups of up to four bytes.
The [build script](scripts/wide.py) composes this with direct dispatch,
a shared operand decoder and a bit mask for the active table size. Each claim is
validated before publication. At EOF no request may remain and all
declaration requirements must have been met.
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
[Two constructions](SOUNDNESS.md#what-can-be-constructed-inside-hol-light)
give a universe with finite small sets unconditionally and one with an
infinite small set under the bounds proposed in HOL Light’s `Model/`.

A further [arithmetic corollary](SOUNDNESS.md#fermat-in-host-arithmetic)
under that same assumption derives the displayed formula in HOL Light’s
own natural numbers. The proof uses the pinned subset
defining `num` and the recursive arithmetic definitions. The functional
proof passed a clean replay at `d93b6b0`. [Four clean machine replays](RESULTS.md#semantic-proof-replay)
passed at `f8785d8`, including the linked compact and locality images.
The [timed image](RESULTS.md#combined-checker) passed the same
arithmetic proof at `fdb9d4a` and again in a clean public clone
at `7f2319f`. Its executable was reproduced byte for byte.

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
adapter uses [SSE2](src/hint_scan.h) to propose a declaration manifest.
The checker validates it.
The C launcher, register-saving wrapper, allocation, file selection,
printing, OS failure handling and hardware remain external. The
[trust table](SOUNDNESS.md#fermat-trust-boundary) details the contract.

The [instruction inventory](tests/forms-checker.md) lists 101 forms.
The [overlapping error return](SOUNDNESS.md#which-x86-instructions-are-used)
in the compact interner reuses three bytes of an immediate operand.
The proof checks both decodings. `make test-checker-cosim` compares
representative instructions with native hardware using the pinned
upstream simulator. All [158 sampled cases](tests/cosim-checker-results.txt)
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

[Five alternating pairs](benchmark/paired-checker-base.json) used one
logical CPU (17) of an Intel Xeon Platinum 8173M. Each sample ran a
fresh process on the same warm 3,915,837,298-byte file. Time includes
startup, input access and exit. Proof jobs ran on other cores,
as did a trace rewrite during part of the first series. C reads
stdin and permits supplied axioms. The x86 checker additionally enforces
the goal, axioms and declaration policy. All ten runs accepted.

| Program | Median wall s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C, 20261122 | 136.872 | 136.197–137.731 | 121.018 | 16.191 | 23,052,332 |
| `verified-holtrace` | 72.892 | 72.759–73.644 | 59.407 | 13.017 | 21,136,696 |

The median within-pair wall-time ratio was 0.53422, or 46.58% less time.
The [45-second samples](benchmark/PAGES.md#combined-checker-against-unmodified-c)
showed zero anonymous huge pages in both processes in each pair.

A [second five-pair series](benchmark/paired-checker-snapshot.json) used a
[modified C allocator](benchmark/reference-thp.py) that reserves vectors
and an input buffer. It retained C’s growth and clearing logic. The
[samples at 45 seconds](benchmark/PAGES.md#combined-checker-against-the-reserved-c-snapshot)
showed 99.7309% huge-page coverage for C and 99.9978–99.9979% for
the x86 checker. This addresses the coverage gap in the [earlier
comparison](RESULTS.md#page-advice-for-both-programs).

| Program | Median wall s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Modified C, reserved vectors and input | 127.915 | 127.164–129.399 | 115.988 | 12.412 | 23,071,960 |
| `verified-holtrace --huge-pages` | 58.751 | 58.437–59.293 | 54.926 | 3.786 | 21,958,396 |

The median paired ratio was 0.45954. Background proof load and allocation
policy limit comparisons across the two series. Both checker runs use
the same [26,621-byte image](RESULTS.md#combined-checker) and linked
executable. The launcher in these measurements used `calloc` by default.
With `--huge-pages` it used `mmap` and requested `MADV_HUGEPAGE` for
allocations of at least 128 MiB. The [current launcher](SOUNDNESS.md#sparse-tables-and-page-advice)
uses sparse mappings for large tables in both modes.

## Reproduction

Use the [tested toolchain](REPRODUCE.md#build-and-prove-the-checker) and [locked sources](REPRODUCE.md#source-lock).
Choose available CPUs and allow space for the [trace pipeline](REPRODUCE.md#fermat).
Proof replay runs separately from timed checking.

```bash
set -e
git clone https://github.com/JUrban/verified-holtrace.git
cd verified-holtrace
git checkout --detach 7f2319f4a6b1905a90886a660bea03fde4095031
make setup
make prove-checker
objcopy -O binary -j .ht_start build/verified-holtrace build/extracted.bin
cmp build/extracted.bin build/verified-holtrace.image
sha256sum build/verified-holtrace{,.image,.bin}
build/verified-holtrace prime build/prime.50
make fermat > build/fermat.log 2>&1
CPU=18 make join-fermat
CPU=18 make prune-fermat
sha256sum build/fermat-pruned.50
CPU=17 make test-checker-entry
taskset -c 17 build/verified-holtrace fermat build/fermat-pruned.50
CPU=17 make bench-checker-base bench-checker-snapshot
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
| Checker, 25,981 bytes | `6a9c2e2c37cd5b4687d454455f23d3763d51bbce56adde27c9f924eab3ec7522` |
| `.ht_start` with 515 bytes of data and 125-byte prefix | `a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f` |
| `verified-holtrace` ELF | `b5c89f4575d6113d861264a63c9da70c96c9cf40976234dc8cbcf56d2f458c79` |
| Unmodified C, allocated image without build ID | `e96ed5f01adbe5edd791340e8ee3d161664484ccdaa49ea58775b64bb8850877` |
| Modified C, allocated image without build ID | `9d16235f8d5d7f03758a4361c9981711e1a774644376c0a5866d7d6d283f595c` |

## Later experiments on the same FLT task

The original experiment above fixes the input and implementation.
Subsequent experiments change two things independently.

**Shorter derivations.** The [four-colour compression paper](https://github.com/JUrban/Micromath/blob/four-color/prover/four-color/paper/four-color-compression.tex#L371-L390)
motivated an experiment with sharing and tracing dependencies again.
The original FLT proof already shares all exact type and named term
declarations. It contains 8,825,409 repeated sequents up to alpha
conversion and hypothesis sets. A safe place to start is to reuse
earlier proofs when the consumer can still produce its exact claimed
output. Replacing a proof with a stronger one can eliminate unnecessary
hypotheses. Further passes find instances of earlier theorems and
replace derivations with simultaneous substitutions. Each pass emits
ordinary HOLTrace 1. The producer and pruner have no logical authority.

[Seven reductions](benchmark/REDUCTIONS.md) brought 109,639,392
claims down to 80,136,980. Named terms fell from 212,606,319 to
175,656,492 and file size from 3,915,837,298 to 3,072,656,638 bytes.
Each file passed both C and the released checker. Claim counts alone
are poor predictors of checking time. The first reduction saved
9.61% of claims and showed no clear improvement on x86. At 89,833,265
claims, the [balanced comparison](RESULTS.md#matched-runs-on-shorter-native-proofs)
found a 10.0% reduction for x86 and 11.8% for unmodified C. At
86,840,379 claims, the reductions were 13.16% and 14.20% respectively.
The ratio of x86 to C time was about 0.54 both before and after the
rewrite.

**Where further compression might help.** Of 29,022,070 application
and abstraction congruence claims on the original proof,
[14,879,566 have one use within that family](RESULTS.md#congruence-and-beta-chains).
The analogous count for direct term instances of primitive beta is
555,891. The congruence intermediates alone account for 25,211,709
otherwise unnecessary term declarations. Omitting their explicit
sequents would require the checker to compute the results. The
[experimental format](RESULTS.md#implicit-claims-experiment) has
a reference-level proof. All machine-code results here use explicit
native claims.

**Fused application handler.** [A separate clean replay](RESULTS.md#clean-fused-proof)
covers the 26,621-byte image with SHA-256
`9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f`.
It checks three references, application typing and publication in one
handler. The [six-pair comparison](RESULTS.md#fusing-the-application-handler)
with the released image used the same original proof. The fused
implementation used 2.7% less user CPU time by median paired ratio.
Variation in page allocation increased the apparent wall-time gain.
[Repeating that comparison without page advice](RESULTS.md#comparing-the-two-x86-images-without-page-advice)
gave 71.41 s for the released checker and 71.53 s for the fused one.
The median paired user-time ratio was 1.0004. We keep the released
checker as the default.

[Five pairs without page advice](RESULTS.md#fused-application-without-page-advice)
on the same original proof measured 70.60 s median for the fused image
and 134.04 s for unmodified C. The median paired ratio was 0.530.
All ten 45 s samples showed zero huge-page coverage. These runs
used CPU 11. The other fused comparisons used CPU 17.

[Five further alternating pairs](RESULTS.md#fused-application-on-the-atomic-proof)
measured the fused image and modified C on the 81,168,680-claim
proof. The medians were 49.07 s and 100.88 s. Both requested huge
pages. The first C sample had only 91.35% coverage. This experiment
excludes proof production. It is separate from the size result on
the 80,136,980-claim certificate.

**Term placement.** Variables and defined constants can collide in a
32-bit approximation of free variables. Separating their bit positions
with unused term declarations made the file 0.28% larger. In
[six pairs](RESULTS.md#partitioned-atomic-proof), the same fused
image took 48.76 s median on the atomic proof and 44.68 s on the
reordered one. The number of claims stayed fixed. The median paired
reduction was 6.88% in elapsed time and 7.42% in user CPU time.
The 44.68 s figure measures checking the existing certificate.
[Profiling](RESULTS.md#why-term-placement-helps) found 34.90% fewer
projection dictionary entries and 29.29% fewer visits while closing
binders.

A [direct comparison on this same file](RESULTS.md#same-partitioned-proof-against-c)
gave 45.92 s median for the fused checker and 100.35 s for the
preallocated C control. Both requested huge pages and reached at
least 99.6% anonymous coverage in each 30 s sample. We kept all
five pairs, including two C runs and one x86 run that spent over 15 s
in the kernel.

To reproduce the later experiments, check out `848d2eb` with the same
locked dependencies after preparing `build/fermat-pruned.50`. Each
reduction branch checks its final file with both C and the released
checker even when resuming from a previous run.

```sh
CPU=18 make test-reduce test-fused-checker
CPU=12 THROUGH=data make reduce-fermat
make prove-fused
CPU=11 make bench-fused-base bench-fused-no-hints
CPU=17 make bench-fused-full bench-fused-atoms
CPU=14 THROUGH=atoms-partitioned make reduce-fermat
CPU=17 make bench-partition-atoms bench-fused-partition
```

## Where the shortened proof spends its claims

[Source attribution](benchmark/PRODUCER.md) followed theorem slots
through joining, pruning and rewriting. Two consecutive HOL Light
phrase markers put between 18,435,114 and 18,444,135 surviving
claims in `CYCLOTOMIC_FIELD_PID_13`, about 22.7% of the 81,168,680
claims after atomic substitution. The interval accounts for rounding
in the export log. The proof uses Galois transitivity to cover all
prime ideals above each of 62 distinct rational primes. It needs one
norm certificate per prime. The [proof-shortening challenge](CHALLENGE.md)
measures alternative proofs of these identities by rechecking FLT
in full. The fraction of claims is not an estimate of elapsed time.

[Reproving these norms](CHALLENGE.md#reproving-the-cyclotomic-norms)
keeps the original witnesses. It uses the cyclotomic equation to
reduce powers modulo 13 between multiplications. Whole-proof checking
confirmed a reduction from 80,136,980 to **63,586,720 claims**.
Even charging the entire new library to `CYCLOTOMIC_FIELD_PID_13`
puts it at [2.97–2.99% of the norm proof](CHALLENGE.md#where-the-remaining-claims-come-from).
The [rule profile](benchmark/PRODUCER.md#what-remains-after-the-norm-replacement)
shows that half of the surviving claims attributed to original source
files come from the 219 largest contributors.
