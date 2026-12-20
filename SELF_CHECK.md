# Rechecking the machine theorem

The target is [`HT_START_TASK_MACHINE`](proof/startup_machine.ml), the
generic call theorem for the [released checker](README.md#what-the-machine-code-theorem-says).
The [release proof](benchmark/machine-export.json) has been exported.
[Bernstein's C checker and the proved larger-stack x86 checker](benchmark/machine.json)
accepted the same pruned file with 14,081,016 claims.
[HOL Light](benchmark/machine-hol.json) and [Candle](benchmark/candle/machine.json)
also replayed it. The [Candle audit](benchmark/candle/machine-context.json)
recovered the same task from the returned kernel equations.
The [384 KiB checker](benchmark/machine-deep.json) has now accepted
[its own full proof](benchmark/machine-deep-export.json), which
[HOL Light](benchmark/machine-deep-hol.json) also replayed.

## Can I inspect the task without the certificate?

Yes. The [goal](benchmark/self/machine.goal) and [list of declarations](benchmark/self/machine.json)
were fixed while the full trace was still being written. The
[compressed task](benchmark/self/machine.task.zst) is part of the checkout.
With the [checker build tools](README.md#try-it-yourself), Python 3.11 or
later and `zstd`, run

```sh
make -s audit-machine-task
```

The [decoder](scripts/audit-machine.py) reads the actual 16-bit words
back into typed terms. It checks the goal, the three axiom vectors,
each recorded term digest, and the dependencies it finds in every
term and type. It evaluates the byte lists named in the entry
conditions and compares them with the freshly linked `.ht_start`.
The [expected output](benchmark/self/image.txt) covers all 26,621 bytes.
This is a test of the task data. The independent HOL Light run also
checks the bytes against the proof using `ht_check_start`.

The 37 direct dependencies of the statement and axioms pull in
**1,814 declarations** out of 3,959 recorded updates. They consist of
1,763 constant equations and 51 subset laws. The manifest assigns
274 to HOL Light, 997 to s2n-bignum and 543 to this development.
It records the source path and direct dependencies of each pin.
The following entries are useful starting points.

| Pin numbers | Definitions | Source |
|---|---|---|
| 225, 226 | `read`, `write` | [HOL Light components](https://github.com/jrh13/hol-light/blob/18bf208633d206f69a63d7691630ed5ade0626fb/Library/components.ml) |
| 279, 280 | `eventually`, `hoare` | [s2n-bignum relations](https://github.com/awslabs/s2n-bignum/blob/662afc22c16f59e8c75d58b126958dc07be496a3/common/relational.ml) |
| 948, 1225 | `decode`, `x86` | [Decoder](https://github.com/awslabs/s2n-bignum/blob/662afc22c16f59e8c75d58b126958dc07be496a3/x86/proofs/decode.ml) and [step relation](https://github.com/awslabs/s2n-bignum/blob/662afc22c16f59e8c75d58b126958dc07be496a3/x86/proofs/x86.ml) |
| 1477, 1661 | `ht_ten_tail`, `ht_typed_program` | [Inference rules](proof/type_guard.ml) and [program](proof/typed_program.ml) |
| 1690, 1717, 1718 | `ht_translate`, `ht_task_check`, `ht_task_result` | [Translation](proof/plain_context.ml) and [task](proof/typed_requirements.ml) |
| 1797, 1798 | `ht_start_data`, `ht_startup_mc` | [Tables](proof/startup_data.ml) and [starter](proof/startup_code.ml) |
| 1813, 1814 | `ht_start_entry`, `ht_start_layout` | [Entry](proof/startup_entry.ml) and [call theorem](proof/startup_machine.ml) |

To see the typed kernel syntax of the step relation, run
`python3 scripts/audit-machine.py build/self/machine --dump c:x86`.
The file `machine.goal` uses this same length-prefixed syntax.
The published [digests](benchmark/self/task.sha256) identify the
compressed vectors, goal and manifest.

## Which image can check the proof?

The released image needs to describe a byte list longer than its own
definition checker can traverse. The full release proof reaches
pin 1,351 (`ht_dispatch_mc`). [The definition check](src/seal.S) visits
the argument of each application first, saving work for the function.
At the rejection branch [GDB](benchmark/machine-limit.json) showed `R14 = 3072`, the maximum pending
task count in this build. The [proved larger-stack build](scripts/deep.py)
has space for 24,576 and passed this point. It also checked the earlier
[complete framer export](RESULTS.md#rechecking-the-scalar-framer-proof).

The two tasks have the **same goal**, down to every binder name.
Compare the [release](benchmark/self/machine.json) and
[larger-stack](benchmark/self/deep/machine.json) manifests. They differ
in 38 definitions, starting at pin 1,373 (`ht_target_mc`).
They fix different byte strings and memory preconditions. [Swapping the proofs](benchmark/machine-cross.json)
makes both checks fail with 442 required pins remaining. Run `make -s audit-machine-deep-task`
to [compare the second task against its image](benchmark/self/deep/image.txt).
Both tasks were published before the respective exports finished.

Use separate checkouts for the two producer runs below. For the 384 KiB
build, prefix both commands with `MACHINE_DEEP=1`. The 48 KiB build
is the default.

## How are the proof and the statement separated?

Start after [setup](README.md#reproduce) in a fresh checkout. The two
commands run separate HOL Light processes, each from the beginning of
the library. Choose available CPUs. No checkpoint is used. Each command
creates a private [combined build](scripts/wide.py) with the same
specializations as `make prove-checker`. The entry file contains the
original source through the generic theorem plus the linked byte audit.
It omits later corollaries so the last claim is the generic call.

```sh
CPU=18 make machine-signature
CPU=19 make export-machine
```

* The [declaration recorder](scripts/machine-record.ml) observes successful
  definitions in a non-exporting HOL Light session. It records kernel
  results in order, compares them with `definitions()` and `types()`, and
  emits the goal and axioms in the same typed syntax used to compare
  [Candle exports](benchmark/candle/identity.ml). Its input is the proof
  development. It never reads a HOLTrace certificate.
* The [trace run](scripts/machine-proof.sh) uses the HOLTrace producer
  with [buffered output](scripts/buffer-export.py). It returns the
  original HOL objects to the proof scripts. Applications and abstractions
  use tagged pairs of earlier term IDs. A theorem key consists of all
  hypothesis IDs in order followed by the conclusion ID. The
  [large tables](scripts/machine-index.c) keep integer keys outside the
  OCaml heap and compare every element before returning a hit. They
  retain no OCaml pointers. The producer is untrusted.
* The two sessions both check the closed conclusion, run `check_axioms()`
  and compare the linked instructions and tables with the proof. The
  [runner](scripts/machine-proof.sh) checks the source locks for
  [HOL Light](https://github.com/jrh13/hol-light/tree/18bf208633d206f69a63d7691630ed5ade0626fb)
  and [s2n-bignum](https://github.com/awslabs/s2n-bignum/tree/662afc22c16f59e8c75d58b126958dc07be496a3),
  compares `fusion.ml` and requires the corresponding image digest.

## What exactly is pinned?

[The task generator](scripts/machine_task.py) starts at the goal and
all three axioms. It follows constants in each term and type operators
in every leaf type, including those of bound variables. A definition
adds its equation. A subset type or either conversion function adds
the second bijection law, which contains both conversions, their types
and the defining predicate. It follows those dependencies back to the
primitive signature. The task includes required declarations in
introduction order. The three axiom vectors must agree exactly with
[the existing HOL-generated vectors](tests/typed.tokens).

The [task theorem](proof/typed_requirements.ml) identifies a type operator
by number, parameters, conversions and predicate. Apart from `prod`
and `num` it leaves the display name unconstrained. The generator
uses the [introduction order](proof/full_parse.ml) in the independent
session. The [pruner](scripts/machine_prune.py) preserves that order
by temporarily naming both laws of **every** introduced type. It also
keeps the claims for all required constant definitions and the three
axioms. The temporary names are removed before checking.

`build/self/machine.json` lists direct dependencies, source files and
digests. The `proof/` paths refer to the combined build. In particular
`proof/self_entry.ml` comes from `proof/startup_machine.ml`.
`build/outer-proof/` contains [generated specializations](scripts/export-modules.py).
`build/self/machine.goal` is the typed goal for comparison with kernel
exports. `build/self/machine.task` begins with `HTTASK01` and a 64-bit
pin count, then the goal vector and the pin vectors. Each has a 64-bit
word count followed by 16-bit words, all little-endian.

The [machine comparator](proof/expect_tokens.ml) uses exact binder
names here. An alpha-renamed presentation may be rejected. The generic
task accepts a variable-length list. The [launcher](src/typed_launch.c)
reserves 8,192 name rows and 128 operator slots. A constant uses one
row and a subset uses two. The generated adapter compares the entire
linked `.ht_start` with the requested checker image. An independent
[entry test](tests/entry.py) can compare every loaded vector and
check memory separation.

The recorder, conversion to vectors, choice of source revisions and
launcher remain part of identifying the intended task. Agreement of
several kernels gives evidence about their implementations. It does
not prove consistency or discharge the underlying model assumptions.

## Why did Candle need extra proof steps?

One section uses highly shared Boolean terms. If every occurrence
were expanded as a tree, the largest claim would have about
`9.86 × 10²¹` term nodes. Direct replay slowed to a crawl there.
The [scan](benchmark/candle/plan.cpp) counts nodes by addition along
the two edges of every application and abstraction. It also identifies
682 shared Boolean expressions and checks how they are used.
No proof containing an abbreviation serves as the template for an
instantiation. Only two results leave the section.

The [reader](benchmark/candle/dag.ml) introduces a fresh variable `v`
for a Boolean expression `b`. Using the hypothesis `b = v`, congruence
and equality modus ponens, it proves the abbreviated conclusion. Inside
the section it compares the claims in that syntax, accounting separately
for the temporary equations. At each exit the reader substitutes `b` for
`v`, working backwards. The equation becomes `b = b`, proved by
reflexivity. Deduction antisymmetry and equality modus ponens discharge
it. Both original exit claims must match with empty hypothesis lists.
This changes Candle’s derivation in the middle. It changes no input
bytes and introduces no new axioms or constants.

The replay also encountered a separate cost at the end. With a 24 GiB
heap, Candle reached the exact theorem, then failed while pretty-printing
the whole context. The compact recorder streams the kernel results
during the proof and avoids that final allocation.

The [recorded run](benchmark/candle/machine.json) took 427.05 s including
startup and recording, with a peak of 25,187,580 KiB. Of 14,081,016
claims, 122,256 referred to abbreviated terms. The [audit](benchmark/candle/check_compact.py)
recovered all 1,814 required declarations from 3,292 constant equations
and 59 subset laws and checked every task vector. The post-run audit and
plan generation are outside the timing.

## What passed the framer pilot?

The [original framer experiment](RESULTS.md#rechecking-the-scalar-framer-proof)
left declarations to the trace. To test the full protocol on a smaller
theorem we took the same export, chose the goal and definitions from a
second HOL Light process and pruned again. The new file ends in
`HT_FRAME_SUBROUTINE`. It has **1,729,755 claims in 51,256,916 bytes**.
The [task](benchmark/pinned-frame.json) fixes 1,181 constant equations
and 38 subset laws. Of these 1,219 declarations, 212 come from HOL Light,
1,000 from s2n-bignum and seven from this repository.

| Check on that file | What was compared |
|---|---|
| [Bernstein's C checker](benchmark/pinned-frame.json) | Accepted the trace from the beginning. C does not enforce the independent task. |
| [Released x86 section](benchmark/pinned-frame.json) | Accepted the exact task with all 1,219 declaration checks. The deepest abstraction body has depth 545. The ordinary traversal stack suffices. |
| [HOL Light](benchmark/pinned-frame-hol.json) | The upstream restore worker checked every claim, matched all three axioms with the library and returned the exact closed goal. |
| [Candle](benchmark/candle/pinned-frame.json) | Matched every claim up to alpha and hypothesis sets. The [printed statement and axioms](benchmark/candle/framer.sexp) are byte-identical to the previous experiment. The [printed definitions](benchmark/candle/pinned-frame-context.json) match all 1,219 pins in order. |

The [entry audit](tests/entry.py) checked 1,516 manifest rows and 1,253
disjoint regions. [Three controls](tests/machine_task.py) keep the
certificate and `.ht_start` fixed and alter one task vector in a private
copy of the launcher. Substituting `RSP` for `RIP` in `x86` failed with
ten pins left. Changing a numeral in `ht_frame_mc` failed with one left.
Changing `RAX` to `RBX` in the goal failed after all pins had matched.

### How do the independent replays work?

The [HOL Light wrapper](scripts/machine_replay.ml) rejects imports, allows
new definitions, disables new axioms and checks the result against the
independently recorded typed syntax. `hol` uses the original restore
worker. [`shared`](benchmark/pinned-frame-compare.json) changes one
[reader assertion](scripts/machine-replay.sh) to compare the two entire
sequents with `Stdlib.compare x y = 0`. OCaml can then skip physically
shared subtrees. HOL Light uses the same method in
[`equals_thm`](https://github.com/jrh13/hol-light/blob/18bf208633d206f69a63d7691630ed5ade0626fb/fusion.ml#L671-L679).
Both programs use the same unmodified kernel. In single runs of this
pilot, full-process times were 777.39 s (`hol`) and 27.51 s (`shared`).
Changing the first `t!` claim to `t@` tripped the assertion in the
shared reader.

The [Candle reader](benchmark/candle/reader.ml) checks inference results
as they are made. A separate [audit of the printed context](benchmark/candle/check_machine.py)
compares the printed sequent and axiom records, checks the witness
and equation in each one-constant `ConstSpec`, and reconstructs the
second bijection law from each `TypeDefn` predicate and its conversions.
It compares the resulting typed digests with HOL Light's manifest.
Candle buffers the context and the REPL separately on the same stream.
The audit removes one exact REPL trailer, which can occur inside the last
printed definition. The [experimental Candle build](benchmark/candle/README.md)
uses local FFI changes. The reader and the comparison scripts are unverified.

### How can I repeat the pilot?

Run from the root after `make setup`. Choose available CPUs. The
`check` step includes the GDB entry audit and the three rejection tests.
The two native replays require GNU time, OCaml's native compiler and
GNU Make 4.3 or later. [Candle setup](benchmark/candle/README.md#reproduce)
is separate.

```sh
make checker
CPU=18 IDENTITY=1 make export-frame
CPU=23 make frame-signature
make prune-pinned-frame
CPU=20 scripts/replay-machine.sh pinned-frame check
CPU=21 scripts/replay-machine.sh pinned-frame shared
CPU=21 scripts/replay-machine.sh pinned-frame hol
make candle-setup
CPU=22 scripts/replay-machine.sh pinned-frame candle
cmp build/candle-pinned-frame.sexp benchmark/candle/framer.sexp
```
