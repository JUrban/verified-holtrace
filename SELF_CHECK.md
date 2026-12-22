# Can the checker check its own proof?

**Yes, using the proved build with a larger traversal stack.** Its
26,621-byte `.ht_start` section checked the complete proof about those
same bytes. It also checked the proof for the recommended Fermat checker.
Each proof starts from scratch. No theorem is imported.
[Bernstein's C checker, HOL Light and Candle](#what-did-the-other-kernels-check)
also checked each file. Candle used extra kernel steps on one shared expression.

The theorem in both files is [`HT_START_TASK_MACHINE`](proof/startup_machine.ml).
Given the entry conditions, the specified machine code returns on any
input. If it returns 1, the requested statement follows from the permitted
axioms in a checked theory containing the required declarations.
[The proof](README.md#what-the-machine-code-theorem-says) is generic.
The input here is a proof about a checker. [Times and memory](RESULTS.md#rechecking-the-complete-machine-proofs)
cover both source runs and all four checks for each file.
[Read the addendum (PDF)](paper/checker-proof.pdf) ·
[Appendix C of the extended paper (PDF)](paper/itp/extended/paper.pdf) ·
[LaTeX and audit](paper/README.md#can-the-checker-check-its-own-proof)

## How can I repeat it?

On x86-64 Linux, use the [quickstart tools](README.md#try-it-yourself)
with Python 3.11 or later. No HOL Light installation is needed.
Allow 6 GiB of available RAM, 4 GB of free disk and at least 64 GiB
of **virtual address space**. In a clone of this repository, run

```sh
make self-check
```

This [builds and links](scripts/self-check.sh) the larger-stack checker,
downloads both files from the [release](https://github.com/JUrban/verified-holtrace/releases/tag/self-check-v1),
checks [SHA-256](benchmark/self/SHA256SUMS) before and after decompression
on download and checks the executing section against its proved digest.
A cached uncompressed file is checked directly.
Expect `accepted machine statement with 1814 declaration checks` twice.
For one file use `make self-check-release` or `make self-check-deep`.
[Source notices](benchmark/self/NOTICES.txt) accompany both certificates.

| File in the release | What the proof is about | What runs it |
|---|---|---|
| `machine-pruned.50.zst` | [Recommended 48 KiB checker](benchmark/self/image.txt) | 384 KiB checker |
| `machine-deep-pruned.50.zst` | [384 KiB checker](benchmark/self/deep/image.txt) | Same 384 KiB checker |

The sizes refer to reserved traversal space. The launcher, task data
and command-line arguments are outside the proved section. Each link
checks the entire section. The two SHA-256 values are

```text
a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f  release
f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99  larger stack
```

## Can one executable check both Fermat and its own proof?

Yes. After `make self-check-deep` and the [Fermat download](README.md#try-it-yourself),
use the same executable for both tasks. Allow the larger Fermat memory budget.

```sh
build/self-deep/check-machine machine build/self-deep/machine-pruned.50
build/self-deep/check-machine --huge-pages fermat build/fermat-sparse.50
```

It checked [its own proof in 16.44 s and Fermat in 30.65 s](RESULTS.md#one-executable-for-both-proofs).
The first time is one run with default pages. The second is the median
of four runs requesting huge pages. The recommended Fermat build took
30.59 s in the same pairs.

## Why does the launcher reserve so much memory?

The launcher sizes its tables from the file length. Most slots stay
empty. Each proof used about [2.9 GiB of resident memory](RESULTS.md#rechecking-the-complete-machine-proofs)
despite a virtual size of about 59 GiB. On a small machine the original
launcher could fail with `Error 111` before the checker started.

Use the current branch with the published files. The [launcher](src/typed_launch.c)
now asks Linux for sparse, zero-filled mappings with `MAP_NORESERVE`.
[In two 7 GiB Linux guests](benchmark/self/small-memory.txt) with no swap
and the default overcommit policy, the original launcher exited 111 on
both proofs. The new one accepted both without a system setting change.

If a mapping fails, stderr gives the requested byte count and OS error.
Check `ulimit -v`. Linux [ignores the flag under strict overcommit](https://docs.kernel.org/mm/overcommit-accounting.html)
(mode 2). The pages actually used still need backing memory. [Running
out of memory](https://man7.org/linux/man-pages/man2/mmap.2.html)
can terminate the process. Only a successful exit with the expected
acceptance message counts.

## What did the other kernels check?

* **C** checked every inference on both the raw and pruned files. Its
  verdict does not enforce the independent statement or axiom policy.
* **HOL Light** replayed all claims in each pruned file with the
  [shared reader](#how-do-the-independent-replays-work) and the original
  kernel. It matched the exact closed goal and the three library axioms,
  with new axioms and imports disabled. The two fresh source runs per
  build are separate from this replay.
* **The x86 checker** checked all the inferences, exact goal, allowed
  axioms and 1,814 required declarations. The GDB entry audit and
  [negative controls](tests/machine_task.py) ran separately. Changing a
  register in the x86 model, a numeral in the startup code or a register
  in the goal caused rejection.
* **Candle** read the same pruned files. It derived the exact closed
  goal from the same three axioms. The [compact recorder](benchmark/candle/compact.ml)
  writes the equations returned by the kernel for constants and the
  second bijection law for each subset type. The [audit](benchmark/candle/check_compact.py)
  recomputed the task, compared the typed digests and checked every
  vector word against the HOL Light task. It also checked the order of
  all subset types. [The build](benchmark/candle/README.md) uses local
  FFI changes. This is an experiment with that kernel and an unverified reader.

A faulty checker might accept a faulty proof of its own soundness.
The useful evidence is agreement with the other implementations and
the separately fixed task. A mistake shared by the formal statement
and the model, for example, can survive all these tests.
[What remains trusted](SOUNDNESS.md#fermat-trust-boundary) includes
the interpretation of x86 instructions and the physical run.

## Why did Candle need extra proof steps?

One section uses highly shared Boolean terms. If every occurrence
were expanded as a tree, the [largest claim](benchmark/candle/machine.json)
would have about 9.86 × 10²¹ term nodes. We stopped the direct replay
in this section.
The [scan](benchmark/candle/plan.cpp) counts nodes by addition along
the two edges of every application and abstraction. It also identifies
682 shared Boolean expressions and checks how they are used.
No theorem containing an abbreviation serves as the template for an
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
bytes and introduces no new axioms or constants. The [release replay](benchmark/candle/machine.json)
and [larger-stack replay](benchmark/candle/machine-deep.json) each used
abbreviations in 122,256 claims. The [release audit](benchmark/candle/machine-context.json)
and [larger-stack audit](benchmark/candle/machine-deep-context.json)
checked the two tasks separately.

Candle also encountered a separate cost at the end. In two runs of
the release proof with 24 GiB and 128 GiB heaps, the ordinary
`Kernel.print_thm` failed after the exact goal and axioms had passed.
The compact recorder streams results during the replay. It uses
Candle's theorem accessors. This experiment makes no claim to a
verified end-to-end export through Candle's standard printer.

## Can I inspect the task without the certificate?

Yes. The [release goal](benchmark/self/machine.goal) and [list of declarations](benchmark/self/machine.json)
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
At the rejection branch [GDB](benchmark/machine-limit.json) showed
`R14 = 3072`, the maximum pending task count in this build.
The checker detects the full work list and returns 0. The launcher
then exits with status 100. The [proved larger-stack build](scripts/deep.py)
has space for 24,576 and passed this point. It also checked the earlier
[complete framer export](RESULTS.md#rechecking-the-scalar-framer-proof).

The two tasks have the **same goal**, down to every binder name.
Compare the [release](benchmark/self/machine.json) and
[larger-stack](benchmark/self/deep/machine.json) manifests. They differ
in 38 definitions, starting at pin 1,373 (`ht_target_mc`).
They fix different byte strings and memory preconditions. [Swapping the proofs](benchmark/machine-cross.json)
makes both checks fail with 442 required pins remaining. Run `make -s audit-machine-deep-task`
to [compare the second task against its image](benchmark/self/deep/image.txt).
The [first](https://github.com/JUrban/verified-holtrace/commit/0879ba2e5b535602bb06eee46ee15a650905a4ac)
and [second](https://github.com/JUrban/verified-holtrace/commit/67375222a683d07b75159c5987999c9b0550ba0f)
tasks were each published before their respective exports finished.

Run `make self-check-cross` to repeat both successes and both
rejections. To reproduce the 48 KiB limit after `make self-check`,
install GDB and run `make checker && python3 tests/machine_limit.py`.
[The test](tests/machine_limit.py) breaks at the failure return in
the first copy of `ht_seal` and reads the pending count and work budget.

## How are the proof and the statement separated?

The two commands below run separate HOL Light processes, each from
the beginning of the library. Neither uses a checkpoint. Each command
creates a private [combined build](scripts/wide.py) with the same
specializations as `make prove-checker`. The entry file contains the
original source through the generic theorem plus the linked byte audit.
It omits later corollaries. The generic call is the only named theorem.

```sh
make machine-signature
make export-machine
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

## How can I replay the downloads in the other kernels?

For this longer check, first install the [full build prerequisites](REPRODUCE.md#build-and-prove-the-checker),
including the native OCaml compiler, C++17, GNU time and GNU Make 4.3
or newer. [Candle setup](benchmark/candle/README.md#reproduce) is
separate. Allow at least 32 GiB of available RAM. Pick an available
logical CPU in place of 18.

```sh
make setup &&
make candle-setup &&
CPU=18 make self-check-independent
```

This runs the two x86 checks, then C, native HOL Light and Candle on
each download. The checks include the C verdict and counts,
[typed statement and axioms](benchmark/candle/machine.statements) and
the Candle task audit. See [measurements](RESULTS.md#rechecking-the-complete-machine-proofs)
for process times, memory usage and which work was timed.

## How can I regenerate the certificates?

Use a fresh clone for each build. The following commands include the
two independent source runs described above. Use `variant=deep` in
the second clone. The measured replay also needs GDB with Python
support. The upstream C benchmark uses `-march=native`. The `check`
step insists on the measured C image and may stop on a different
machine. The download checks above have no such requirement.

```bash
set -euo pipefail
variant=release
export CPU=18
case "$variant" in
  release) name=machine; data=benchmark/self; flags=(); export MACHINE_DEEP=0 ;;
  deep) name=machine-deep; data=benchmark/self/deep; flags=(--deep); export MACHINE_DEEP=1 ;;
esac
make setup
make machine-signature
cmp build/self/machine.goal "$data/machine.goal"
cmp build/self/machine.json "$data/machine.json"
zstd -dc "$data/machine.task.zst" | cmp - build/self/machine.task
make export-machine
scripts/replay-machine.sh "$name" prune
sha=$(awk -v file="$name-pruned.50" '$2 == file { print $1 }' benchmark/self/SHA256SUMS)
echo "$sha  build/self/machine-pruned.50" | sha256sum -c -
make deep-checker
scripts/replay-machine.sh "$name" check
scripts/replay-machine.sh "$name" shared
python3 benchmark/machine_export.py "${flags[@]}" >build/self/export.json
make candle-setup
scripts/replay-machine.sh "$name" candle
```

The [export report](benchmark/machine_export.py) checks the source
lists, HOL Light logs, image comparison, C verdict, entry audit and
three rejection controls. The raw export can name the third most
recent theorem with `/#`. Two administrative inferences follow the
generic proof during export. The pruned file ends with
`/!HT_START_TASK_MACHINE` naming the last theorem.

## Did a new export reproduce the release file?

Yes. In the first release run, editing the shell wrapper during the
proof interrupted the final rename. The HOL Light processes had exited
successfully with `MACHINE_CHECKED`. We verified the logs, unchanged
kernel source and image digest before renaming the outputs. Then a
[fresh checkout](https://github.com/JUrban/verified-holtrace/tree/67ec7645a255b1dc7bb5f22df3d18de9f415b3d4)
on the same host ran the statement recorder and exporter again, without
a checkpoint. The repeat produced identical goal, manifest, task vectors,
raw and pruned files. Recompressing with `zstd -12 -T1` also reproduced
the published release asset byte for byte.

The [release export record](benchmark/machine-export.json) uses the
clean checkout for `signature`, the first run for `export` and the
second run for `repeat`. It includes a digest of the proof sources in
all three processes. Pass `--repeat /path/to/second/clone/build/self`
to the export report command above to check a second clean export.
The larger-stack certificate was exported separately. The two
certificates and the crossed rejections also passed in a fresh,
unauthenticated clone of the [release tag](https://github.com/JUrban/verified-holtrace/tree/self-check-v1).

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

In the framer pilot the [Candle reader](benchmark/candle/reader.ml)
checks inference results as they are made. A separate [audit of the printed context](benchmark/candle/check_machine.py)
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
