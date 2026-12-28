# How do I check a theorem of my choice?

A task says what to prove. It fixes a closed Boolean goal, the permitted
axioms and a list of required definitions, called **pins**. For example,
asking for a statement about `prime` can mean very little if the proof
author gets to choose the meaning of `prime`.

**Have a `goals.50` file instead?** Use [`build/check goals.50 allegedproof.50`](GOALS.md).
It takes zero or more requests from the first file and looks for
proved claims anywhere in the second. Add `--expect N` before the
filenames to require exactly `N` requests. The `HTTASK01` interface below
is useful for saving one independently reviewed task across proof attempts.

[Select a named theorem](#how-do-i-select-a-named-theorem) ·
[Read the formulas](#how-do-i-read-the-output) ·
[Check Bernstein’s flt.50](#how-do-i-check-bernsteins-flt50) ·
[Replay log](benchmark/task-files.json)

On x86-64 Linux, use the [quickstart build tools](README.md#try-it-yourself)
plus a C++17 compiler such as `g++`. No HOL Light installation or
`make setup` is needed. From the repository root, run

```sh
make task-checker
```

This adds `build/holtrace-task` alongside `build/verified-holtrace`.
The build compares their `.ht_start` sections byte for byte and checks
the [published digest](README.md#try-it-yourself). Only the launcher
differs. The existing commands, release assets and paper measurements
still refer to the original programs.

## What if I have a task already?

Use `show` to inspect it without reading any trace. Once you have
identified the task you want, keep that file fixed across proof attempts.

```sh
build/holtrace-task show X.task
build/holtrace-task check --task X.task X.50
```

On success `check` prints the number of required declarations, the
permitted axioms and the exact typed goal from the loaded data. Check
the exit status too. An optional `--huge-pages` on `check` requests
the same memory advice as the original launcher.

## What if I have just a proof?

Start with a small example. The proposal command only creates a new file.
It refuses to overwrite an existing task.

```sh
build/holtrace-task propose tests/truth.50 -o build/truth.task
build/holtrace-task show build/truth.task
```

Here `goal (c "T" bool)` asks for truth. Pin 1 says that `T` is the
equation between two copies of the Boolean identity function. Some
symbols in the allowed axioms, including `ONE_ONE` and `ONTO`, have yet
to be introduced in this short prefix. The tool lists them separately.

**Review the proposal against an independent statement and definitions.**
A malicious proof could propose a true but irrelevant goal. A successful
check would then establish that other result. Once you approve the task,
you can record its digest and check the proof.

```sh
sha256sum build/truth.task > build/truth.task.sha256
sha256sum -c build/truth.task.sha256 &&
build/holtrace-task check --task build/truth.task tests/truth.50
```

Keep the recorded digest with your trusted data. For a subsequent proof,
repeat the last two lines with the new trace path and the same task and
digest. Recreating the task from each submitted proof defeats the point.

The [proposal code](src/task_trace.hpp) follows the last `t` claim, ignoring
export labels. It finds the definitions reachable from the goal and
the available symbols in the three axioms. This includes types on bound
variables, definitions used inside other definitions and both conversion
functions of a new type. It keeps matching `C` and `D` claims in trace
order. It needs the corresponding declaration claims to be present.
It never adds an axiom on the authority of an `X` record.

## How do I select a named theorem?

**Prune first if the theorem you want is in the middle of the file.**
The last label can point to an earlier claim. Bernstein’s
[`holtrace-prune`](https://holtrace.cr.yp.to/prune.html) selects a theorem
by name and keeps the steps it needs. For example, with the public
library files and tools from `make reference`, this reproduces
`prime.50` byte for byte.

```sh
build/holtrace-20261122/holtrace-prune ONE_OR_PRIME <build/hol_lib.50 >build/one.50 &&
cmp build/one.50 build/prime.50 &&
build/holtrace-task propose --type-names build/one.50 -o build/one.task
build/holtrace-task show --infix build/one.task
build/holtrace-task show build/one.task
```

After review, use `build/holtrace-task check --task build/one.task build/one.50`.
As the upstream guide cautions, use the C pruner on trusted inputs or
in isolation.

### What if pruning loses a required declaration claim?

The standard pruner can keep a constant introduction (`C`) but drop the
claim (`t`) for its defining equation. A required pin needs the claim.
If you see `missing C or D claim`, go back to the original trace and try
the [wrapper](scripts/task-prune.py) around the same pruner.

```sh
python3 scripts/task-prune.py original.50 THEOREM_NAME -o retained.50
build/holtrace-task check --task approved.task retained.50
```

The wrapper temporarily labels all earlier published declaration and
axiom claims (`C`, `A`, `D` and `X`), asks the pruner to retain them and
the named theorem, then removes its labels. This also preserves earlier
type numbers. The extra claims cost space. The wrapper cannot recover
claims already missing from the source. It has no authority to weaken
the task. If you have no task yet, propose one from `retained.50` and
review it as above.

In the [stock export test](#how-can-i-repeat-the-replays), the statement
was `!task_n:num. task_n + 0 = task_n`. An ordinary prune omitted the
claim for `BIT0`, which appears in the dependencies of the definition
of `+`. The following [runs](benchmark/task-files.json) used one fixed
20-pin task.

| File from the same HOL Light session | Bytes | Claims | Check |
|---|---:|---:|---|
| Raw `holtrace-save` output | 44,840,107 | 1,708,717 | Accepted |
| `holtrace-prune TASK_ADD_ZERO` | 199,799 | 8,460 | Rejected at EOF with three pins left |
| `task-prune.py` with the same target | 2,819,100 | 107,135 | Accepted, identical task bytes |

## How do I read the output?

Use `show --infix X.task` for a first look at the goal, axioms and
definitions. For example, the goal of `one.task` above reads

```text
(!p:type#2. (((p = 1) \/ (prime p)) = (!n:type#2. (((num_divides n) p) ==> ((n = 1) \/ (n = p))))))
```

This view keeps binder types but hides other types and can hide the
distinction between a variable and a constant. It recognizes common
operators and numerals by spelling. **Use plain `show` for the exact
task**, especially when deciding what to approve.

`propose --type-names` prints a separate list of untrusted labels from
the trace, including types outside the task. For example, `real` was
`type#7` in `prime.50` and `type#12` in Bernstein’s `flt.50`. The flag
leaves the task bytes unchanged. The labels never enter `show` or `check`.

`show` decodes the goal and every pin from the file. The three axiom
vectors come from [the launcher’s fixed data](tests/typed.tokens), the
last three rows in order. The file format has no axiom override.
The allowed formulas are eta, choice and infinity. Listing an axiom
does not say that the proof used it.

| Printed form | Meaning |
|---|---|
| `(c "T" bool)`, `(v "p" bool)` | A constant and a user variable, each with its type |
| `(f x)`, `(lambda v b)` | Application and abstraction |
| `(= a)`, `(@ a)` | Equality on type `a` and choice of an element of `a` |
| `(tv "A")`, `(-> a b)` | A type variable and a function type |
| `bool`, `ind` | Primitive Booleans and individuals |
| `(type#1 a b)`, `type#2` | The reserved operator numbers for `prod` and `num` |
| `(type#k a ...)` | Another type operator and its arguments. Look up pin `type#k` for its predicate and conversions. |

For a subset type, the pin is the second bijection law
`P r = (rep (abs r) = r)`. The free `r` here belongs to the law.
The goal must be closed. The vectors identify the operator by number,
predicate, parameters and conversions. Only `prod` and `num` have
reserved names. Other numbers depend on the introduction order,
including unused earlier type declarations. See
[the numbering rule](src/opindex.S) and [what a pin fixes](proof/typed_requirements.ml).
The goal and pin comparisons preserve the exact binder names. Even a
consistent renaming can require a different task.

By default every constant and nonprimitive type used in the goal or any
pin must have a pin. For short prefixes, a missing constant used **only**
by the axiom policy must also be absent from the trace’s declarations.
The launcher checks this against the name manifest, which the machine
validates. Extra declarations unrelated to the requested definitions
can be present. The checker still verifies them.

`--allow-unpinned` explicitly permits missing dependencies in `check`.
You get derivability in the theory supplied by the trace, with only the
listed definitions fixed. The tool reports the missing symbols. This
option leaves the goal, the three permitted axioms and every supplied
pin in force. It never allows an open or ill-typed goal.

## What does the machine proof cover?

[HT_START_TASK_MACHINE](proof/startup_machine.ml) applies to any
[valid task](proof/typed_task.ml) under the call contract.
[The C++ loader](src/file_task.cpp) copies the task into owned storage,
checks lengths and rejects trailing data. [The decoder](src/task_term.hpp)
checks the types of applications, binders, closure by variable name
**and type**, Boolean result, type encodings, declaration shapes and
duplicate pins. A constant pin must be a defining equation. A type pin
must have the second-law form above. The machine checks the actual
declarations, their witnesses, every inference and the final claim.

The proposal and rejection diagnosis have no authority to accept a proof.
The loader, decoder, display, [C call setup](src/typed_launch.c), their
toolchains and the mapping from return value to exit status are outside
the machine proof. The user must identify the intended task. Keep the
files stable while in use and satisfy the [usual caller and system
assumptions](SOUNDNESS.md#fermat-trust-boundary). For an independent
formal identification of a particular task, see the
[HOL Light library instances](proof/typed_libraries.ml).

### How is a task encoded?

`HTTASK01` is the same binary format used for the [self-check](SELF_CHECK.md).
All integers are little-endian. There is no padding.

1. Eight ASCII bytes `HTTASK01` and a 64-bit unsigned count of pins.
2. One goal vector, followed by that many pin vectors in claim order.
3. Each vector consists of an unsigned 64-bit word count followed by
   exactly that many unsigned 16-bit words.

The [prefix encoding](proof/expect_tokens.ml) uses 512 for a named
leaf, 513 for equality, 514 for application, 515 for abstraction and
520 for choice. Names use printable, non-space ASCII bytes with 256
added to the final byte. A term name begins with `c` or `v`. Types use
516 for Boolean, 517 for a variable and 518 for a function. The private
519 leaf occurs only in a [coded type application](scripts/machine_task.py).
The [tests](tests/file_task.py) construct a task directly, independently
of the proposal code.

## Why did a check fail?

| Exit | Meaning for `check` |
|---|---|
| 0 | The machine returned 1 and the launcher reported success. |
| 2 | Invalid arguments, malformed task or missing mandatory pins. |
| 100 | Rejected trace or exhausted checker capacity. |
| 111 | I/O, allocation or another system error. |

A rejection proves nothing about the truth of the statement. After a
machine rejection the tool reports the observed claim count and next
outstanding pin, if any. A separate, best-effort scan can identify a
line with an extra axiom or overlapping inferences, or suggest checking
the last claim. These hints can be wrong and can take extra time and
memory. The launcher can also [identify some stack and visit limits](GOALS.md#can-i-retry-a-large-proof)
from the rejected machine state. Only the machine decides proof acceptance.

* Use one standalone [HOLTrace 1 file](DESIGN.md#file-semantics), ending
  in LF, with one inference per claim. Imported theorems from another
  segment cannot be asserted as extra axioms.
* The final claim must have no hypotheses or free user variables.
  For example, `tests/box.50` ends with an open law in `r`. The original
  `box` smoke test still works. The file tool declines it as a goal.
* This launcher sizes the name rows and type directory by counting
  `C` and `A` records. The original 8,192 rows and 128 slots do not limit
  this launcher. Other [checker limits](SOUNDNESS.md#the-ten-rule-call)
  remain, including 16 type arguments, the type matcher’s 2^26 visits
  and the 3,072-entry work list. For deeper terms, `make task-checker-deep`
  builds `build/holtrace-task-deep` with the second [proved image](SELF_CHECK.md).
  `make task-checker-large` builds `build/holtrace-task-large` with
  [65,536 binder frames](GOALS.md#can-i-retry-a-large-proof).
* The file tools limit type nesting to 256. The proposer also limits tree
  expansion to 2^27 words. A small shared graph can have a very large tree.
  Proposal limits do not change the machine code.

## How do I check Bernstein’s flt.50?

[Bernstein’s trace](https://holtrace.cr.yp.to/flt.50.zst) has
100,535,578 claims. Both `build/verified-holtrace fermat build/flt.50`
and the file launcher accepted it. The proposed task is **byte for byte
the same** as for the [published 52,629,113-claim proof](README.md#try-it-yourself).
The [replay script](benchmark/task-files.py) also constructs that task
directly from the HOL Light goal and 26 declaration vectors.

The [recorded check](benchmark/task-files.json) took 74.35 seconds on
one core and peaked at 20.2 GiB of resident memory. This was a single
run without page advice. Allow additional memory headroom.

After `make task-checker`, download the file, check the hashes and compare
the proposal with the known task digest.

```sh
curl -fL --retry 3 -o build/flt.50.zst https://holtrace.cr.yp.to/flt.50.zst &&
echo 'b9e9fd344857bd325db2711367f7fa02625022c33379c9d7c0321fa42320c5da  build/flt.50.zst' | sha256sum -c - &&
zstd -d build/flt.50.zst &&
echo 'b549cdb760922ff7799ea33c86caf8df9ff33779bc3299859dac999897685f69  build/flt.50' | sha256sum -c - &&
build/holtrace-task propose --type-names build/flt.50 -o build/flt.task &&
echo 'be95c210e4431846b617f18d02a487e57e118dd7c2138e8f9ad21519fe2c95e6  build/flt.task' | sha256sum -c - &&
build/holtrace-task show build/flt.task &&
build/holtrace-task check --task build/flt.task build/flt.50
```

## Which files have been checked?

The [stored replay log](benchmark/task-files.json) gives the measured
revision, image and input hashes, claim counts, task and exact display
hashes, comparison method, verdicts, wall times and peak RSS. The timings
are single runs of `check` on a shared host without page advice. They
exclude the separate `propose` and `show` commands. For performance comparisons use the
[paired measurements](RESULTS.md#published-fermat-certificate).

`make test-task-checker` runs the small tests from a clean checkout.
They cover changed goals and definitions, absent pins, malformed files,
an open goal, an unsupported axiom, a closed goal using a subset type,
8,193 constant declarations and 129 new types.

For the larger tests use `make reference` to fetch the library inputs
and the [quickstart](README.md#try-it-yourself) to obtain the published
Fermat certificate. Run `python3 tests/file_task.py --library` for
`prime.50`, `multi.50` and `fermat-sparse.50`. The [replay script](benchmark/task-files.py)
also covers `flt.50`. Both scripts compare the three goals with
independent [HOL Light vectors](tests/typed.tokens) or the
[Jordan vector](tests/multi.tokens), and every Fermat pin with
[the 26 original equations and laws](tests/anchors.tokens). The extra
library pins are proposals from these particular traces.

| Trace in `build/` | Pins | SHA-256 of proposed task |
|---|---:|---|
| `prime.50` | 61 | `c23ec82c9685de134aad99c3e80febcde3b7e368877ab0489fd6e17319037c9e` |
| `multi.50` | 119 | `c013fb9ccaa3f2b86d65e42deb6ccc995fb4b47992e8cc1840a2540375b58328` |
| `fermat-sparse.50` and `flt.50` | 26 | `be95c210e4431846b617f18d02a487e57e118dd7c2138e8f9ad21519fe2c95e6` |

For example, reproduce the Fermat check with the expected task digest.

```sh
build/holtrace-task propose build/fermat-sparse.50 -o build/sparse.task &&
echo 'be95c210e4431846b617f18d02a487e57e118dd7c2138e8f9ad21519fe2c95e6  build/sparse.task' | sha256sum -c - &&
build/holtrace-task check --task build/sparse.task build/fermat-sparse.50
```

The optional [GDB audit](tests/entry.py) checked all 2,032,863,302 input
bytes, 3,603 manifest rows and 60 disjoint memory regions at entry for
this example. Repeat with

```sh
python3 tests/entry.py --compact --startup --file-task build/sparse.task \
  build/holtrace-task build/fermat-sparse.50
```

For both published machine proofs, the proposals matched the independently
recorded tasks byte for byte, including all 1,814 pins each. The deep
launcher accepted both. To repeat after `make self-check`, use

```sh
make task-checker-deep &&
for d in build/self build/self-deep; do
  build/holtrace-task-deep propose "$d/machine-pruned.50" -o "$d/proposed.task" &&
  cmp "$d/proposed.task" "$d/machine.task" &&
  build/holtrace-task-deep check --task "$d/machine.task" "$d/machine-pruned.50" || exit 1
done
```

## How can I repeat the replays?

Use Python 3.11 or later and run from the repository root. You can
choose individual cases. For instance, after downloading `flt.50` above,
run

```sh
make build/measure
python3 benchmark/task-files.py flt
```

For the full log, prepare the [published proof](README.md#try-it-yourself)
and `flt.50`, and run `make setup` and `make self-check`. The
[example generator](scripts/task-example.sh) uses the upstream HOLTrace
20261122 `install+hashtt`, `holtrace-save` and `holtrace-prune` in a
separate copy of HOL Light. It produces the raw, ordinarily pruned
and declaration-preserving versions of `TASK_ADD_ZERO`. The logger
requires the two accepted versions to have identical task files and
checks the ordinary prune as a negative control.

```sh
make task-checker task-checker-deep build/measure &&
scripts/task-example.sh &&
python3 benchmark/task-files.py >build/task-files.json
```

The recorded run used `taskset -c 19` before `python3`. Timing, CPU
selection and memory use can vary. The logger checks independent vectors
when available and identifies which tasks came only from the traces.
