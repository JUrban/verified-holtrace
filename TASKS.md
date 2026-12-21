# How do I check a theorem of my choice?

A task says what to prove. It fixes a closed Boolean goal, the permitted
axioms and a list of required definitions, called **pins**. For example,
asking for a statement about `prime` can mean very little if the proof
author gets to choose the meaning of `prime`.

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

## How do I read the output?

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
memory. Only the machine decides proof acceptance.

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
* The file tools limit type nesting to 256. The proposer also limits tree
  expansion to 2^27 words. A small shared graph can have a very large tree.
  Proposal limits do not change the machine code.

## Which files have been checked?

`make test-task-checker` runs the small tests from a clean checkout.
They cover changed goals and definitions, absent pins, malformed files,
an open goal, an unsupported axiom, a closed goal using a subset type,
8,193 constant declarations and 129 new types.

For the larger tests use `make reference` to fetch the library inputs
and the [quickstart](README.md#try-it-yourself) to obtain the published
Fermat certificate. Run `python3 tests/file_task.py --library`. Each row
below passed a file-based check. The test compares all three goals with
the independent [HOL Light vectors](tests/typed.tokens) or
[Jordan vector](tests/multi.tokens), and every Fermat pin with
[the 26 original equations and laws](tests/anchors.tokens). The extra
library pins are proposals from these particular traces.

| Trace in `build/` | Pins | SHA-256 of proposed task |
|---|---:|---|
| `prime.50` | 61 | `c23ec82c9685de134aad99c3e80febcde3b7e368877ab0489fd6e17319037c9e` |
| `multi.50` | 119 | `c013fb9ccaa3f2b86d65e42deb6ccc995fb4b47992e8cc1840a2540375b58328` |
| `fermat-sparse.50` | 26 | `be95c210e4431846b617f18d02a487e57e118dd7c2138e8f9ad21519fe2c95e6` |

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
