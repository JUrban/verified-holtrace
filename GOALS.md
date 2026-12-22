# Can I give the checker a list of goals?

Yes. D. J. Bernstein suggested using two HOLTrace files. You supply
`goals.50` independently of the proof author. Each nonstandard axiom
in it requests a theorem. The second file has to prove them all.

On x86-64 Linux, use the [usual build tools](README.md#try-it-yourself)
and a C++17 compiler. The small example needs no prover installation.

```sh
make goals-checker
build/check tests/goals.50 tests/truth.50
build/check --show-task tests/goals.50 tests/truth.50
```

[The example](tests/goals.50) defines `T` and asks for `T` and the
equation between two copies of the Boolean identity function.
[The proof](tests/truth.50) proves the equation first. The verdict is

```text
accepted 2 goals with 1 declaration check
goal 1 at proof claim 8
goal 2 at proof claim 2
```

The claim numbers count `t` lines from **one** in the original proof.
`--show-task` prints the exact combined goal, three allowed axioms and
pins before checking. The short example also lists axiom-only symbols
absent from its declarations. `--huge-pages` requests Linux page advice
for the checker arenas. Check the exit status even when using display
options. Zero means success, 2 a launcher error such as a missing goal,
100 a checker rejection and 111 a system or resource error.

## What do I put in the files?

* **Goals.** Use HOLTrace 1. Each `X` must be followed immediately by
  a hypothesis-free `t` referencing the same term slot. Only the exact
  [eta, choice and infinity vectors](src/typed_launch.c) are exempt.
  All other `X` records count, even duplicates. Other proved theorems
  and export names in this file do not request anything.
* **Proof.** Each request must occur as a claim with no hypotheses.
  The order is immaterial. One claim can satisfy several requests.
  Bound names can differ. Free variables must match in name and type.
  An assumption `g |- g` cannot supply `|- g`. The checker reads the
  entire proof, including lines after the last match. An additional
  axiom in the proof is an error, even if it is a request in the first file.
* **Definitions.** For nonempty requests the launcher takes the required
  equations from the goals file. It follows dependencies through the
  goals, the policy symbols present in the proof and the definitions
  themselves. Both files need the corresponding `C` and `D` claims.
  [Pruning](TASKS.md#how-do-i-select-a-named-theorem) can drop some of
  these. Pins compare exactly, including bound names. An unpinned
  axiom-only symbol must be absent from the proof's declaration manifest.
* **Types.** The launcher matches type operators by name, assigns their
  numbers in proof order and orders the pins by the proof's declaration
  claims. An extra type can shift `box` from 3 to 4. It cannot replace its
  defining predicate, parameters or conversion functions. The
  [tests](tests/goals.py) exercise this case and swapped definitions.
* **Zero requests.** A file containing just `HOLTrace 1` and a newline
  asks for a full check under the standard axiom policy, with no external
  definition pins. Every stored sequent must be derivable in the proof's
  own checked theory. There is no requested conclusion. A zero-byte file
  is an error.

Use standalone [HOLTrace 1 files](DESIGN.md#file-semantics) with LF
line endings and one inference per claim. The first is a specification.
The launcher checks its request records and selected declarations,
without replaying unrelated inferences in that file. Keep both files
stable while the command runs. The search uses extra memory for record
offsets and hashes. The launcher limits type nesting to 256 and expanded
terms to a budget of 2^27 words per input. The [machine limits](TASKS.md#why-did-a-check-fail)
also apply to the appended proof. Rejection establishes no mathematical
conclusion.

## How can a single-goal checker handle this?

The [launcher](src/check_goals.cpp) leaves both files untouched. It
[finds candidates](src/goals.hpp) using a structural hash and a comparison
that tracks types and bound variables. It then appends a short
[ordinary HOLTrace proof](src/goal_tree.hpp) in memory. The hash and
the candidate match have no power to authenticate an inference.

1. Write `t` for `((\p:bool. p) = (\p:bool. p))`. Prove it by reflexivity.
   This is the final goal for zero requests.
2. For each requested formula `g`, prove `g = g` by reflexivity (`R`).
   Equality modus ponens (`P`) compares the selected claim with the left
   side modulo alpha and returns the right side with exactly the requested
   names. Explicitly claim `|- g`. For a single closed request this is
   already the final goal.
3. For an open formula `g`, use deduction antisymmetry (`Z`) to get
   `g = t` and abstract both sides over every free variable (`F`).
4. Join closed Boolean results `p` and `q` by proving
   `(\f. f p q) = (\f. f t t)`, where `f : bool -> bool -> bool`.
   Use `Z`, reflexivity, application congruence and abstraction. Each
   pair is Boolean, so a balanced tree keeps the combining type fixed.
   Applying the two sides to the first and second projections recovers
   the two Boolean results.

The build checks that `.ht_start` matches the
[published image](README.md#try-it-yourself) byte for byte.
[`HT_START_TASK_MACHINE`](proof/startup_machine.ml) covers the call on
the augmented bytes and the resulting closed task.
[`HT_TASK_ACCEPT`](proof/typed_requirements.ml) gives acceptance by the
functional checker. [`HT_FULL_EVERY_CLAIM`](proof/goals.ml) proves
derivability of **each** parsed claim with its own hypotheses in the
final theory, including the explicit request claims and all original
claims. It follows the actual parser state up to the claim and proves
that subsequent records preserve membership in the theorem database.
The same file proves the Boolean pairing and abstraction identities in
host HOL. The claim theorem works directly on object-logic sequents.

The C++ code interpreting the specification, building the combined task
and reporting the match locations is outside those proofs. You rely on
it to express the requested statements and definitions faithfully, along
with the [usual caller and system assumptions](SOUNDNESS.md#fermat-trust-boundary).
Use `--show-task` to inspect what reaches the checker. For a reusable,
independently reviewed single statement, see [file tasks](TASKS.md).

## Can I inspect the appended proof?

`--save-suffix` writes a new file only after acceptance. It refuses to
overwrite an existing path. With Bernstein's tools from `make reference`,
check the original proof and suffix together.

```sh
out=$(mktemp -d) &&
build/check --save-suffix "$out/suffix" tests/goals.50 tests/truth.50 &&
cat tests/truth.50 "$out/suffix" | build/holtrace-20261122/holtrace-verify
```

The reference verifier checks the inferences. Identifying the task and
enforcing its pins are separate checks. Use trusted inputs or isolation
when running the reference tools.

## Can I try a real HOL Light export?

After `make setup` the [generator](scripts/task-example.sh) runs two
separate HOL Light sessions. One proves `!task_n:num. task_n + 0 = task_n`
using `ADD_CLAUSES`. The other uses [`CHEAT_TAC`](tests/goals.ml) to
emit the request as an extra axiom. Only the goals session uses that
tactic. Passing its output as the proof fails.

```sh
make test-goals-checker
scripts/task-example.sh --goals
build/check build/task-example/goals.50 build/task-example/raw.50
python3 tests/goals.py --example
make prove-goals
```

`make prove-goals` replays the additional HOL Light results and audits
their axioms. The [machine replay](README.md#reproduce) is separate.

## What happened on Fermat?

The [replay script](benchmark/goals.py) used a copy of
[Bernstein’s `flt.50`](TASKS.md#how-do-i-check-bernsteins-flt50)
as a source of definitions and appended `X@` and `t@` to request its
final theorem. The alleged proof was the separate
[published sparse certificate](README.md#try-it-yourself). The launcher
found the theorem one claim before the end. The exact displayed task
matched the [earlier replay](benchmark/task-files.json), where we
compared the goal with [the HOL Light vector](tests/typed.tokens)
and every pin with [the original declaration vectors](tests/anchors.tokens).

| Request source | Proof | Claims in proof | First match | Pins |
|---|---|---:|---:|---:|
| `flt.50` plus request | `fermat-sparse.50` | 52,629,113 | 52,629,112 | 26 |
| `tests/goals.ml` | `raw.50` | 1,708,717 | 50,421 | 20 |
| `tests/goals.ml` | `retained.50` | 107,135 | 18,550 | 20 |

The [run log](benchmark/goals.json) records a **71.16 s** Fermat run
with 13.52 GiB peak RSS on one core of a shared host, with huge pages
requested. The appended proof took 826 bytes. Each command includes
reading **both** files, finding a match, building and printing the task,
checking the augmented proof and saving the suffix. This is a different
measurement from the [published checker timings](RESULTS.md#published-fermat-certificate).
Bernstein's `holtrace-verify` also accepted each augmented file in a
separate run outside the timed interval.

To reproduce, first generate the two exports above and put the Fermat
files at `build/flt.50` and `build/fermat-sparse.50` using the linked
instructions. From the repository root with Python 3.11 or later, run

```sh
make goals-checker build/measure
python3 benchmark/goals.py >build/goals.json
```
