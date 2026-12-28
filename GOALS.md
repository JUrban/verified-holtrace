# Can I give the checker a list of goals?

Yes. D. J. Bernstein suggested using two HOLTrace files. You supply
`goals.50` independently of the proof author. Each nonstandard axiom
in it requests a theorem. The second file has to prove them all.

This page describes `build/check`, which interprets goals in C++ and
reports the location of each answer. For a machine-code theorem covering
**both original files**, start with [`build/holtrace-goals`](MANY.md).
It handles distinct requests anywhere in one large proof. Its general
mode handles several small proof files and pruned type introductions
with missing equation claims.

On x86-64 Linux, use the [usual build tools](README.md#try-it-yourself)
and a C++17 compiler. The small example needs no prover installation.

```sh
make goals-checker
build/check --expect 2 tests/goals.50 tests/truth.50
build/check --show-task tests/goals.50 tests/truth.50
```

[The example](tests/goals.50) defines `T` and asks for `T` and the
equation between two copies of the Boolean identity function.
[The proof](tests/truth.50) proves the equation first. The verdict is

```text
accepted 2 goals with 1 declaration check
goal 1 at proof claim 8 "TRUTH"
goal 2 at proof claim 2 "IDENTITY"
```

The claim numbers count `t` lines from **one** in the original proof.
`--expect N` requires exactly `N` nonstandard axiom records, counting
duplicates. For scripts, set this from an independent count of what
you meant to request. An accidentally empty list then fails early.
`--show-task` prints the exact combined goal, three allowed axioms and
pins before checking. The short example also lists axiom-only symbols
absent from its declarations. `--huge-pages` requests Linux page advice
for the checker arenas. Check the exit status even when using display
options. Zero means success, 2 a launcher error such as a missing goal,
100 a checker rejection and 111 a system or resource error.

## How do I check a theorem from HOL Light?

You write two short scripts, export each from its own HOL Light session
and compare the results. The export needs a HOL Light with Bernstein’s
HOLTrace tools ([installation](https://holtrace.cr.yp.to/install.html),
[`holtrace-save`](https://holtrace.cr.yp.to/save.html)). The check does not.

**1. Say what you want** in `goals.ml`. Write the definitions, then each
theorem with `CHEAT_TAC` as its whole proof. This is the file to read
carefully, because it decides what the answer means.

```ocaml
let double = new_definition `double n = n + n`;;
let EVEN_DOUBLE = prove (`!n. EVEN (double n)`, CHEAT_TAC);;
holtrace_nameonethm ("EVEN_DOUBLE",EVEN_DOUBLE);;
holtrace_stop();;
```

**2. Prove it** in `proof.ml`, which someone else may have written.
It has the same definitions and a real proof.

```ocaml
let double = new_definition `double n = n + n`;;
let EVEN_DOUBLE = prove
 (`!n. EVEN (double n)`, REWRITE_TAC[double; EVEN_ADD]);;
holtrace_nameonethm ("EVEN_DOUBLE",EVEN_DOUBLE);;
holtrace_stop();;
```

**3. Export both**, each in a directory of its own, with `holtrace-save`
from your HOLTrace installation. HOL Light continues after an error, so
look for `Error` or `Exception` in `save.log`.

```sh
mkdir goals.d proof.d
(cd goals.d && env EDITOR=env LINE_EDITOR=env holtrace-save <../goals.ml >save.log 2>&1)
(cd proof.d && env EDITOR=env LINE_EDITOR=env holtrace-save <../proof.ml >save.log 2>&1)
```

Each session writes one file called `holtrace-*.50`. It starts with HOL
Light’s own library, so even a small example is about 45 MB. Checking
one of that size [took 1.3 seconds](benchmark/goals-names.json).

**4. Check** the two files with `build/check` from this repository. Give
the number of theorems you asked for.

```sh
build/check --expect 1 goals.d/holtrace-*.50 proof.d/holtrace-*.50
```

If it says `accepted 1 goal`, then `!n. EVEN (double n)` follows from HOL
Light’s three axioms, with `double`, `EVEN`, `+` and everything under them
defined as in the goals file. Add `--show-task` to see exactly what was
asked, including these definitions.

The [example script](scripts/task-example.sh) contains the full sequence
of commands we use, including the installation of the HOLTrace tools at
pinned versions. [Two more examples](#can-i-try-a-real-hol-light-export)
come with their expected results.

## What if it fails?

| Message | Likely reason |
|---|---|
| `missing goal 1` | The proof file has no such theorem, or only one with hypotheses. A more general theorem does not count. Compare the statements and their types. |
| `expected 2 requests, found 1` | The goals file does not ask for as many theorems as you said. Look for errors in its `save.log`. |
| `X is outside the fixed eta, choice and infinity policy` | The proof uses another axiom. A leftover `CHEAT_TAC` does this. |
| `conflicting shared definition of …` | The two files define this name differently. |
| `rejected: … next pin 1, constant …` | The same for a definition that your goals depend on. |
| `missing C or D claim for …` | Pruning dropped the statement of a definition. Try [`task-prune.py`](TASKS.md#what-if-pruning-loses-a-required-declaration-claim) on the original file. |
| `binder projection needs … frames` or `exceeds … limit` | A traversal exceeds the available stack or visit count. See [the retry options](#can-i-retry-a-large-proof). |
| `rejected: … inspect inference/claim …` | A step is wrong, or a [size limit](TASKS.md#why-did-a-check-fail) was reached. |
| Warning `no matching labelled theorem` | `CHEAT_TAC` came after another tactic and asked for a subgoal, or you exported the theorem without a name. |

A failure never shows that a theorem is false.

## Can I retry a large proof?

After a rejection, the file launcher can inspect the machine's last
record and the [stored graphs](src/task_limits.cpp). For example, a
type substitution can require 100,663,292 visits but only 24 pending
entries. The diagnostic counts each shared node once and adds its
cost on every use. The number describes the work a successful check
would need. A bad candidate may fail earlier. This is a best-effort
hint with its own memory bound, outside the acceptance path.

* For a stack limit on a large library proof, use `make goals-checker-large`
  and run `build/check-large` with the same arguments. This variant
  supplies its own stack. It has 65,536 frames for binder projection.
  For ordinary pruned proofs with missing type-definition claims use
  `make holtrace-goals-large` and `build/holtrace-goals-large --stream`
  with the two files. See [the ATG Fermat example](ATG.md) for both
  pruning methods and [the differences between interfaces](MANY.md).
* For a smaller increase, use `make goals-checker-deep` and run
  `build/check-deep` with the same arguments. It uses the [self-check
  image](SELF_CHECK.md). The binder stack grows from 1,024 to 8,192
  frames, the substitution and free-variable stacks from 6,144 to
  49,152 pending entries, and the definition work list from 3,072 to
  24,576. The visit limits stay the same.
* For a visit limit in `T`, `S` or `F`, try `make goals-checker-long`
  and `timeout 5m build/check-long goals.50 allegedproof.50` on a known
  input. The [separately proved build](benchmark/prove-long.txt) uses
  the same larger stack and removes
  those three visit limits. Its traversals still unfold shared nodes.
  A tiny input can take exponential time. The ordinary launcher never
  retries it automatically. A timeout gives no verdict.
* None of these variants removes the projection budget, the visit limit for
  checking a definition or the other [format and resource
  limits](TASKS.md#why-did-a-check-fail). All use the same C++ goals
  adapter. `make test-task-limits` exercises the boundaries.

`make prove-long` replays `HT_START_TASK_MACHINE` on the long image.
Relative to the deep image, [four instructions](scripts/deep.py) that
decrement a visit counter become same-length register moves. Each
counter stays nonzero. The proofs of termination for those loops
already follow the structure of the inputs. The theorem covers the
task and augmented file supplied by the adapter. For a theorem on
the two original files see [the separate goals program](MANY.md).

## What do I put in the files?

* **Goals.** Use HOLTrace 1. Each `X` must be followed immediately by
  a hypothesis-free `t` referencing the same term slot. Only the exact
  [eta, choice and infinity vectors](src/typed_launch.c) are exempt.
  All other `X` records count, even duplicates. Other proved theorems
  and export names in this file do not request anything.
* **Proof.** Each request must occur as a claim with no hypotheses.
  The order is immaterial. One claim can satisfy several requests.
  Bound names can differ. Type variables can be renamed bijectively
  throughout one goal. Free term variables must keep their names and
  their types under that same renaming.
  An assumption `g |- g` cannot supply `|- g`. The checker reads the
  entire proof, including lines after the last match. An additional
  axiom in the proof is an error, even if it is a request in the first file.
* **Theorem labels.** A `/` record can name any earlier claim. A label
  for the requested sequent anywhere in the goals file appears in the
  verdict, even if it points to another proof of that sequent. The proof
  may omit that label. If present it must name the same statement with
  no hypotheses, even if another claim proves the requested goal.
  Unrelated theorem labels can differ.
* **Types.** The launcher matches type operators by name, assigns their
  numbers in proof order and orders the pins by the proof's declaration
  claims. An extra type can shift `box` from 3 to 4. It cannot replace its
  defining predicate, parameters or conversion functions. The
  [tests](tests/goals.py) exercise this case and swapped definitions.
* **Zero requests.** Every stored sequent must be derivable in the
  proof's checked theory. The definition checks below still apply.
  With just `HOLTrace 1` and a newline as the specification there are
  no pins. In that case the proof can choose its own legal definitions
  even for constants occurring in the three permitted axioms. Use this
  only to check the inferences. A zero-byte file is an error.

Use standalone [HOLTrace 1 files](DESIGN.md#file-semantics) with LF
line endings and one inference per claim. The first is a specification.
The launcher checks its request records and selected declarations,
without replaying unrelated inferences in that file. Keep both files
stable while the command runs. The search uses extra memory for record
offsets and hashes. The launcher limits type nesting to 256 and expanded
terms to a budget of 2^27 words per input. The [machine limits](TASKS.md#why-did-a-check-fail)
also apply to the appended proof. Rejection establishes no mathematical
conclusion.

## Which names have to agree?

**Required definitions** come from the goals file. The launcher pins
every defined symbol in a requested formula and follows all dependencies
of each pin. Both files need the corresponding `C` or `D` claim.
[Pruning](TASKS.md#what-if-pruning-loses-a-required-declaration-claim)
can keep a declaration but drop its claim. That still fails.

**Symbols used only by the allowed axioms** can be absent from a
pruned proof. For example, a proof of `T` can omit `ONTO` entirely.
The launcher checks the proof's declaration list for each such omission.
If both files declare the symbol, its definition and dependencies are
required, even with zero requests. If only the proof declares it, the
check fails unless there are zero requests. A header-only goals file
still lets you check just the inferences.

**Generated type variables** can have different names across HOL Light
sessions. For each declaration, the launcher compares the defining
operands with one consistent, one-to-one renaming of names consisting
of `?` followed by decimal digits. This includes the ordered parameters
of a new type. Other type variables and all term names, even a term
variable called `?1`, must agree literally. For a required definition,
only a full match allows the launcher to rewrite the type variables in
the **goals file's equation** using the proof's spelling. The machine
checks the resulting pin exactly. `--show-task` shows that spelling.
The requested formula retains its own names. This rule is specific to
the two-file launcher. [Saved file tasks](TASKS.md) keep their exact pins.

**Other shared definitions** are compared by the launcher. It reads
the defining operands of `C` and `A` directly, so an unpublished
definition theorem still counts. It compares named term and type
structure, including the representation type, predicate, parameters and
both conversion functions for a new type. The proof of nonemptiness
can differ. A declaration outside the required set can be absent from
either file. A conflict names the constant or type and stops the check.
`--allow-unrelated-differences` turns only these additional conflicts
into warnings. It leaves all pins and goal-label checks in force.

## How can a single-goal checker handle this?

The [launcher](src/check_goals.cpp) leaves both files untouched. It
[finds candidates](src/goals.hpp) using a structural hash and a comparison
that tracks types and bound variables. It then appends a short
[ordinary HOLTrace proof](src/goal_tree.hpp) in memory. The hash and
the candidate match have no power to authenticate an inference.

1. Write `t` for `((\p:bool. p) = (\p:bool. p))`. Prove it by reflexivity.
   This is the final goal for zero requests.
2. If a candidate uses other type-variable names, instantiate them
   simultaneously with `T`. Matching keeps distinct type variables
   distinct and never substitutes a concrete type for a variable.
   For each requested formula `g`, prove `g = g` by reflexivity (`R`).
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

The C++ code interpreting the specification, checking labels and unpinned
definitions, building the combined task and reporting the match locations
is outside those proofs. You rely on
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

**Use `CHEAT_TAC` as the entire tactic for each request.** After earlier
tactics it requests the current subgoal without its assumptions. The
launcher warns if no labelled theorem in the goals file matches a
request. This can catch an unintended subgoal. A warning can also just
mean that you exported a legitimate request without a label.

```sh
make test-goals-checker
scripts/task-example.sh --goals
build/check build/task-example/goals.50 build/task-example/raw.50
python3 tests/goals.py --example
make prove-goals
```

`make prove-goals` replays the additional HOL Light results and audits
their axioms. The [fresh replay log](benchmark/prove-goals.txt) includes
the three statements and audit marker. The [machine replay](REPRODUCE.md#build-and-prove-the-checker)
is separate.

### Can I request several theorems about a new type?

The [specification](tests/coin-goals.ml) and [proof](tests/coin-proof.ml)
independently introduce `htcoin` as a copy of the Booleans. One goal asks
whether its representation function is injective. The other asks whether
converting the result of a function to a Boolean and back recovers it.
The proof reverses the order, changes bound names, and uses `B` for the
function's argument type where the request uses `A`.

```sh
scripts/task-example.sh --multi &&
build/check --expect 2 build/task-example/coin-goals.50 build/task-example/coin-proof.50 &&
python3 tests/goals.py --multi
```

The two export sessions run in parallel. The check finds `COIN_INJECTIVE`
at claim 1,708,813 and `COIN_EVAL` at 1,708,770. The suffix contains one
type instantiation. The [replay log](benchmark/goals-names.json) includes
the reference verifier's result on the augmented proof. When combining
goals, the launcher emits the right abstraction before the left. GCC 13
and Clang 18 both reproduced the published 1,105-byte suffix. The
[tests](tests/goals.py) check its SHA-256 with `--multi`. To repeat
the test with Clang after the default build, run

```sh
make link-task-checker TASK_BIN=build/check-clang TASK_SOURCE=src/check_goals.cpp CXX=clang++
python3 tests/goals.py --multi --binary build/check-clang
```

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

The [replay with name checks](benchmark/goals-names.json) took **71.27 s**
and 13.53 GiB peak RSS on one core of a shared host with huge pages
requested. The 826-byte suffix matched the [original run](benchmark/goals.json)
byte for byte. Each command includes
reading **both** files, finding a match, building and printing the task,
checking the augmented proof and saving the suffix. This is a different
measurement from the [published checker timings](RESULTS.md#published-fermat-certificate).
Bernstein's `holtrace-verify` also accepted each augmented file in a
separate run outside the timed interval.

The [type-name experiment](benchmark/goals-types.txt) found 59 shared
constants that would have failed a literal comparison of generated type
names. For example, the definition of `++` used `?1109982` in one file
and `?1110025` in the other. The one-to-one renaming check resolved all
59 differences without the override. All 26 required pins stayed exact.

To reproduce, first generate the two exports above and put the Fermat
files at `build/flt.50` and `build/fermat-sparse.50` using the linked
instructions. From the repository root with Python 3.11 or later, run

```sh
make goals-checker build/measure
python3 benchmark/goals.py --multi >build/goals-names.json
```

Omit `--multi` to skip the `htcoin` example. The script compares the
three original suffix hashes to [the recorded values](benchmark/goals.json).

## Can a different session supply a required definition?

Yes. The [cross-session replay](benchmark/goal-pins.json) requests
`PATH_CONNECTED_IMP_CONNECTED` from Multivariate. It says that every
path-connected set is connected. The definition of `path_connected`,
one of the 59 differences above, is required here. Its type variable is
`?1122993` in `flt.50` and `?1123036` in `fermat-sparse.50`.

The [script](benchmark/goal-pins.py) cuts the two files at claims
5,561,114 and 4,405,551 respectively. It restores the theorem label for
display and adds `X@` and `t@` to the request side. It leaves all
definitions and type names intact. Either prefix can supply the proof.
Both checks passed with 121 pins and no override. In each direction
the exact goal, three axioms and all pins matched the task proposed
separately from the proof. Pin 121 used the proof's generated name.

The same script runs Bernstein's `holtrace-prune TRUTH` on `hol_lib.50`.
The 239-byte proof passed against the full `raw.50` session with an
added request for `T` (one pin) and against that session unchanged
(zero requests and zero pins). Bernstein's verifier accepted all four
proofs with their suffixes.

With `make reference`, `scripts/task-example.sh --goals` and the two
Fermat files above, reproduce these checks with

```sh
make goals-checker task-checker
python3 benchmark/goal-pins.py >build/goal-pins.json
```
