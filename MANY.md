# Can I check several goals anywhere in a large proof?

Yes. Give `build/holtrace-goals` the statements you want and a separate
proof. For each nonstandard axiom (`X`) in the first file it needs a
theorem without hypotheses in the second. It checks the entire proof,
even after finding the last answer. Requests can be repeated or out of
order. A later bad inference still causes rejection.

The same command handles several small proof files in order. Both
modes enter at the same x86 address. [One theorem](proof/goals_machine.ml)
covers either choice, starting with the original file bytes.

## How can I try it?

Use the [usual build tools](README.md#try-it-yourself) and a C++17
compiler on x86-64 Linux. No prover installation is needed.

```sh
make test-holtrace-goals
build/holtrace-goals --expect 2 tests/goals.50 tests/truth.50
build/holtrace-goals --expect 2 tests/request-goals.50 tests/request-first.50 tests/request-next.50
```

Both commands should print `accepted 2 requests`. In the first example
the answers occur in reverse order. In the second the later file imports
an earlier theorem. Try swapping the proof files. The check fails.

For the large example, [download the published proof](README.md#try-it-yourself)
and add a second request to the independent Fermat specification.
This one asks for `T`, proved near the beginning of the file.

```sh
work=$(mktemp -d build/many.XXXXXX)
cat tests/fermat-goals.50 >"$work/two.50"
printf 'b0bool\nc!T\nX!\nt!\n' >>"$work/two.50"
build/holtrace-goals --expect 2 --save-hints "$work/answers" \
  "$work/two.50" build/fermat-sparse.50
build/holtrace-goals --expect 2 --hints "$work/answers" \
  "$work/two.50" build/fermat-sparse.50
```

The first command finds witnesses at claims **52,629,112 and 20**
(counting from one). The last claim is 52,629,113. The second skips the
search and rechecks both files from scratch. An [automated version](tests/requests-many-fermat.py)
also changes `T` to `F` and checks for rejection with the same hints.
Run it with `make test-holtrace-goals-fermat`. Keep all files unchanged
during each call. A hint file can be written before the verdict.

The [native log](benchmark/holtrace-goals-cases.txt) records both
Fermat checks, the changed request and the same two short requests on
`prime.50`, `hol_lib.50` and `multi.50`. To repeat the library examples
with the reference exports from `make reference`, run

```sh
for f in prime hol_lib multi; do
  build/holtrace-goals --expect 2 tests/goals.50 "build/$f.50" || exit 1
done
build/holtrace-goals --expect 1 tests/mono-goals.50 build/prime.50
```

## Can I ask for several arithmetic theorems too?

Yes. The [eight-request file](tests/fermat-arithmetic.50) comes from
a fresh HOL Light session that never loaded the Fermat development.
It asks for [seven facts about natural numbers](tests/arithmetic-requests.ml)
and [Fermat's Last Theorem](tests/fermat-request.ml). With the
[published proof](README.md#try-it-yourself), run

```sh
build/holtrace-goals --expect 8 tests/fermat-arithmetic.50 build/fermat-sparse.50
```

The [witnesses](benchmark/holtrace-goals-arithmetic.txt) occur out of
order. For example, the first request asks for `x^(y+z) = x^y * x^z`
at claim 824,604. The next two ask for associativity of multiplication
and right distributivity at claims 16,283 and 16,185. The
[regression test](tests/goals-arithmetic.py) points the second request
at the third answer. The engine rejects the second copy after checking
all 52,629,113 original claims and the first copy.

```sh
python3 tests/goals-arithmetic.py
# Optional re-export with the HOL Light and HOLTrace tools from STREAM.md
scripts/fermat-request.sh --with-arithmetic
cmp build/fermat-arithmetic.50 tests/fermat-arithmetic.50
```

The [export procedure](STREAM.md#what-does-the-goals-file-contain) uses
`CHEAT_TAC` to record requests in the goals file. As with the single
request, review the exported bytes. The machine theorem begins there.

## How much does searching cost?

On the published `fermat-sparse.50`, saving and reusing a 16,893-byte
hint file cut about 15 seconds from each subsequent two-request check.
With hints the two-request command took 11–14% longer than the fixed
Fermat task. All three commands checked the whole proof on every run.

| What the command checked | No page advice | Huge pages requested |
|---|---:|---:|
| `verified-holtrace fermat`, built-in Fermat task | 46.05 s | 44.95 s |
| `holtrace-goals --hints`, Fermat and `T` | 52.53 s | 49.75 s |
| `holtrace-goals`, same requests with search | 67.07 s | 64.72 s |

These are [medians of three runs](benchmark/holtrace-goals.json)
per cell. We rotated the three commands on one core of a Xeon Platinum
8173M with a warm input. Other jobs shared the host. Compare within a
column. We did not measure actual huge-page coverage here. Peak RSS
across the six runs per command was 11.61, 13.66 and 13.67 GiB
respectively. Both two-request runs include copying the proof, checking
the goals file and checking the 817-byte appendix. The built-in task
reads the proof directly. To repeat the [experiment](benchmark/holtrace-goals.py)
use Python 3.11 or later and choose an available CPU in place of 18.

```sh
make holtrace-goals
taskset -c 18 python3 benchmark/holtrace-goals.py >build/timings.json
```

## Which files fit?

| Mode | Automatic choice | Scope |
|---|---|---|
| `--general` | Several proofs, or one of at most 128 KiB | [General reader](REQUESTS.md) for small traces, ordered imports, arbitrary type names and pruned declarations. List operations become expensive on large files. |
| `--stream` | One larger proof, or a request to read or save hints | Short goals file, one proof, distinct goals anywhere. The proof uses the indexed tables of the published checker. |

The size threshold is a launcher heuristic. Choose the mode explicitly
to override it. The launcher never retries a rejection in the other mode.
Use `--expect N` to check the count, including zero. With just a header the
proof still has to pass. Use `--diagnose` to print the mode and get
[an explanation of VM limits](STREAM.md#why-did-it-reject). Exit 100
can mean an incorrect proof, exhausted resources, a missing proposal,
an unsupported input or a count mismatch. Exit 111 reports setup or
usage errors. A rejection says nothing about whether a theorem is true.

The streaming restrictions matter in practice.

* Keep the specification small. [Prune it to the intended statements](REQUESTS.md#can-i-export-the-goals-and-proof-independently).
  The list evaluator reads the goals and the proposed comparisons and
  appendix. `--mib` and `--ticks` limit that evaluator. The proof stage
  retains the finite work list and visit budgets of the released engine.
* Keep all declarations from the specification and the nine standard
  basis definitions in the proof, with their `C` or `D` equation claims.
  See [task-prune.py](scripts/task-prune.py). Even zero requests can
  fail if a basis declaration is missing.
* The specification can introduce `prod` and `num` at the supported
  type numbers. The proof may contain other types. Shared declarations
  must match exactly. For a basis symbol absent from the specification,
  the proof can supply a different spelling of bound variables. This
  matters for `ONE_ONE` and `ONTO` in the standard `prime.50` export.
* Allow address space for a 60 GiB sparse mapping, the goals evaluator,
  input and a contiguous copy of the proof with its appendix. Only pages
  actually touched need physical backing. `--huge-pages` requests
  transparent huge pages for the streaming store.

Use [`build/check`](GOALS.md) if you need its label checks, location
report or more general treatment of shared definitions on large traces.
Its C++ interpretation of the goals lies outside its machine theorem.

## Why is a hint safe?

The [search](src/echo_propose.cpp) proposes an ordinary HOLTrace
appendix. Each witness says to repeat a numbered theorem with an empty
substitution (`S`), then claim its conclusion with no hypotheses (`t!`).
It redeclares the necessary syntax using negative references local to
the appendix. One fixed reflexivity at the end lets us use the published
26,621-byte engine unchanged. That last reflexivity never answers a request.

Two checks cover the same bytes. The [goals program](proof/echo_gate.ml)
reads the original specification, the boundary byte, the appendix and the
comparison words. It restricts the allowed instructions and compares
the proposed answers with the requests up to alpha and an injective
renaming of type variables. The fast engine reads the original proof and
those exact appendix bytes in one pass. It checks every step, the
declarations, the axiom policy and the fixed final reflexivity.

In the combined build, copied equations can also [suggest the spelling
of a basis definition](proof/goals_basis.ml). The [guard](proof/scale_gate.ml)
still checks its meaning against the independent basis modulo bound
names. The engine requires an exact match to the selected declaration.
[Tests](tests/goal-route.py) distinguish a renamed binder from two
quantified variables collapsed into one. [Other cases](tests/requests-many.py)
include a forged proof step, an open theorem, a nonempty substitution
and a bad inference after the answers.

## What should I read in the proof?

1. [`HT_GOALS_CHECKER`](proof/goals_machine.ml) says the call returns.
   A nonzero verdict gives the count and [`ht_requests_proved`](proof/request_answer.ml).
   This includes agreement on shared definitions and derivability of
   every request without hypotheses. Zero promises nothing.
2. [`HT_REQUESTS_MACHINE_HISTORY`](proof/rq_machine.ml) gives witnesses
   in a series of small proofs. In the streaming mode,
   [`HT_ARENA_ENTRY_MACHINE`](proof/reserve_entry.ml) gives
   [`ht_echo_result`](proof/echo_sound.ml), including witnesses in
   the **original** proof. Both results cover every proof claim.
3. [`HT_ECHO_ROWS`](proof/echo_copy.ml) follows even a chain of copied
   theorems back to the original archive. The [prefix proof](proof/echo_prefix.ml)
   splits at the checked line boundary. The appendix cannot install
   a declaration or an axiom.
4. [`HT_ECHO_FRONT`](proof/echo_program.ml) and [`RQ_PROGRAM`](proof/rq_program.ml)
   check both instruction tables. [The build script](scripts/wide.py)
   selects the extra basis suggestions and `src/goals.inc` only in
   the private tree for `--goals`.
5. The [arena proof](proof/reserve_machine.ml) connects the
   [assembly builder](src/reserve.S) to the published starter and
   the streaming machine theorem. The [memory proof](proof/reserve_entry.ml)
   reduces preservation to conditions on the initial state.

## What does the launcher still do?

The streaming call takes one sparse mapping and six external
descriptors for the final comparison, declaration names, three axiom
vectors and declaration comparisons. [`HT_RESERVE_SETUP`](proof/reserve_code.ml)
sets all 64 words of the 512-byte context, including table pointers,
capacities and counters. It assumes no initial values in those words.
[`HT_ARENA_BOUNDS`](proof/reserve_bounds.ml) proves the internal ranges
fit without overlap for every width selected by the code. The published
starter then establishes the type seeds and uses its checked character
tables.

To audit the streaming layout, start with [`ht_mapped_entry`](proof/arena_layout.ml).
`ht_arena_external` separates the 60 GiB reservation and the stack from
the code, input and comparison buffers. `ht_vm_external` protects those
buffers and the return word during the first stage. The two stages can
reuse stack space. `HT_ARENA_EXTERNAL` and `HT_MAP_CLEAR` use the bounds
proof to derive the individual table and scratch-space conditions.
`HT_MAPPED_ENTRY` passes them to the streaming branch of
[`HT_GOALS_CHECKER`](proof/goals_machine.ml).

The [C loader](src/echo_launch.c) and [mapping code](src/reserve_launch.h)
still have to present the original bytes, provide the code, tables, stack,
zero-filled regions and external buffers at suitable addresses, set the
entry registers and report the return values. The proof assumes the
[external layout conditions](proof/arena_layout.ml). It does not prove
Linux mapping success, the ABI adapter or the printed message. Search
quality can affect acceptance. No successful theorem or declaration
comparison is assumed at entry.

We tested these assumptions [on the running binary](benchmark/holtrace-goals-entry.txt).
At `rq_check` the [GDB test](tests/goals-entry.py) compared all
2,032,863,302 proof bytes with the original Fermat file, checked the
817-byte appendix separately, matched 30 shared vectors and read back
the initial zeros. The engine entry test found 3,603 name rows and 61
disjoint regions after startup. Both the return registers and the
launcher reported two requests. To repeat the small and full tests on
Linux with GDB and the published proof, run

```sh
make test-holtrace-goals-entry
python3 tests/goals-entry.py --fermat
```

## How do I reproduce the proof?

```sh
python3 scripts/check-requests-image.py --goals
# With the proof dependencies installed
make prove-holtrace-goals
```

The [clean replay at `61cc8c8`](benchmark/prove-holtrace-goals.txt)
passed in 54 minutes 25 seconds on this host. A fresh HOL Light process
started from the base logic without checkpoints. All 47 audited theorem
statements and 30 definitions matched the incremental replay. Both
tables, the shared runtime, the 920-byte builder, the 23-byte relay and
the published image matched a separate native build. Its executable
hash also matches the [timed binary](benchmark/holtrace-goals.json).
See the [reproduction guide](REPRODUCE.md).

Three earlier variants use the original comparison table without the
additional basis suggestions. All three passed clean replays.

| Native test | Streaming store | HOL Light replay |
|---|---|---|
| `make test-requests-many` | C supplies table addresses | [58 min 33 s](benchmark/prove-requests-many.txt) |
| `make test-requests-arena` | Proved x86 builder | [55 min 40 s](benchmark/prove-requests-arena.txt) |
| `make test-holtrace-goals` at `288bd43` | Proved x86 builder, first combined build | [55 min 35 s](benchmark/prove-holtrace-goals-initial.txt) |

The [single-final-goal path](STREAM.md) can read the proof directly
from its file mapping.
