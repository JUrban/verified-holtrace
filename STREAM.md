# Can I check Fermat against my own goals file?

Yes. The same [independently exported request](tests/fermat-goals.50)
worked on the published proof, the original pruned proof and
[Bernstein's `flt.50`](TASKS.md#how-do-i-check-bernsteins-flt50).
The goals file supplies the statement. The checker reads the proof as it
stands, without appending steps or trusting the proof's choice of theorem.

This path is for **a short specification and a large, single proof**.
The [general checker](REQUESTS.md) accepts more kinds of requests.
Both have the same [logical success condition](proof/request_answer.ml).
The [machine proof](proof/scale_machine.ml) passed a
[clean HOL Light replay](benchmark/prove-requests-large.txt) without
checkpoints.

## How do I run it?

Use the [usual build tools and download](README.md#try-it-yourself).
With `build/fermat-sparse.50` in place, run

```sh
make requests-stream build/fermat.hints
python3 scripts/check-requests-image.py --scale build/requests-stream
build/requests-stream --hints build/fermat.hints \
  tests/fermat-goals.50 build/fermat-sparse.50
```

Expect `accepted 1 requests` and exit 0. No HOL Light installation
is needed. Keep both inputs unchanged through the call. As for the
published checker, allow plenty of virtual address space. The shortened
proof fits on a 16 GiB machine. Use a larger machine for the original
pruned proof. `--huge-pages` is optional.

The [hints generator](scripts/fermat-hints.py) packages the existing
Fermat word arrays without reading the files. **Anyone may supply
the hints.** They can make the check fail. They cannot choose the
statement or give permission to use an axiom. Try swapping the proof
for `tests/stream-proof.50`. The same request and hints get through
the goals stage, then the proof engine rejects after ten claims.

For your own files the following command sequence needs a C++17
compiler. It finds candidate hints automatically.

```sh
make requests-large
build/requests-large goals.50 allegedproof.50
```

The optional [C++ pass](src/scale_propose.cpp) proposes word arrays
from the proof alone. To avoid this extra pass on subsequent checks,
save the proposal once and supply it to the C loader.

```sh
make task-checker
build/holtrace-task propose allegedproof.50 -o build/guess.task
build/requests-stream --hints build/guess.task goals.50 allegedproof.50
```

Both launchers call the same code. A [regular task](TASKS.md) specifies
the goal when used with `holtrace-task check`. Here that same file is
a guess that the checker compares with the original goals.

## What does the goals file contain?

The [HOL Light script](tests/fermat-request.ml) asks for

```text
!(n:num) (x:num) (y:num) (z:num).
  3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
  ==> ~(x EXP n + y EXP n = z EXP n)
```

It uses `CHEAT_TAC` as the entire tactic in a fresh session that
never loads the Fermat proof. The exporter writes an `X` record.
Bernstein's stock pruner keeps that request and its dependencies.
Of the three `X` records in the [51,020 bytes](tests/fermat-goals.50),
two are standard axioms. The third is the request. The specification
has 22 constant definitions and two new types. The other two constants
in the 26 comparisons come from the standard axiom basis.

To reproduce the request, use the [proof dependencies](REPRODUCE.md)
and the HOLTrace tools.

```sh
scripts/setup.sh proof
make reference
scripts/fermat-request.sh
cmp build/fermat-goals.50 tests/fermat-goals.50
```

Review the pruned goals file. A successful check refers to its bytes.
The relationship between a source script and those bytes is outside
the x86 theorem.

### What if I change a file?

With the published proof in place, run `make test-requests-fermat`.
The [test](tests/requests-fermat.py) uses the C loader and the same
hints in all four calls. The [full-size controls](benchmark/requests-large-cases.txt)
ran from a fresh source archive.

| Input change | Result |
|---|---|
| None | Accepted one request |
| Request Fermat twice | Accepted two requests |
| Also request `F` | Rejected before the first proof claim |
| Add a hypothesis to the last claim | Rejected after 52,629,112 claims |

Only the temporary copy of the proof changes. Allow another 2.03 GB
of disk space if the filesystem cannot share unchanged data between copies.

## Which files work here?

* **One answer.** The proof ends with a closed Boolean theorem without
  hypotheses. Its conclusion must match the first request exactly.
  The same theorem must discharge every additional request under
  [`ht_discharge`](proof/request_match.ml). Repeated requests count
  separately. A header alone is rejected.
* **Shared definitions.** Every declaration in the specification and
  all nine constants in the [axiom basis](proof/request_names.ml)
  must be covered by the comparison rows. The order follows the
  proof's declaration claims. The comparison checks the full equations,
  including binder and generated variable spellings. In the goals file
  the new type names supported by the [word encoding](proof/typed_pins.ml)
  are `prod` and `num`. The proof may declare additional types and constants.
* **Pruning.** A compact goals file matters. Use `holtrace-prune` on the
  request label. On the proof side keep the `t` claims for the required
  `C` and `D` equations. [`scripts/task-prune.py`](TASKS.md) does this.
  The automatic proposer can miss extra definitions if the goals file
  contains unused ones.
* **Scale.** Only the proof gets the large indexed tables. The goals file
  and comparison data still go through the list evaluator. A full HOL
  Light startup export can exceed its limits. The proof stage retains
  the published engine's finite tables, work list and visit budgets.
  Neither stage promises completeness.

For zero requests or several distinct goals anywhere in one large proof,
use [`build/requests-many`](MANY.md) with the same declaration restrictions.
For imports from earlier files, use [`build/requests`](REQUESTS.md) on
small inputs. [`build/check`](GOALS.md) also handles multiple goals on
large traces with C++ interpreting the goals outside its machine theorem.

## Why did it reject?

Exit 100 means rejection. Add `--diagnose` to investigate the goals
stage. It can identify exhaustion of the 1 GiB default arena
(`--mib`) or the ten-billion-instruction budget (`--ticks`).
The [diagnostic replay](REQUESTS.md#why-did-it-reject) never changes a
verdict. If the proof engine stopped after processing claims, the
launcher prints the claim count. That count alone cannot separate an
invalid step from a fixed resource limit in the proof engine. Raising
the goals limits will not increase the engine's capacities.

The [small runs](benchmark/requests-large-cases.txt) include an independent
arithmetic request on a 107,135-claim proof, deliberately low limits
and a mismatch between the goals and the supplied data.

## Why is this faster?

The [general program](REQUESTS.md) builds lists even for the bytes of
the proof. It looks up prior terms and theorems by walking lists and
keeps intermediate allocations. A sequence of lookups into a growing
list can take quadratic time. Just representing the original pruned
file as a list would need over 58 GiB before checking any inference.

Here the list evaluator handles only the small goals file and candidate
comparison data. The [published checker](HOW_IT_WORKS.md) reads the large
proof directly from its mapping. It looks up earlier objects by slot and
uses hash tables for shared terms, checking full keys on a hit. It still
keeps its proof archive. Neither file needs to be converted into a new
certificate.

## What did the runs measure?

Both two-file launchers use the same [request](tests/fermat-goals.50).
The control, `build/verified-holtrace fermat`, uses its built-in statement.
Each group runs on a single core of the same host. The short proof
has [52,629,113 claims](benchmark/challenge-sparse.json) and the original
pruned proof has [109,639,392](benchmark/fermat-pruned-footprint.json).

### Without page advice

The [comparison](benchmark/requests-large-base.json) at
[`c51103e`](https://github.com/JUrban/verified-holtrace/tree/c51103e5a13d1a3edbe5580ae91972cdfd7b5467)
used CPU 18 on a shared Xeon Platinum 8173M. All three proofs used
**the same 17,520 bytes of hints**. All two-file calls reported one request.

| Proof | Runs per command | Published | Saved hints | Automatic proposal | Saved hints / published | Peak RSS with saved hints |
|---|---:|---:|---:|---:|---:|---:|
| `fermat-sparse.50` | 3 | 46.79 s | 50.68 s | 54.44 s | 1.104× | 11.29 GiB |
| `fermat-pruned.50` | 2 | 92.82 s | 96.75 s | — | 1.044× | 18.80 GiB |
| `flt.50` | 2 | 96.41 s | 100.30 s | — | 1.048× | 18.69 GiB |

Times are medians, memory is the largest observed peak and the ratio
is the median of the **within-group ratios**. The baseline uses the
published engine on this host during the same experiment. See the
[earlier measurements](README.md) for the separate 30-second experiment.
On the original pruned file the two pairs took 102.86 vs 106.17 s
and 82.78 vs 87.33 s, published first in each comparison.

### With huge page advice

The [first comparison](benchmark/requests-large-huge.json) used
[`5176d83`](https://github.com/JUrban/verified-holtrace/tree/5176d834b95e29d686d29e9a4080c91d64b6d733).
It predates the optional diagnostics. All runs requested
`MADV_HUGEPAGE`. The kernel decides whether to supply huge pages.

| Proof | Runs per command | Published | Saved hints | Automatic proposal | Saved hints / published | Peak RSS with saved hints |
|---|---:|---:|---:|---:|---:|---:|
| `fermat-sparse.50` | 3 | 49.59 s | 53.43 s | 60.35 s | 1.235× | 11.76 GiB |
| `fermat-pruned.50` | 2 | 136.81 s | 194.69 s | — | 1.471× | 20.92 GiB |

These are elapsed medians. **The host was busy.** On the original proof
the four individual system times were 37.5, 137.7, 80.6 and 82.2 seconds.
The elapsed ratios of the two runs with saved hints to their controls
were 1.82 and 1.12. This series gives poor precision for the cost of
the new code. A separate [control](benchmark/requests-large-cases.txt)
ran the same goals and hints with an unrelated ten-claim proof in 2.96 s,
including program startup and the expected rejection.

### How do I repeat the timings?

The [driver](benchmark/requests-large.py) rotates the order for the
short proof and reverses the order for the original proof. It hashes
the input before timing, checks success and the reported count, and
records user and system time, page faults and peak resident memory.
Preparing saved hints is outside the timer. The automatic column includes
proposal on each call.

To repeat with the current code, obtain the [short proof](README.md#try-it-yourself),
the [original pruned proof](REPRODUCE.md#single-file-conversion) and
[`flt.50`](TASKS.md#how-do-i-check-bernsteins-flt50). Choose an available
CPU in place of 18. Omit `--bernstein` to skip the third proof.

```sh
make test-requests-large
taskset -c 18 python3 benchmark/requests-large.py --no-advice --bernstein >build/requests-large-base.json
taskset -c 18 python3 benchmark/requests-large.py >build/requests-large-huge.json
```

## What is the theorem?

[`HT_STREAM_GOALS_MACHINE`](proof/scale_machine.ml) has this statement.
`gs` and `bs` are the original byte lists.

```text
!pc ip r ra gs bs.
  hoare x86 (ht_scale_call pc ip r ra gs bs)
    (\u. read RIP u = ra /\ read RSP u = word_add (word(r+24)) (word 8) /\
         (read RAX u = word 0 \/ read RAX u = word 1 /\
          ?n. val(read R12 u) = n+1 /\ ht_requests_proved (MAP val gs) n))
```

Under the memory and register contract the code returns on any input.
Zero in `RAX` makes no assertion. One means that `R12` holds the request
count plus one. [`ht_requests_proved`](proof/request_answer.ml) is the
same predicate as in [`HT_GOALS_MACHINE`](proof/rq_machine.ml). Every
nonstandard `X` follows without hypotheses from the three standard
axioms in a checked theory agreeing with the goals on shared definitions.
See the [definitions in reading order](REQUESTS.md#in-what-order-should-i-read-the-definitions).

For the role of the proof file, read `HT_SCALE_MACHINE` in the same file.
Its [`ht_scale_result`](proof/scale_sound.ml) includes a successful
`ht_full_check` on `bs`, an actual hypothesis-free `t` claim in those
bytes that discharges every request, and derivability of **every**
proof claim with its recorded hypotheses.

### How are the two readers connected?

1. [`ht_scale_call`](proof/scale_machine.ml) asks for a
   [physical layout](proof/scale_layout.ml). The caller can supply
   arbitrary candidate words. It must expose the same buffers as byte
   arrays to the first reader and 16-bit words to the second.
   [`HT_SCALE_VIEWS`](proof/scale_views.ml) proves the correspondence
   using actual memory reads.
2. [`ht_scale_gate`](proof/scale_gate.ml) reads the goals and recomputes
   the goal, axiom and definition words. It checks every word, coverage
   of the specification and the standard meanings of the axiom symbols.
   The [native front end](proof/scale_program.ml) has 8,538
   instructions in its fixed table, with a bound on fetches.
3. [`HT_SCALE_BRIDGE`](proof/scale_bridge.ml) covers both exits. A
   [23-byte continuation](proof/scale_relay.ml) returns on failure or
   jumps into the unchanged 26,621-byte image with the count saved in
   `R12`. The [layout proof](proof/scale_layout.ml) supplies the required
   equalities of the comparison data from the successful first stage.
4. [`HT_START_TASK_MACHINE`](proof/startup_machine.ml) checks the
   proof under that task. [`HT_SCALE_SOUND`](proof/scale_sound.ml)
   relates success to both byte lists. The count is proved from positions
   in `gs`. The proof archive starts empty.

The [C loader](src/scale_launch.c), [memory allocator](src/typed_launch.c)
and [outer calling convention adapter](src/scale_call.S) remain outside
the theorem. They must map the right inputs, make the required buffers
available, preserve the files, set up registers, stack and return
addresses, and report the result faithfully. They may reject early,
for example on a malformed hint length. A preliminary scan supplies
candidate declaration names and capacities. The engine checks its use
of the names. The proof starts at `rq_check` and covers the transfer
to the proof engine and the return to the adapter. As elsewhere the
trust boundary includes HOL Light, OCaml, the s2n-bignum x86 model,
the OS and hardware.

### Can I inspect the actual call?

On Linux with GDB, Python support in GDB and permission to debug a
child process, run `make test-requests-entry` with the published
`build/fermat-sparse.50` in place.

The [test](tests/requests-entry.py) stops at `rq_check`, compares the
goals bytes with the file and checks that all 30 vector descriptors
use the same addresses in the two stages. It checks lengths in bytes
against lengths in words, inspects the stack at the transfer and calls
the [existing entry test](tests/entry.py) just after startup. That test
reads the entire proof mapping, checks the initialized tables and looks
for overlapping regions. The last breakpoint checks the returned verdict,
request count and stack pointer before the adapter reports the result.
The [recorded run](benchmark/requests-large-cases.txt) checked
2,032,863,302 proof bytes, 3,603 manifest rows and 61 disjoint regions.
This tests one execution of the C loader. It gives no general proof
about the caller.

## How do I replay it?

```sh
scripts/setup.sh proof
make test-requests-large
make prove-requests-large
```

The tests include changed goals, changed proof steps, false definition
and axiom words, missing or reordered comparisons, repeated requests
and both resource limits. [Image checks](scripts/check-requests-image.py)
compare the native code, table, continuation, published image and jump
placement in both linked programs. For the proof require a successful
exit and `STREAM_GOALS_CHECKED` in the `build/requests-large.log` of the
private directory printed as `Wide build`. This run checks the startup
image, theorem closure and the HOL Light axioms.

The [replay record](benchmark/prove-requests-large.txt) includes the
theorems printed by HOL Light and the image hashes. Starting from a
fresh source archive at
[`b752987`](https://github.com/JUrban/verified-holtrace/tree/b752987b717df31729aa0aefc2aa408c2d8779b3),
the command took 55 minutes 50 seconds. Its 13 audited streaming and
supporting theorem statements and seven definitions matched both
development runs. Rebuilding the timing revisions reproduced all six
executable hashes across the two series.
