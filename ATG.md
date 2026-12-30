# Checking the ATG proofs

## Does the published ATG trace pass?

**Yes.** The default checker accepted [D. J. Bernstein's
`flt-atg.50.zst`](https://holtrace.cr.yp.to/flt-atg.50.zst) after
decompression, against the [independently written Fermat
statement](tests/fermat-request.ml). It printed `accepted 1 requests`
and exited with status 0. No retry or special limits were needed.
The file is 1,116,499,570 bytes, a different size from either local
[pruning below](#why-are-there-two-claim-numbers). The search selected
claim 31,743,040, the final theorem, labelled `BEAL_FERMAT_DIRECT`.

```sh
curl -fLO https://holtrace.cr.yp.to/flt-atg.50.zst
echo 'fc940cb3f1173d49dcce1bce9ee1fd04263262ae34189318dbc93c9e57aa2df1  flt-atg.50.zst' | sha256sum -c -
zstd -d flt-atg.50.zst
make holtrace-goals
build/holtrace-goals --expect 1 tests/fermat-goals.50 flt-atg.50
```

**Goal search took 8.93 s of 32.18 s (27.7%)** on one core. These are
medians of three runs. We timed the [search process](src/echo_spawn.h)
from the launcher's fork through receipt of the hints and the child's
exit. This includes finding the requested theorem and preparing the
comparison hints and proof appendix. Only the launcher was traced.

As a cross-check, we ran four untraced pairs, alternating which command
went first. Median wall time was **31.51 s** with automatic search and
**22.92 s** with saved hints. The median saving within a pair was
**8.63 s (27.4%)**. To skip search on a repeat run, add
`--save-hints flt-atg.hints` before the two input names on the first
run and `--hints flt-atg.hints` on the next. The checker treats these
17,455 bytes as untrusted and checks the goals and proof in full each time.

We used [revision `3097e08`](https://github.com/JUrban/verified-holtrace/tree/3097e08e7a47f3f9b146029161800630d383dac8)
on one logical CPU of a Xeon Platinum 8173M with warm files and the
default page policy. Timings exclude download and decompression.
See the [individual runs and hashes](benchmark/atg-search.json).
To repeat the [measurement](benchmark/atg-search.py) with Python 3.11+
and `strace`, substitute an available CPU for 41.

```sh
taskset -c 41 python3 benchmark/atg-search.py flt-atg.50 >build/atg-search.json
```

## What stopped the earlier checker?

The checker ran out of **binder projection frames**. To compare terms
up to renaming bound variables, the [projection routine](src/project.S)
[closes the body of an abstraction](src/close.S). It can skip a whole
subterm when a 32-bit summary rules out the variable. Otherwise it can
need a frame at every level down a long path.

On the [ATG](https://github.com/hol-light-family/ATG/tree/2d23aa93afd961ca44e1eeb23c82df4419a9e749)
proof of `BEAL_FERMAT_DIRECT` pruned with the declaration claims retained,
claim **23,010,065** needs **16,623 frames**. This reproduces the position
[D. J. Bernstein reported](https://hol-light.zulipchat.com/#narrow/channel/473085-Math-challenges/topic/FLT/near/655783077).
The published image has 1,024 frames. The self-check image has 8,192.
Both reject safely. The default two-file checker with 65,536 frames
accepts. Its visit limits are unchanged. You can [change both kinds
of limit](LIMITS.md) in a separate build.

### Why is the path so deep?

The proof contains [the number `10 EXP 5000`](https://github.com/hol-light-family/ATG/blob/2d23aa93afd961ca44e1eeb23c82df4419a9e749/Tensor/tr_tensor_diagonal_scale.ml#L42).
Written as a HOL numeral, it contains **16,610 nested applications** of
`BIT0` and `BIT1`. The bound variable `b2` and the opaque constant
`BIT0` have different term IDs, 16,577,173 and 49,429. Both leave
remainder 21 on division by 32. The [summary](src/project.S) therefore
cannot rule out `b2` inside the numeral. The checker descends all the
way to the last `BIT0` on that path. It still compares the full IDs.

The peak consists of 13 frames above the numeral, one for `NUMERAL`,
16,608 digit applications and one for the final `BIT0`. Memoising
repeated visits would still leave this single path to traverse. The
[raw trace measurement](benchmark/atg-binder.py) reconstructs the
integer and counts these frames independently of the launcher. Its
slot arithmetic assumes that the prefix has one named ID per term
slot, as observed here. Run it on the declaration-retaining file.

```sh
python3 benchmark/atg-binder.py beal-kept.50 23010065
```

## Can we skip numerals entirely?

Yes, when closing a binder or looking for a term substitution. A defined
constant can never be the variable being bound or replaced. The current
checker gives opaque constants the same kind of summary bit as free
variables. An alternative gives them zero. The summary of an application
is the bitwise OR of its children's summaries. A closed numeral built
with `NUMERAL`, `BIT0`, `BIT1` and `_0` therefore has summary zero at
every node. Even if the formula containing it needs inspection, the walk
can skip the entire numeral. An abstraction still needs a marker bit.

The [HOL Light proof](proof/variable_mask.ml) covers this reasoning.
`HT_VCLOSE` and `HT_VREPLACE_SUBST` show that testing at every node
preserves the results of closing and of permitted substitution. The
[experimental assembly](benchmark/constant-mask.py) reads the first
byte of the qualified name to distinguish constants at a leaf. The
[40-byte routine](src/variable_leaf.S) now has its own [machine
proof](proof/variable_leaf.ml). From the stored graphs and a qualified
name, `HT_VARIABLE_LEAF` proves the exact mask returned by the routine.
The [replay](benchmark/work-orders.txt) checks the literal code against
the assembled object. We still have to establish those preconditions at
the calls and preserve the new summaries through projection and substitution.
**Both verified builds keep the original filter.**

The experiment passed [all seven ATG files](benchmark/constant-mask.txt)
even with the old 1,024-frame stack. Three runs requested the independent
Fermat statement. Four used a header alone to exercise the inferences.
We also compared speed with both engines at 65,536 frames so both could
finish. Each row gives the median of four alternating pairs on one core,
including search. Other proof jobs ran on this host.

| Proof file | Experimental time divided by default time |
|---|---:|
| ATG Fermat with declaration claims | 0.970 |
| Earlier Fermat, merged | 1.006 |
| Earlier Fermat, sparse | 1.014 |

The filter avoided the deep path. The ATG file ran
about 3% faster in this trial. The two older files showed no speedup.
The experiment adds a name lookup per free leaf. Rearranging the file
also changes where other terms land, so the [placement results](CHALLENGE.md)
measure a different change.

To rerun on a known input, with [proof dependencies](REPRODUCE.md#build-and-prove-the-checker)
needed only for the first command, use

```sh
make prove-variable-mask
make prove-variable-leaf
make holtrace-goals holtrace-goals-small
python3 benchmark/constant-mask.py --small --expect 1 tests/fermat-goals.50 flt-beal.50
python3 benchmark/constant-mask.py --pairs 4 --expect 1 tests/fermat-goals.50 beal-kept.50
```

## Which command should I use?

For either local pruning, start here from a checkout on x86-64 Linux
with the [usual build tools](README.md#try-it-yourself) and a C++17 compiler.
No HOL Light installation is needed for checking.

```sh
make holtrace-goals
build/holtrace-goals --stream --expect 1 tests/fermat-goals.50 flt-beal.50
```

This is the same executable as `build/holtrace-goals-large`.
It checks the file against the [independently written Fermat
statement](tests/fermat-request.ml). The goal is the same as in the
earlier Fermat project. The proof and declaration history can differ.
The [two-file checker](MANY.md) checks definitions when they are
introduced, so the ordinary pruner can omit their equation claims.
Keep `build/holtrace-goals-search` next to the executable for automatic
search. The old release, the paper's image hash and the `holtrace-goals-v3`
tag stay unchanged.

The larger stack has a small measured cost. On the [earlier sparse
Fermat certificate](benchmark/holtrace-goals-v4.txt), the median
large/small wall-time ratio was 1.012 across four alternating pairs.
The larger build took 0.7% to 1.9% longer in those runs. Both used about
13.3 GiB peak RSS. The larger stack is now the default so that readers
can check both local prunings with the same command.

With the declaration claims retained you can also use the built-in
Fermat task or the earlier [C++ goals interface](GOALS.md).

```sh
make large-checker
build/checker-large fermat beal-kept.50

make goals-checker-large
build/check-large --expect 1 goals-kept.50 beal-kept.50
```

The latter command needs the declaration claims in **both** files.
For a saved `.task` use `make task-checker-large` and
`build/holtrace-task-large check --task X.task beal-kept.50`.

## Why are there two claim numbers?

The counts in [Bernstein's timing post](https://hol-light.zulipchat.com/#narrow/channel/473085-Math-challenges/topic/FLT/near/655765960)
match our ordinary pruning run in all seven fields. The failure position
in his later message matches our second run. We regenerated the exports.
A matching count alone cannot establish byte identity with someone
else's file. Use `sha256sum` and the [run log](benchmark/atg.txt) to
identify a local copy.

| Continuous export | Ordinary `holtrace-prune` | `scripts/task-prune.py` |
|---|---:|---:|
| Bytes | 1,115,839,118 | 1,116,017,710 |
| Claims | 31,743,040 | 31,745,031 |
| Type definitions | 99 | 103 |
| First rejection at 1,024 frames | 23,386,221 (streaming) | 23,010,065 (`build/check`) |
| Required binder frames there | 2,038 | 16,623 |
| `build/holtrace-goals-large` with a separate goal | 30.94 s | 31.09 s |
| `build/check-large` with a separate goal | Unsupported | 30.47 s |
| Accepted with the built-in goal | Unsupported | 20.27 s (`build/checker-large`) |

On the ordinary file `build/check` itself stops at line 55,294,357
because an `A` record has no corresponding `t` before `D`. Changing its
stack alone cannot fix that. The streaming engine gets further. The
first stack rejection can move because pruning changes both the steps
retained and the IDs used for the free-variable summary. On the ordinary
file the first such path goes into [`10 EXP 610`](https://github.com/hol-light-family/ATG/blob/2d23aa93afd961ca44e1eeb23c82df4419a9e749/Tensor/tr_tensor_diagonal_host_simulate.ml#L225).
The variable `c` and `BIT0` both set bit 17. All times are
single runs with other work on the host. They are useful for estimating
the cost of a check. See [RESULTS](RESULTS.md) for controlled comparisons
on the earlier certificates.

## Can I diagnose a rejection?

```sh
make diagnose-goals
build/diagnose-goals --stream --expect 1 tests/fermat-goals.50 flt-beal.50
```

This diagnostic build has the same **65,536-frame** streaming engine as
`build/holtrace-goals` and [accepts this example](benchmark/goals-diagnostic.txt). For a rejection, it
tries to [reconstruct the demand](src/task_limits.cpp) at the failing
claim. To reproduce the earlier failure, use `make diagnose-goals-small`
and `build/diagnose-goals-small` with the same arguments. That version
reports 2,038 required frames against a limit of 1,024. `build/check` and
the task launchers include them by default. A diagnostic can report
a stack or visit limit even when another check would also fail.
It counts work on the shared graph after rejection. It cannot turn a
failure into success.

Each large launcher [supplies](src/startcall.S) a [private
stack](src/scale_call.S) for one checker call. A 4 MiB reservation
includes the 3 MiB work area. `make test-large-stack` exercises the
boundary on a 512 KiB process stack. A long path can remain long even
if repeated visits to the same subterm are cached. The [separate long
walk experiment](GOALS.md#can-i-retry-a-large-proof) addresses visit
limits in three other routines. Neither approach gives a completeness
theorem. Rejection can still mean insufficient resources or a file
outside the supported profile.

## Does the proof cover the larger stack?

Yes. The [clean replay log](benchmark/prove-large.txt) gives the
revisions, checker hashes and theorem statements. We rebuilt each
variant from a fresh archive with a new HOL Light process, then
compared the images with a separate build of the launchers.

| Command | Theorem | Coverage |
|---|---|---|
| `make prove-goals-large` | `HT_GOALS_CHECKER` | The [two-file call](MANY.md) made by `build/holtrace-goals-large`, including the streaming engine |
| `make prove-large` | `HT_START_TASK_MACHINE` | The [task call](TASKS.md) in `build/checker-large`, `build/check-large` and `build/holtrace-task-large` |

As before, the launcher must supply the memory, stack and inputs
required by the call. The C++ translation in `build/check-large` and
the post-rejection diagnostics are outside these theorems. Use the
two-file call for the theorem about the bytes of the goals file.

## How can I reproduce the traces?

Use the [proof build environment](REPRODUCE.md) with OCaml 4.14.1.
Allow hours, tens of gigabytes of disk space and substantial RAM.
The continuous export reached about 57 GiB here. The cut export uses
far less memory during generation. The [script](scripts/atg-trace.sh)
pins ATG and HOL Light, uses ATG's plain-kernel tracer, joins cut
exports when needed, prunes one named theorem and runs Bernstein's
verifier. Set `work` below to the printed work directory.

```sh
make setup
scripts/atg-trace.sh Beal
make diagnose-goals-small holtrace-goals-large
benchmark/atg-check.sh Beal "$work/pruned.50"
```

To keep the declaration claims from the same continuous export, run

```sh
python3 scripts/task-prune.py "$work/full.50" BEAL_FERMAT_DIRECT -o beal-kept.50
scripts/fermat-request.sh --keep-claims
make goals-checker-large
build/check-large --expect 1 build/fermat-goals-kept.50 beal-kept.50
```

`Beal-cuts` uses the same statement with segments joined before pruning.
`ABC`, `RH` and `H10` select `ABC_ABC`, `RH_MAIN_RIEMANN_HYPOTHESIS` and
`H10Q_NOT_DELTA1`. For these additional workloads the [comparison
script](benchmark/atg-check.sh) supplies a header-only goals file and
requires zero requests. It exercises proof checking without asserting
an independent interpretation of the named statement or its definitions.

## What happened on other ATG traces?

Each row is one ordinary pruning of a joined trace. Both Bernstein's
verifier and the large streaming checker accepted the whole file.
The claim number and frame count refer to the first rejection by the
original streaming engine. Times are for the large streaming checker.

| Trace | Claims checked | Rejected at claim | Frames needed | Large build |
|---|---:|---:|---:|---:|
| Beal, 62 segments | 38,329,313 | 25,290,612 | 16,631 | 33.84 s |
| ABC | 28,334,823 | 19,159,158 | 16,625 | 18.68 s |
| RH through segment 55 | 35,051,182 | 26,007,571 | 16,624 | 24.30 s |
| RH through segment 67 | 43,644,356 | 26,824,640 | 16,625 | 30.22 s |
| H10 | 47,831,875 | 24,001,370 | 16,621 | 31.90 s |

All five paths reach into the same numeral, 10⁵⁰⁰⁰. The
[run log](benchmark/atg.txt) gives the paths, inputs and hashes.
These runs used the original exports with a final theorem label added
on a copy after the OCaml driver failed to parse the name. The
[corrected driver](scripts/atg-trace.sh) loads HOL syntax first.
The RH session proves the same statement twice. We labelled it at
each occurrence and joined up to that segment. The script runs the
whole session.
