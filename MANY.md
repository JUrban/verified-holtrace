# Can I check several goals anywhere in a large proof?

Yes. Give `build/holtrace-goals` the statements you want and a separate
proof. For each nonstandard axiom (`X`) in the first file it needs a
theorem without hypotheses in the second. It checks the entire proof,
even after finding the last answer. Requests can be repeated or out of
order. A later bad inference still causes rejection.

For proof files from the ordinary `holtrace-prune`, see
[how the checker handles missing equation claims](#can-i-use-the-ordinary-pruner-on-the-proof).

The same command handles several small proof files in order. The [call theorem](proof/goals_flat.ml)
has the same result for either choice, starting with the original file
bytes. The [streaming entry](proof/deck_entry.ml) builds the input
descriptors and scans for declarations before running the goals reader.

## Which revision should I audit?

For [Bernstein's two INT_NEG_0 files](#why-did-the-int_neg_0-files-run-out-of-memory)
use `main`. Its streaming reader reuses checks on shared terms.

For the earlier release with a bundled reading copy, use [`holtrace-goals-v4`](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4).
This tag includes the C loader, the separate search companion and the
[proof sources as replayed](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4/audit).
Build at the repository root. Start the audit at [ENTRY.md](ENTRY.md).
Its links to the specialized files work offline in that checkout.

```sh
git clone --depth 1 --branch holtrace-goals-v4 https://github.com/JUrban/verified-holtrace.git goals-v4
cd goals-v4
(cd audit && sha256sum --quiet -c REPLAY.sha256)
make test-holtrace-goals
build/holtrace-goals --stream --expect 2 tests/requests-coin-goals.50 tests/requests-coin-proof.50
make test-holtrace-goals-entry  # optional, requires GDB
```

The [native checks](benchmark/holtrace-goals-v4.txt) compare the eight
proved components with v3 and exercise the Linux filter. Seven are
identical. The streaming engine allows 65,536 binder frames. The [clean
replay](benchmark/prove-holtrace-goals-v4.txt) covers the initial state
and both paths of the [faster scan](#what-does-the-declaration-scan-cost).
The `audit/` directory is a reading copy included only in the tag.
[Reproduction instructions](REPRODUCE.md#build-and-prove-the-checker)
explain how to compare it with a new HOL Light run.

[`holtrace-goals-v3`](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v3)
keeps the previous 1,024-frame engine and the split search process.
[`holtrace-goals-v2`](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v2)
and its [separate reading copy](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v2-sources)
remain available for the earlier launcher.

[`holtrace-goals-v1`](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v1)
pins the first version with both modes, ordinary pruning and support
for declarations used only in the goals file. The tag points to
`138acc6d6ac105af20cdcab8fb96870e7150dd67`. It includes the
[clean replay](benchmark/prove-holtrace-goals-sheet.txt) and
[native audits](benchmark/holtrace-goals-sheet.txt). To keep it next to
your current checkout, run

```sh
git fetch origin tag holtrace-goals-v1
git worktree add --detach ../holtrace-goals-v1 holtrace-goals-v1
make -C ../holtrace-goals-v1 test-holtrace-goals
```

Read `MANY.md` and `SOUNDNESS.md` in that checkout for the v1 proof.
The v2 executable matches the [builder and scan build](benchmark/holtrace-goals-deck.txt)
at `6dd658b` byte for byte on this host. Earlier timing tables below
use the original launchers, including the in-process search where measured.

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

In the [v1 entry audit](benchmark/holtrace-goals-sheet.txt) the
test overwrote the scratch length with all ones before the first
instruction. The scan read the 2,032,863,302 proof bytes and produced
62,654 bytes of declarations, exactly matching a separate scan.
The 1,392-byte appendix was outside the scanned region. The same
audit covers both real-number exports and the small coin example.

The [earlier native log](benchmark/holtrace-goals-cases.txt) records both
Fermat checks, the changed request and the same two short requests on
`prime.50`, `hol_lib.50` and `multi.50`. To repeat the library examples
with the reference exports from `make reference`, run

```sh
for f in prime hol_lib multi; do
  build/holtrace-goals --expect 2 tests/goals.50 "build/$f.50" || exit 1
done
build/holtrace-goals --expect 1 tests/mono-goals.50 build/prime.50
```

## Can I use the ordinary pruner on the proof?

Yes. The pruner keeps a definition needed to read a later term but can
drop the theorem stating its defining equation. The default checker handles that case in streaming mode.
Use `make holtrace-goals` for new work. Two earlier builds remain
available for reproducing results. `make holtrace-goals-intro` uses
the same introduction-time engine with the earlier goals reader.
`make holtrace-goals-legacy` builds the original checker that compared
equations at publication. The published Fermat checker and its image
hash are unchanged.

```sh
make test-holtrace-goals
build/holtrace-goals --stream --expect 2 tests/requests-coin-goals.50 tests/requests-coin-proof.50
build/holtrace-goals --stream --expect 1 tests/pack-goals.50 tests/pack-pruned.50
build/holtrace-goals --stream --expect 1 tests/mono-goals.50 tests/mono-proof.50
```

The [coin proof](tests/requests-coin-proof.50) has no `D` record.
To reproduce it after `scripts/task-example.sh --multi`, run

```sh
build/holtrace-20261122/holtrace-prune COIN_INJECTIVE COIN_EVAL \
  <build/task-example/coin-proof.50 | cmp - tests/requests-coin-proof.50
```

The distinction is between introducing a symbol and publishing a
theorem about it.

* At `C` the engine checks the defining equation, including the name
  and type of the variable on the left. It compares that operand with
  the required definition before proceeding. No later `t` is needed.
* At `A` the engine checks the existence proof and installs the type
  and its two functions. The [proposer](src/echo_propose.cpp) can
  supply the representation law in a `D` record with its claim at the
  end of the appendix. The engine checks it against the entry installed
  by the original `A`. These extra laws follow every answer copy. They
  cannot supply an answer to a request.
* The [183-byte scan](src/sheet.S) copies the original proof's `C` and
  `A` records, including their line feeds, into scratch space. It sets
  the length before the reader starts. It stops before the appendix.
  The [reader](proof/sheet_test.ml) extracts the names. The proof
  engine independently checks the records and all their operands.

**A goals file may include definitions absent from the proof.** For
example, you can keep a library context in that file and prune the proof
to just the answers. In both modes every shared name must agree, even
if no request uses it. For a type declaration, any one of the type
name, abstraction function or representation function is enough to
require comparison of the whole definition. Constant and type names
occupy different namespaces. Every request must make sense in the
shared language. A proof cannot avoid a needed definition by leaving
it out. The standard symbols must have their standard meanings wherever
declared, even with zero requests.

For a small example, `pack-pruned.50` defines a type and has no requests.
`truth.50` does not define that type. Both calls below accept. The last
call asks about the type and fails.

```sh
build/holtrace-goals --general --expect 0 tests/pack-pruned.50 tests/truth.50
build/holtrace-goals --stream  --expect 0 tests/pack-pruned.50 tests/truth.50
build/holtrace-goals --stream  --expect 1 tests/pack-goals.50 tests/truth.50
```

Every answer still has to occur as an actual claim. If pruning drops
the answer itself, include its name among the pruner targets. Regenerate
hints when changing builds or inputs. [Regression tests](tests/goal-intro.py)
supply hints from an unrelated successful check to bypass the proposer's
name search and test the verified comparison directly.

### What does the declaration scan cost?

The extra pass over the 2.03 GB sparse Fermat proof now takes **0.46 s**
with AVX. That is about 1% of the time for a complete check with saved
hints. Keeping this pass lets the reader [check type names](#what-does-the-launcher-still-do)
that the engine's directory omits.

We first [timed the scan alone](benchmark/goals-scan.txt). Each run
used the scanner bytes from the corresponding build, followed by a
return to the test harness. An independent C loop compared the output
byte for byte. The scans kept 3,156 bytes from the library and 62,654
from Fermat. The figures are medians over all six orders on one core.

| Warm proof | Tagged v1 | Current, AVX off | Current, AVX on |
| --- | ---: | ---: | ---: |
| `hol_lib.50` | 79.6 ms | 105.6 ms | 8.83 ms |
| `fermat-sparse.50` | 3.72 s | 5.46 s | 0.46 s |

On Fermat the scan went from 0.55 to 4.42 GB/s. **The scalar fallback
got slower.** It revisits the probe eligibility checks in the byte loop.
The launcher uses this path on machines without AVX support or when
`HT_SCALAR` is set. [Guard-page tests](tests/sheet-scan.c) include every
possible byte after a newline at each position across two windows,
short tails and unterminated records.

We then measured **the entire streaming call** in [four alternating
pairs per file](benchmark/goals-deck.json) with AVX enabled. Each run
used the same saved hints for its input and checked both files from
scratch. The last column takes the median of the four time ratios
computed within pairs.

| Input and requests | Tagged v1 | Current | Current / v1 |
| --- | ---: | ---: | ---: |
| `hol_lib.50`, four real theorems | 8.23 s | 8.20 s | 0.987 |
| `fermat-sparse.50`, Fermat and `T` | 45.43 s | 42.55 s | 0.919 |

These are separate experiments on a shared Xeon Platinum 8173M, each
pinned to one core with warm input. Compare builds within the same
series. Both programs requested huge pages on Fermat only. We did
not measure coverage. Peak RSS there was 13.58 GiB for each build.
A single run **including search** before the pairs took 61.73 s for v1
and 57.65 s for the current build on Fermat, 8.04 s and 8.37 s on the
library. The two proposals for each input were byte-identical.

To repeat, use the [v1 worktree above](#which-revision-should-i-audit),
the [published proof](README.md#try-it-yourself) and Python 3.11 or
later. Choose available cores in place of 38 and 32. The first script
needs the v1 commit in the local Git history.

```sh
make reference holtrace-goals
taskset -c 38 benchmark/goals-scan.sh build/hol_lib.50 build/fermat-sparse.50
taskset -c 32 python3 benchmark/goals-sheet.py --v1 ../holtrace-goals-v1/build/holtrace-goals --fermat
```

A [separate comparison with `-intro`](benchmark/goals-deck-intro.json)
on the same shared host had much more variable timings. With saved
hints the current build took 85–108 s on Fermat. The four ratios
of current to `-intro` were 0.959, 1.068, 1.292 and 0.970 (median
1.019). The corresponding library ratios ranged from 0.679 to 0.994.
The proposals and inputs matched those in the v1 comparison. This
series does not resolve a small speed difference between the two
readers. To repeat it, run `make holtrace-goals-intro` in the current
checkout and omit `--v1` and its argument in the last command above.

### How did v1 compare with intro?

In [four alternating pairs per file](benchmark/goals-sheet.json)
v1 took about 4% longer on the reals and 13% longer on
Fermat with identical saved hints. These are end-to-end comparisons
of two builds, including the different programs for reading the goals.

| Input and requests | Earlier `-intro` | v1 | Median v1 / intro within pairs |
| --- | ---: | ---: | ---: |
| `hol_lib.50`, four real theorems | 7.67 s | 7.92 s | 1.040 |
| `fermat-sparse.50`, Fermat and `T` | 36.70 s | 41.48 s | 1.130 |

Times are medians on one Xeon Platinum 8173M core with warm input.
Other jobs shared the host. Both checkers requested huge pages on
Fermat only. We did not measure coverage. Peak RSS on Fermat was
13.58 GiB for each build. Each invocation checked both files in full.

As a separate check, v1 also accepted the original
3,915,837,298-byte pruned Fermat proof, including search for one request,
in [114.10 s](benchmark/holtrace-goals-sheet.txt) with huge pages requested.
This was a single run.

For each input in the table, both checkers also ran once **including search**.
The earlier and v1 builds respectively took 7.96 and 8.29 s on
the reals, and 52.06 and 55.59 s on Fermat. The [comparison script](benchmark/goals-sheet.py)
requires identical proposals and a successful verdict at the expected
count in every run. The [native log](benchmark/holtrace-goals-sheet.txt)
identifies the build. With Python 3.11 or later and the
[published proof](README.md#try-it-yourself), choose an available core
in place of 32 and run in the v1 checkout

```sh
make reference holtrace-goals holtrace-goals-intro
taskset -c 32 python3 benchmark/goals-sheet.py --fermat
```

### How did the earlier intro build perform?

The [native log](benchmark/holtrace-goals-intro.txt) includes entry
audits and [single-core runs](benchmark/goals-intro.py). On the
original pruned Fermat file the checker found and checked one request
in 102.00 s. On the published shorter proof it found and checked both
Fermat and `T` in 54.95 s. Both runs requested huge pages and include
the search. They are individual observations on different inputs.
Running the stock pruner again left the original Fermat file unchanged.
The coin and subset examples exercise the missing `D` case directly.

To repeat the small measurements, including a proof pruned to the four
real theorems below, run

```sh
make reference holtrace-goals-intro
python3 benchmark/goals-intro.py
```

The [clean replay](benchmark/prove-holtrace-goals-intro.txt) of the
[machine theorem](proof/goals_machine.ml) covers both modes of this
build. See [the reproduction commands](#how-do-i-reproduce-the-proof).

## Can I ask about a type I defined?

Yes. The [goals session](tests/coin-goals.ml) and [proof session](tests/coin-proof.ml)
each introduce `htcoin` as a copy of the Booleans. One request asks
whether `dest_htcoin` is injective. The other asks whether applying
`dest_htcoin` and then `mk_htcoin` to a function's result recovers that
result. The proof gives the answers in reverse order, with different
binders and a different type variable. Force streaming on this small file.

```sh
make holtrace-goals
build/holtrace-goals --stream --expect 2 tests/requests-coin-goals.50 tests/stream-coin.50
```

The [native checks](benchmark/holtrace-goals-types.txt) include an
acceptance with saved hints, two corruptions of the type check and
a mismatch in the proof itself. The [proof](tests/stream-coin.50)
retains the equation for the representation function and the nine
basis equations. To rebuild both inputs with
the [export tools](REQUESTS.md#can-i-export-the-goals-and-proof-independently),
run the following from the root of the repository.

```sh
scripts/task-example.sh --multi
build/holtrace-20261122/holtrace-prune COIN_INJECTIVE COIN_EVAL \
  <build/task-example/coin-goals.50 | cmp - tests/requests-coin-goals.50
work=$(mktemp -d build/coin.XXXXXX)
python3 scripts/coin-prune.py build/task-example/coin-proof.50 "$work/proof.50"
cmp "$work/proof.50" tests/stream-coin.50
```

## What about real numbers?

Here are [four requests written in HOL Light](tests/real-requests.ml).
They ask for commutativity of addition and multiplication, `0 + x = x`
and `0 ≤ abs x`. Each proof in that session is just `CHEAT_TAC`. We
exported the session and ran `holtrace-prune` on the four names.
Try the [resulting file](tests/real-requests.50) unchanged against
Bernstein's independently exported library.

```sh
make reference holtrace-goals
build/holtrace-goals --expect 4 tests/real-requests.50 build/hol_lib.50
```

It prints `accepted 4 requests`. The [test](tests/goals-reals.py)
finds the four answers at claims 231,065, 231,153, 231,213 and 270,240
(counting from one). Only the test looks at the theorem labels. Stock
pruning keeps the proofs needed to introduce the types, leaving 11,806
claims in the goals file. A [second export](tests/real-current.50)
of the same source with a newer HOL Light keeps 13,510 claims.
The [same four answers](benchmark/holtrace-goals-index.txt) work for
both exports, even though 24 constant equations in the newer one use
different binder names.

To see why the checker only compares shared definitions, keep the
goals file through the first request. Use the ordinary pruner to
keep just the proof that addition commutes.

```sh
sed '/^\/!REQUEST_REAL_ADD_SYM$/q' tests/real-requests.50 >build/ask-add.50
build/holtrace-20261122/holtrace-prune REAL_ADD_SYM <build/hol_lib.50 >build/real-add.50
build/holtrace-goals --expect 1 build/ask-add.50 build/real-add.50
python3 tests/goals-reals.py --one
```

The goals still define `COND`, `real_mul` and `real_abs`. The proof
omits all three. The earlier `-intro` build stopped at `COND`.
[Both v1 modes](benchmark/holtrace-goals-sheet.txt) accept the
single request. The test also presents the same answer hints with
all four requests and checks that the reader rejects them.

On one core the complete `real-requests.50` command above took
**8.56 s** with the indexed reader, down from 71.15 s on the previous
build. Peak RSS fell from 2.07 GiB to 0.78 GiB. Those are median times
and maximum RSS across [four alternating pairs](benchmark/goals-index.json),
including fresh search and checking both files. The median of the four
within-pair speedups was 8.44×. Four more runs of the indexed checker
on `real-current.50` took a median 9.55 s. Both programs read warm
files on one Xeon Platinum 8173M core with other jobs on the machine.
To repeat the
[measurement](benchmark/goals-index.py) from a checkout with the
earlier revision available, use an available CPU in place of 18.

```sh
prior=$(mktemp -d)
git archive 955329af2e87681e2e2690aeff033c94c38a2f2c | tar -x -C "$prior"
make -C "$prior" holtrace-goals
taskset -c 18 python3 benchmark/goals-index.py "$prior/build/holtrace-goals"
```

The proof introduces six extra types before `nadd`. These are the
internal numbers used by the checker, in decimal.

| Operator | Pruned goals | `hol_lib.50` |
|---|---:|---:|
| `prod` | 1 | 1 |
| `num` | 2 | 2 |
| `nadd` | 5 | 11 |
| `hreal` | 6 | 12 |
| `real` | 7 | 13 |

You can use either file with `build/prime.50`, where the numbers
already agree, and `build/multi.50`, where they differ.
To try the later export and check the four positions in `hol_lib.50`,
run the following. Both tests also try a deliberately wrong answer.

```sh
build/holtrace-goals --expect 4 tests/real-current.50 build/hol_lib.50
python3 tests/goals-reals.py --stock
python3 tests/goals-reals.py --current
```

To re-export the goals, install the [build dependencies](REPRODUCE.md)
and run

```sh
make setup
scripts/real-requests.sh
cmp build/real-requests.50 tests/real-requests.50
scripts/real-requests.sh --current
cmp build/real-current.50 tests/real-current.50
```

The [script](scripts/real-requests.sh) uses a separate HOL Light
[3.1.0 checkout](https://github.com/jrh13/hol-light/tree/37af947830f04a0dbd68b141b8148b63ae7c313c)
by default. `--current` selects the [pinned revision used for the
machine proof](https://github.com/jrh13/hol-light/tree/18bf208633d206f69a63d7691630ed5ade0626fb).
Both exports build in temporary directories. Use fresh binder
names for the requests themselves. With identical names the exporter's
theorem sharing can reuse a library proof and leave no new `X`. Always
use `--expect` when you know how many statements you meant to ask for.

### Can I use smaller goals files?

Yes. The [extracted specification](tests/real-goals.50) asks for
commutativity of addition and multiplication, `0 + x = x` and
`0 ≤ abs x`. It also asks for the eleven nonemptiness witnesses used
to introduce types through `real`, giving **15 requests**. The second
file has to prove them all. The same specification works on two
different library exports.

```sh
make reference holtrace-goals
build/holtrace-goals --stream --expect 15 tests/real-goals.50 build/hol_lib.50
build/holtrace-goals --stream --expect 15 tests/real-goals.50 build/multi.50
build/holtrace-goals --stream --expect 9 tests/real-prime-goals.50 build/prime.50
build/holtrace-goals --expect 9 tests/real-prime-goals.50 build/hol_lib.50
python3 tests/goals-reals.py
```

The [extraction script](scripts/real-goals.py) takes the four statements
from `hol_lib.50`, replaces their proofs and the witness proofs with `X`
requests and runs the stock pruner. The [smaller specification](tests/real-prime-goals.50)
comes from `prime.50`, where only five types have been introduced by
the time `real` appears. All nine requests also pass on `hol_lib.50`.
Changing the proposed number of `real` to that of `hreal` fails.

These are requests **extracted from the library**. Review the
statements and definitions in the goals file. The theorem starts
with those bytes. The [test](tests/goals-reals.py) rebuilds the two
files and compares the answer positions against the original labels
and type definitions. It also redirects the last answer to the proof
of commutativity of multiplication and requires rejection. The
[run log](benchmark/holtrace-goals-order.txt) records every answer.

The number of requests is a poor guide to the cost of the goals pass.
The [entry audit](tests/goals-entry.py) measured these three passes
with the [earlier indexed reader](benchmark/goals-index.txt)
against the same `hol_lib.50`. Each includes checking the specification,
comparison words and appendix. The measurements exclude searching and
running the proof engine.

| Goals file | Requests | VM instructions | Pair storage | Time in GDB |
|---|---:|---:|---:|---:|
| Stock-pruned `real-requests.50`, type witnesses proved in the file | 4 | 1,347,468,428 | 472,805,232 bytes | 7.039 s |
| Stock-pruned `real-current.50`, later HOL Light | 4 | 1,542,779,345 | 552,138,352 bytes | 8.877 s |
| Extracted `real-prime-goals.50`, type witnesses requested | 9 | 36,094,442 | 22,750,128 bytes | 0.191 s |

All three fit the small-file limits of 1 GiB and 10 billion instructions.
The [previous pass](benchmark/holtrace-goals-order.txt) over
`real-requests.50` took 11.50 billion VM instructions, 1.85 GB of pair
storage and 64.835 s. The [new measurements](benchmark/goals-index.txt)
show length and lookup for terms and theorem bodies falling from
[73.29%](benchmark/goals-vm.txt) to 5.43% of instructions. Pair storage
excludes the stack and the proof engine. Each time here is one GDB run.

### Why did the INT_NEG_0 files run out of memory?

[Bernstein's files](https://hol-light.zulipchat.com/#narrow/channel/471469-general/topic/Verified.20HOLTrace.20checker/near/657191693)
are valid. Search found the one requested theorem at claim 81,041 of
81,041. The v4 reader ran out of space while checking the goals file,
before the proof engine started. Giving it more space and instructions
let it accept both files unchanged. On `main` the same files pass with
the original defaults.

The goals file stores 155,606 terms. An application can refer to an
earlier term twice. Unfolding both references each time can turn a
short list of terms into an exponentially large tree. The old reader
repeated type and scope checks down those trees. Its virtual machine
allocates immutable 16-byte pairs and keeps even temporary ones until
the call ends. Three procedures for constructing type identifiers,
substituting types and recognizing type operators accounted for 80% of
the pair bytes in this run.

| Both files unchanged | v4 reader with larger limits | New reader at defaults |
|---|---:|---:|
| Reader pair bytes | 39,114,941,376 | 1,796,538,944 |
| Reader instructions | 127,496,875,906 | 2,345,873,363 |
| Peak RSS | 36.48 GiB | 1.73 GiB |
| Whole check, two runs on one core | 622.18 and 621.21 s | 12.51 and 12.86 s |

[`HT_READER_LOCAL`](proof/reader_local.ml) proves equality with
`ht_read_spec` for every byte string. Once a term enters the archive,
we know it is well typed and uses only available symbols. That stays
true when the language grows. For a new application we check the
argument and result types. For a binder we check that it really is a
variable. We still check every inference, including substitutions,
and every claim. [A regression test](tests/requests-many.py) doubles
the uses of a variable twenty times and fits in 4 MiB.

The [run log](benchmark/goals-local.txt) gives the downloads, hashes,
commands and allocation counts. Pair bytes exclude the operand stack
and proof engine. Peak RSS and wall time cover the whole check,
including search. Substitution still builds comparison terms and can
unfold shared subterms. There is no linear space bound here.

### Why use a separate reader for the goals?

The goals file can serve just as a specification. For that use
[`holtrace-statements`](STATEMENTS.md) on `main`. Both commands read
the declarations and all requests from the original bytes. Only
`holtrace-goals` promises a valid replay of the first file with its own
postulates. Both check every proof file.

A goals file can introduce any number of extra `X` records. The reader
must remember their statements and count every occurrence. The fast
proof engine only admits the three standard axioms and checks a final
target. The [default checker](#can-i-use-the-ordinary-pruner-on-the-proof)
also handles omitted declaration claims in the proof.

### Does looking up an old theorem get slower as the file grows?

The [reader](proof/reader_table.ml) uses skew binary random access lists
for types, terms and theorems. Each tree holds 1, 3, 7, 15, … entries.
Adding a record takes constant time. If the first two trees have equal
size, make them the children of a new root. Otherwise add a leaf.
Only the first two trees can have the same size, so even the oldest
reference takes logarithmically many steps. At a proof boundary the
[export pass](proof/reader_series.ml) visits each node once, preserving
the order in which the next file sees the theorems.

Here is a stress test with 80,000 claims. After one reflexivity every
step repeats either the latest theorem or the first. In the goals
column we supply an empty proof. In the proof column we supply an
empty specification, so the reader also has to export the results.

| Reference | As goals, old → new | As proof, old → new |
|---|---:|---:|
| Latest | 1.80 → 1.76 s | 5.47 → 1.82 s |
| First | 9.37 → 2.37 s | 13.46 → 2.44 s |

These are means of [two runs per cell](benchmark/goals-archive.json)
in opposite orders on one shared-host core. The maximum RSS across
all cases went from 209,780 to 211,564 KiB. At 40,000 claims the new
first-reference proof took 1.20 s. The test isolates archive access.
Other work, including matching terms and searching declarations, can
still depend on the input. [Reproduce](benchmark/goals-archive.py)
with the old executable from `make holtrace-goals` at
[`1fea51b`](https://github.com/JUrban/verified-holtrace/tree/1fea51b)
and the new one at [`6c202cb`](https://github.com/JUrban/verified-holtrace/tree/6c202cb).

```sh
taskset -c 28 python3 benchmark/goals-archive.py /path/to/old/build/holtrace-goals
```

We [repeated the comparison](benchmark/goals-archive-intro.json) with
`holtrace-goals-intro` at [`a0a51cc`](https://github.com/JUrban/verified-holtrace/tree/a0a51cc).
With 80,000 claims, proof times fell from 5.56 to 1.91 s for the
latest reference and from 13.41 to 2.38 s for the first. Reading the
same files as goals took 1.82 and 9.45 s before, 1.89 and 2.45 s
after. To measure this version, add `build/holtrace-goals-intro` as
the second path in the command above.

The reader still stores the lengths of all three archives.
It also [looks up constants and type operators](proof/reader_scope.ml)
directly in the declaration history. Both routes use these changes.
In streaming mode the large proof uses the separate native engine.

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
all 52,629,113 original claims and the first copy. The
[v1 build](benchmark/holtrace-goals-sheet.txt) reproduced both
the acceptance and the rejection.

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

On [Bernstein's ATG Fermat trace](ATG.md#does-the-published-atg-trace-pass)
with one independent Fermat request, the search process took **8.93 s
of 32.18 s (27.7%)**. The [timings](benchmark/atg-search.json) include
the whole search process, from launch to delivery of the hints and exit.

On the published `fermat-sparse.50`, saving and reusing a 16,893-byte
hint file cut about 14–16 seconds from each subsequent two-request check.
With hints the two-request command took 6–8% longer than the fixed
Fermat task. All three commands checked the whole proof on every run.

| What the command checked | No page advice | Huge pages requested |
|---|---:|---:|
| `verified-holtrace fermat`, built-in Fermat task | 44.37 s | 42.71 s |
| `holtrace-goals --hints`, Fermat and `T` | 47.70 s | 45.27 s |
| `holtrace-goals`, same requests with search | 61.53 s | 61.00 s |

These are [medians of three runs per cell](benchmark/holtrace-goals-index.json)
at [`c13f912`](https://github.com/JUrban/verified-holtrace/tree/c13f912).
We rotated the three commands on one core of a Xeon Platinum
8173M with a warm input. Other jobs shared the host. Compare within a
column. We did not measure actual huge-page coverage here. Peak RSS
across the six runs per command was 11.61, 13.57 and 13.58 GiB
respectively. Both two-request runs include copying the proof, checking
the goals file and checking the 817-byte appendix. The built-in task
reads the proof directly. A [separate entry audit](benchmark/holtrace-goals-index.txt)
timed the goals pass alone at 0.750 s. At this scale witness search
costs much more than checking the short specification. The built-in
task itself varied across the [earlier series](benchmark/holtrace-goals-types.json)
and this one. Comparing their times cannot isolate the effect of indexing.
To repeat the [experiment](benchmark/holtrace-goals.py)
use Python 3.11 or later and choose an available CPU in place of 19.

```sh
make holtrace-goals
taskset -c 19 python3 benchmark/holtrace-goals.py >build/timings.json
```

## Which files fit?

For the [ATG Fermat proof](ATG.md), use `make holtrace-goals`
and `build/holtrace-goals --stream`. The default now has 65,536 frames
for binder projection. [Stack and visit limits](LIMITS.md) can be
set in a separate proof build. `make holtrace-goals-small` builds the earlier
1,024-frame engine in `build/holtrace-goals-small`. To identify
a stack or traversal limit in the default streaming engine, use
`make diagnose-goals` and `build/diagnose-goals` with the same arguments.
For the smaller build, use `make diagnose-goals-small` and
`build/diagnose-goals-small`. A [separate retry
build](LIMITS.md#can-i-retry-without-the-visit-limits) on `main` has
2,097,152 frames and removes the six visit limits and the projection
budget. The diagnostic targets the default engine.

| Mode | Automatic choice | Scope |
|---|---|---|
| `--general` | Several proofs, or one of at most 128 KiB | Small traces, [ordered imports](REQUESTS.md), arbitrary type names and pruned declarations. The proofs use the same indexed reader as the goals. |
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

* The VM reads the goals and the proposed comparisons and
  appendix. `--mib` and `--ticks` limit that evaluator. Defaults are
  1,024 MiB and 10 billion instructions. For streaming **goals** larger
  than 128 KiB, the launcher allows 4 GiB and 50 billion instructions
  per started 4 MiB of goals, up to 64 GiB and 800 billion instructions.
  Proof length does not affect these limits. Either flag overrides
  its own default. The proof stage has its own work stack and visit
  budgets. The [unpruned library tests](benchmark/goals-local.txt)
  include 44.8 and 82.1 MB goals files checked against their library
  prefixes. Both passed without tuning.
  Only touched pages cost physical memory, but a large export can use
  tens of GiB. Set a smaller cap when resources are limited.
* [Only shared declarations](#can-i-use-the-ordinary-pruner-on-the-proof)
  enter the comparison. A request using an absent symbol fails.
  [Pruning the goals file](REQUESTS.md#can-i-export-the-goals-and-proof-independently)
  is optional and can reduce the cost of reading it. Check the request
  count if pruning can drop any of your requests.
* Shared type operators need the same name and definition. Their order
  of introduction can differ. `prod` and `num` have reserved numbers 1
  and 2. For any other new operator the number is three plus the count
  of earlier type introductions in that file. Shared declarations may
  rename bound term variables in constant bodies and subset predicates.
  Free variables, type variables and other declaration fields must still
  match after renumbering in streaming mode. General mode also handles
  [generated type parameters](proof/request_names.ml) when comparing
  the specification with the proof history. Its merge of declarations
  between proof files is unchanged.
* Allow address space for a 60 GiB sparse mapping, the goals evaluator,
  input, a contiguous copy of the proof with its appendix and scratch
  space the size of the original proof. The scan writes only the selected
  records into scratch. Only pages
  actually touched need physical backing. `--huge-pages` requests
  transparent huge pages for the streaming store.

Use [`build/check`](GOALS.md) if you need its label checks, location
report or more general treatment of shared definitions on large traces.
Its C++ interpretation of the goals lies outside its machine theorem.

## Which process reads my proof?

`make holtrace-goals` builds a loader and a search companion. Keep them
together in a trusted directory. The [C loader](src/echo_launch.c)
opens the input files, calls the proved code and reports the verdict.

| Command | Does it start `holtrace-goals-search`? |
|---|---|
| General mode, including several proof files | No |
| Streaming with `--hints FILE` | No |
| Automatic streaming without hints, `--stream` without hints, or `--save-hints FILE` | Yes |

For search, the [loader](src/echo_spawn.h) locates the companion next
to the running executable via `/proc/self/exe`. It passes the same two
open read-only files, so the search never needs to reopen their paths.
The [companion](src/echo_search.c) runs the [C++ search](src/echo_propose.cpp)
in its own address space. It writes [`HTECHO01` bytes](src/echo_hints.h)
to a pipe. The parent drains the pipe, waits for successful exit and uses
the same decoder as `--hints`. The child has exited before the proved
call starts. Automatic search creates no temporary hint files.

Only the parent's stdout reports acceptance. Child output on either
standard channel goes to the pipe. A successful child exit by itself
proves nothing. The parent rejects malformed hints with exit 100. A
missing helper or a search killed by a signal gives exit 111. There is
no retry inside the checker. A normal failure to find answers gives
exit 100. As before, `--save-hints` can create a file before the
verdict. Check the command's exit status.

**Automatic search needs Linux seccomp filtering.** After mapping the
files the companion closes both input descriptors and installs a
[system call filter](src/echo_filter.h) before parsing. It can allocate
memory and write to the pipe. It cannot open files or create processes.
If setup fails or the filter stops the search, the parent exits 111.
There is no unfiltered retry. General mode and `--hints` need no filter.

The filter sets no time or memory limit. Keep the inputs and programs
immutable throughout a run. The parent still parses hint lengths and
locates declaration names for the engine. See [the trust boundary and
allowed calls](SOUNDNESS.md#where-does-automatic-search-run) and
[process tests](benchmark/holtrace-goals-v3.txt).

The new and v2 loaders produced identical hints on the coin and real
examples, including an 80,064-byte proposal. Each read the other's file
and checked both inputs again.

This split applies to the default `build/holtrace-goals`. The v2 tag,
`-intro` and `-legacy` retain the original in-process search.

## Why is a hint safe?

The [search](src/echo_propose.cpp) proposes an ordinary HOLTrace
appendix. Each witness says to repeat a numbered theorem with an empty
substitution (`S`), then claim its conclusion with no hypotheses (`t!`).
It redeclares the necessary syntax using negative references local to
the appendix. One fixed reflexivity at the end supplies the engine's
final target. It never answers a request. The original `holtrace-goals-legacy`
uses the published 26,621-byte engine. The default checker has a separate
engine of the same size.

The [goals program](proof/sheet_test.ml) reads the original specification,
the copied declarations, the boundary byte, the appendix and the
comparison words. It restricts the allowed instructions and compares
the proposed answers with the requests up to alpha and an injective
renaming of type variables. The fast engine reads the original proof and
those exact appendix bytes in one pass. It checks every step, the
declarations, the axiom policy and the fixed final reflexivity.

In the combined build, copied equations can [suggest alternate binder
names](proof/goals_basis.ml) for any shared declaration. The reader
checks that every occurrence still refers to the same binder and that
types and free names have stayed the same. The [guard](proof/echo_probe.ml)
also checks the independent basis. The engine requires an exact match
to the selected declaration. Regenerate saved hints when a change to
either file calls for another equation copy.
[Tests](tests/goal-route.py) distinguish a renamed binder from two
quantified variables collapsed into one. [Other cases](tests/requests-many.py)
include a forged proof step, an open theorem, a nonempty substitution
and a bad inference after the answers.

If the files number types differently, the proposer adds a list of
swaps at the start of the appendix. For instance `a%7-D` suggests
swapping 7 with 13 (base 32). These are ordinary unused type-variable
records in the proof. The [goals pass](proof/sheet_test.ml) reads the
suggestions, checks that their composition fixes `ind` and applies it to
the requested statements and declarations. A sequence of swaps cannot
merge two operators. It can still give the wrong correspondence, so
the checker verifies both names and definitions in the proof.

For types beyond `prod` and `num` the engine's equation comparison
identifies an operator by number. Its name is missing from those words.
The [combined test](proof/sheet_test.ml) also requires a short sequence
of ordinary syntax records for that operator. In the coin example the
preceding type is `bool`.

```text
b0htcoin
b2-1-2 fun
c-1 dest_htcoin
```

These lines build `htcoin`, then `htcoin -> bool`, then cite `dest_htcoin`
at that type. The engine checks the citation in the proof's own table.
The representation function must have the pinned operator as its domain.
The [proof of identification](proof/echo_identify.ml) uses this to tie
the spelling to the number, even with no requests. The [box test](tests/goal-route.py)
gives one type the right number and another the right name. The proof is
valid on its own and fails against the specification.

## What should I read in the proof?

The [specialization](scripts/catalog.patch) applies after
[the intro changes](scripts/intro.patch) in the private proof tree.
The implementation links below follow the development files before
specialization. For the exact v4 definitions, follow [the checklist](ENTRY.md)
or browse [the specialized tree](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4/audit).

1. [`HT_GOALS_FLAT_MACHINE`](proof/goals_flat.ml) says the call returns
   from the [initial layout](ENTRY.md). `HT_GOALS_FLAT_ENTRY` proves the
   premise of [`HT_GOALS_CHECKER`](proof/goals_machine.ml).
   A nonzero verdict gives the count and [`ht_requests_proved`](proof/request_answer.ml).
   This includes agreement on shared definitions and derivability of
   every request without hypotheses. Zero promises nothing.
2. [`HT_DECK_CODE`](proof/deck.ml) builds the descriptors.
   [`HT_SHEET_CODE`](proof/sheet_code.ml) proves the scan on arbitrary
   bytes. [`HT_SHEET_ALL`](proof/sheet_rows.ml) accounts for every
   installed name on a successful run. [`HT_SHEET_TRANSPORT`](proof/sheet_transfer.ml)
   proves the selected list is exactly `ht_shared` in the final theory.
   [`HT_REQUESTS_MACHINE_HISTORY`](proof/rq_machine.ml) gives witnesses
   in a series of small proofs. In the streaming mode,
   [`HT_ARENA_ENTRY_MACHINE`](proof/reserve_entry.ml) gives
   [`ht_echo_result`](proof/goals_sound.ml), including witnesses in
   the **original** proof. Both results cover every proof claim.
3. [`HT_ECHO_ROWS`](proof/echo_copy.ml) follows even a chain of copied
   theorems back to the original archive. The [prefix proof](proof/echo_prefix.ml)
   splits at the checked line boundary. The appendix cannot install
   a declaration or an axiom.
4. [`HT_OP_DERIVES` and `HT_OP_THEORY`](proof/operator_plain.ml)
   transport derivations and theory extensions under operator renaming.
   [`HT_MOVE_AGREE`, `HT_MOVE_THEORY` and `HT_MOVE_PROOF`](proof/operator_transfer.ml)
   undo the swaps, so the final statement refers to the goals as written.
5. [`HT_REBIND_PROOF` and `HT_REBIND_THEORY`](proof/binder_entry.ml)
   justify [using the goals file's binder names](proof/binder_stream.ml)
   in the final theory, including in the proofs that subsets are nonempty.
   [`HT_BINDER_HISTORY`](proof/binder_general.ml) does the corresponding
   work for ordered proof files.
6. [`HT_BLOCK_READER`](proof/reader_table.ml) implements `ht_read_spec`
   with indexed archives. [`HT_READER_LOCAL`](proof/reader_local.ml)
   uses the archive invariant to avoid rechecking whole subtrees.
   [`HT_ECHO_FRONT`](proof/echo_program.ml)
   and [`RQ_PROGRAM`](proof/rq_program.ml)
   check both instruction tables. [The build script](scripts/wide.py)
   selects [the streaming test](proof/sheet_test.ml), `src/sheet.inc` and
   `src/intro_general.inc` in the private tree for `--sheet`.
7. [`HT_MAPPED_ENTRY`](proof/arena_layout.ml) derives the internal
   layout from the external buffers and mapping. The [memory proof](proof/reserve_entry.ml)
   shows what survives the first stage. The [arena proof](proof/reserve_machine.ml)
   connects the [assembly builder](src/reserve.S) to the published starter
   and the streaming machine theorem.

For the earlier `-intro` build, read the [goals test](proof/intro_test.ml) with
the [coverage condition](proof/intro_cover.ml). [`HT_INTRO_NAMES`](proof/intro_names.ml)
relates a checked prefix of the manifest to the declarations actually
installed. [`HT_LAW_END` and `HT_ECHO_ROWS`](proof/intro_front.ml)
separate witness copies from the later representation laws. The
[changes to the engine proofs](scripts/intro.patch) apply to the
private tree produced by [the build script](scripts/intro.py).
Look for `HT_AN_FETCH_C` and `HT_TD_C_HANDLER` there to follow the
operand from the definition record into the comparison. The intro
build uses `src/intro.inc` and `src/intro_general.inc`.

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

To audit the streaming layout, start with [`ht_goals_flat`](proof/goals_flat.ml)
and [the register and memory tables](ENTRY.md).
The caller supplies the original proof length in `R14`, the combined
length in `R12` and the engine's descriptor block in `RBP`.
The first slot at `RDI` gives the goals file. The rest of the mapping
can hold arbitrary bytes. With `n` required declaration comparisons,
the [173-byte builder](src/deck.S) sets up `6+n` more slots and the
reader's input count. One slot covers the last proof byte and the
appendix. One points just beyond the table to declaration scratch.
The other slots cover the final goal, the three permitted axioms and
the comparisons. The builder doubles the halfword counts for these
byte views. The [scan](proof/sheet_entry.ml) sets the scratch length.

The launcher sets `R15` to enable the 128-bit AVX probe only when the
CPU and OS support AVX. Set `HT_SCALAR=1` to disable it. Either choice
is covered by the same proof in the x86 model. The probe checks for LF
followed by `A` or `C` in both alignments. When at least 17 bytes remain
and all 16 comparisons miss, it skips 16 bytes. Otherwise the scalar
code handles the next byte. It always copies declaration lines byte by byte.

Why keep the scan? The engine's checked name directory includes constants
and the two conversion functions for each subset type. It omits the
type operator name. A proof could reuse just that name with different
conversion functions. The [test](tests/goal-intro.py) requires rejection
even when no answer mentions the type. Moving the reader after the engine
would still require a checked source for those names.

The caller supplies disjoint scratch space in the same mapping.
[`HT_FLAT_DECK`](proof/goals_flat.ml) proves the nested
[builder](proof/deck_entry.ml) and [scan](proof/sheet_entry.ml)
obligations using the initial addresses and the [write bounds](proof/goals_frame.ml).
The loader has no obligation to predict either stage's output.
The engine checks the proposed name directory against the declarations.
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
[initial layout](ENTRY.md). It does not prove
Linux mapping success, the ABI adapter or the printed message. Search
quality can affect acceptance. No successful theorem or declaration
comparison is assumed at entry.

The earlier [intro launcher](src/reserve_launch.h) also passes the manifest
name slices to the first stage. Its descriptor for a zero-filled
buffer encodes the number of names by its length. The loader must
point both stages at the same slices. The [intro entry audit](benchmark/holtrace-goals-intro.txt)
checks that agreement, the two VM programs and the distinct engine
image. On the published Fermat proof it checked a 1,392-byte appendix
for two requests, including the representation laws.

The [v4 entry audits](benchmark/holtrace-goals-v4.txt) check the
original input bytes, table, zero ranges and separation of the output
area before the builder runs. They then overwrite the count and every
descriptor after the first.
On sparse Fermat with two requests, the GDB test found 32 reconstructed
descriptors, the expected 62,654 bytes of declarations and 30 comparison
vectors. Both modes reported the expected count. The tests also
exercise the scalar path on a small input. In a [separate eight-request
run](benchmark/holtrace-goals-deck.txt) the checker rejected a substitution of the proof of distributivity
for that of associativity after claim 52,629,114.

We tested the legacy layout [on the running binary](benchmark/holtrace-goals-index.txt).
At `rq_check` the [GDB test](tests/goals-entry.py) compared all
2,032,863,302 proof bytes with the original Fermat file, checked the
817-byte appendix separately, matched 30 shared vectors and read back
the initial zeros. The engine entry test found 3,603 name rows and 61
disjoint regions after startup. Both the return registers and the
launcher reported two requests.

To run the current entry audits on Linux with GDB and the published
proof, use

```sh
make test-holtrace-goals-entry
python3 tests/goals-entry.py --coin
# With hol_lib.50 from make reference
python3 tests/goals-entry.py --reals
python3 tests/goals-entry.py --current
python3 tests/goals-entry.py --fermat
```

## How do I reproduce the proof?

Use a checkout with the [proof dependencies](REPRODUCE.md#build-and-prove-the-checker)
and GNU `patch`. The image audit checks the descriptor builder, the scan,
their fall-through to the runtime, both tables, the memory setup, relay
and introduction-time engine.
The last command starts HOL Light from scratch.

```sh
make test-holtrace-goals
python3 scripts/check-requests-image.py --goals
make prove-holtrace-goals
```

The [v4 replay](benchmark/prove-holtrace-goals-v4.txt) at
[`ca6f7b9`](https://github.com/JUrban/verified-holtrace/tree/ca6f7b9)
finished in 1 h 2 min 19 s without checkpoints. It covers the new default,
including the larger stack in the call contract.
See the [manifest comparison](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4/audit#how-do-i-compare-a-replay)
for the generated proof modules and both versions of the instruction table.

The [v3 replay](benchmark/prove-holtrace-goals-v3.txt) at
[`cc3bca6`](https://github.com/JUrban/verified-holtrace/tree/cc3bca6)
finished in 1 h 1 min 4 s without checkpoints. Its 162 audited statements
and 173 selected definitions matched v2 after normalizing generated
type variables.

The [v2 proof replay](benchmark/prove-holtrace-goals-flat.txt) at
[`0c034e8`](https://github.com/JUrban/verified-holtrace/tree/0c034e8)
finished in 57 min 26 s with `HOLTRACE_GOALS_CHECKED`. All 162
audited theorems and 173 selected definitions matched the incremental
run. The previous 106 statements and 130 definitions also matched.
This run includes the [concrete layouts](proof/goals_example.ml).

The [builder replay](benchmark/prove-holtrace-goals-deck.txt) from a
`git archive` of [`6dd658b`](https://github.com/JUrban/verified-holtrace/tree/6dd658b)
finished in 1 h 17 min 32 s with `HOLTRACE_GOALS_CHECKED`. It used
no checkpoints. All 106 audited theorem statements and 130 selected
definitions matched the incremental replay after normalizing generated
type-variable names. The linked components matched a [separate native
build](benchmark/holtrace-goals-deck.txt). Compared with v1, the
streaming [entry conditions](proof/deck_entry.ml) have changed. The
return condition and its [guarantee about the requests in the original
files](proof/request_answer.ml) are the same.

For the tagged v1 build, the [clean replay](benchmark/prove-holtrace-goals-sheet.txt) at
[`c7f2e7e`](https://github.com/JUrban/verified-holtrace/tree/c7f2e7e)
passed in 1 hour 22 seconds with `HOLTRACE_GOALS_CHECKED`. It includes
the scan, both instruction tables and the engine. All 100 audited
statements and 116 selected definitions matched the incremental run,
allowing for fresh type-variable numbers. The proof inputs matched
the [separate native build](benchmark/holtrace-goals-sheet.txt).
In v1, the caller provides the descriptor for the declaration buffer.
The current builder computes its address.

For the preceding build use `make test-holtrace-goals-intro` and `make prove-holtrace-goals-intro`.

The [clean replay](benchmark/prove-holtrace-goals-intro.txt) at
[`a0a51cc`](https://github.com/JUrban/verified-holtrace/tree/a0a51cc)
passed in 55 minutes 13 seconds. All 92 audited theorem statements
and 103 selected definitions matched the incremental run, allowing
for fresh type-variable numbers. The proof inputs matched a separate
native build on the engine, runtime, relay, memory setup and both
instruction tables. The printed `HT_GOALS_CHECKER` and
`ht_requests_proved` still match the preceding version. The
underlying `ht_mapped_entry` now includes the manifest names among
the first stage's inputs.

For the original combined build use `make test-holtrace-goals-legacy`,
`python3 scripts/check-requests-image.py --legacy` and
`make prove-holtrace-goals-legacy`.

The [clean replay of the tree archive](benchmark/prove-holtrace-goals-tree.txt)
at [`6c202cb`](https://github.com/JUrban/verified-holtrace/tree/6c202cb)
passed in 56 minutes 46 seconds without checkpoints. All 85 audited
theorem statements and 77 definitions matched the incremental run.
The two entry and return predicates, the checker theorem and the
statements about matching definitions, requests and proof history
also matched the previous clean run. A second fresh build supplied
the native image for byte comparison. See the [timings for old and
recent references](benchmark/goals-archive.json).

The [preceding clean replay](benchmark/prove-holtrace-goals-index.txt) at
[`23b4d67`](https://github.com/JUrban/verified-holtrace/tree/23b4d67)
passed in 58 minutes 38 seconds without checkpoints. All 79 audited
theorem statements and 74 definitions matched the incremental replay.
`HT_GOALS_CHECKER`, `ht_requests_proved`, `ht_same_language` and
`ht_definitions_agree` also matched the previous clean replay. The two
[tables at that revision](benchmark/holtrace-goals-index.txt) used 8,885
rows for streaming and 9,051 for general mode out of 9,467 each.
[Sharing repeated axiom data](proof/binder_rules.ml) by proved rewrites
made room for both the new checks and the indexes. The interpreter,
builder, relay and 26,621-byte engine are unchanged.

The [earlier clean replay](benchmark/prove-holtrace-goals-order.txt) of the
[operator-order revision](https://github.com/JUrban/verified-holtrace/tree/955329a)
passed in 54 minutes 57 seconds without checkpoints. All 65 audited
theorem statements and 52 definitions matched the incremental replay.
The statements of `HT_GOALS_CHECKER` and `ht_requests_proved` also
matched the previous clean replay. Its streaming program used
9,459 rows. Both tables, the shared
runtime, the builder, the relay and the published engine matched a
[separate native build](benchmark/holtrace-goals-order.txt). A clean
control replay of `requests-arena` passed in 51 minutes 43 seconds.

The [earlier clean replay](benchmark/prove-holtrace-goals-types.txt) of the
[type and mapping revision](https://github.com/JUrban/verified-holtrace/tree/fc0afb4)
passed in 52 minutes 8 seconds. Its executable hash matches the
[timed binary](benchmark/holtrace-goals-types.json). The [combined
replay at `61cc8c8`](benchmark/prove-holtrace-goals.txt) corresponds to
the [earlier timing series](benchmark/holtrace-goals.json).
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
