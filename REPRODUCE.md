# Rebuilding the proofs and repeating the experiments

This page covers the full development, including the HOL Light proof of
the checker, the export of the Fermat proof and its shortening. These
are long jobs. **To check a proof you need none of this.** Use the
[quickstart](README.md#try-it-yourself), which takes a few minutes.

[Build and prove the checker](#build-and-prove-the-checker) ·
[Check your own goals and replay the proof](MANY.md#how-do-i-reproduce-the-proof) ·
[Export the Fermat proof](#fermat) ·
[Make a single file](#single-file-conversion) ·
[Shorten it](#reproduce-a-shorter-native-proof) ·
[Work on the HOL Light proofs](#incremental-hol-light-sessions) ·
[Pinned sources](#source-lock)

## Build and prove the checker

Use x86-64 Linux. The tested host has Ubuntu 24.04, GCC 13.3, binutils 2.42, GNU Make, git, curl, tar, gzip, zstd, Python 3.12, GMP development headers, OCaml 4.14.1 with findlib, camlp5 8.02.01 and camlp-streams. Zarith builds locally. Use an ordinary user account and a path without spaces. The public baseline needs several GB of disk and about 6 GiB free memory. The FLT pipeline is larger.

```sh
make setup             # fetch pinned sources, build HOL Light and C, unpack public inputs
make test              # build, compare linked code and data, run regressions and fuzz
make checker           # build the linked executable
CPU=17 make test-checker test-checker-forms
make prove-checker     # fresh proof of the checker and linked entry
make test-checker-cosim # optional native x86 model comparison
```

Choose an available CPU in place of 17. `make prove-checker` creates a fresh `build/wide28-*` proof directory. Require successful exit and `TYPED_CHECKED` in the proof log. For a smaller test run `build/verified-holtrace prime build/prime.50`. For the full run, [prepare the single-file proof](#fermat) first.

```sh
CPU=17 make test-checker-entry
taskset -c 17 build/verified-holtrace fermat build/fermat-pruned.50
CPU=17 make bench-checker-base bench-checker-snapshot
```

The expected verdict is `accepted fermat statement with 26 declaration checks`. The [report](REPORT.md#reproduction) gives the artifact checks. For incremental work see [DMTCP](#incremental-hol-light-sessions). Earlier targets including `make prove` are documented in [HISTORY.md](HISTORY.md).

## Fermat

The full reference run succeeded. [Segment hashes and witnesses](benchmark/segments-20.json)
record the closed FLT conclusion, all three axioms and resolution of
122,200 imports. The [Candle replay](benchmark/candle/README.md#fermats-last-theorem)
used the same bytes. See [measurements and scope](RESULTS.md#linked-fermat-replays).

After setup, run `make fermat > build/fermat.log 2>&1` once from the repository root. This is a long-running experiment based on [Fermat's upstream driver](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/holtrace/README.md). It starts an instrumented HOL session, a C checker following completed segments, and a separate HOL replay. It then runs the independent Python link check with four workers. It uses a pool during setup and limits the run to CPUs 1–16. Each individual checker is single-threaded. On another CPU set, run `taskset -c <available-list> scripts/fermat.sh` with at most 16 CPUs. The script caps each process address space at 28 GiB. Keep total consumption below 80 GB. Use a fresh work directory for each run, e.g. `scripts/fermat.sh trial2` under `build/`. Set `HT_FILES=2` only for a shortened diagnostic run.

```sh
cat build/flt/run/pids
ps -C ocaml-hol -o pid,etime,pcpu,rss
tail build/flt/run/{seg.manifest,ccheck.txt,trace.log,replay.log}
tail build/fermat.log
python3 benchmark/segments.py >build/segments.json
# After the full pipeline succeeds
python3 benchmark/segments.py --final-log build/fermat.log >build/complete.json
```

Check the actual processes as well as the logs. The last open segment is incomplete until listed in the manifest. The full upstream result requires exit 0, the full `GOOD END` marker, every C check, cross-segment links and a replay matching the exact closed FLT statement under the three allowed axioms. Earlier theorems appear as axiom lines in later segments. Accepting individual segments in C cannot validate their dependencies.

### Single-file conversion

After a complete run, the optional [converter](benchmark/join-fermat.cpp)
produces one native HOLTrace proof. It uses a C++17 compiler and the
standard library. Run the following in sequence with enough disk for two
more traces. The C and HOL Light replay jobs can require tens of GiB.
The x86 adapter reserves sparse arrays. Allow at least 64 GiB of virtual
address space and see [measured resident sizes](RESULTS.md#single-file-fermat-proof).

```sh
CPU=18 make join-fermat      # build/joined.50
CPU=18 make prune-fermat     # build/fermat-pruned.50
CPU=17 make run-typed-pruned # single-core wide checker, fixed FLT target
CPU=17 make run-typed-joined # same executable on the unpruned file
CPU=17 make test-typed-entry # Linux/GDB test of the caller on the pruned file
CPU=17 make test-thp-entry   # check both optional Linux huge-page launchers
CPU=17 make bench-thp        # unmodified C, wide and compact with page advice
CPU=17 make bench-all-hints  # six orders, both C allocation variants and startup
CPU=17 make live-pruned      # offline lifetime analysis only
make test-counters           # Linux, report available process counters
CPU=17 make bench-reuse      # diagnostic reuse of named-key slots
CPU=19 make verify-full      # five fresh C checks of just the joined file
CPU=19 make verify-pruned    # five fresh C checks of just the pruned file
CPU=18 make verify-fermat    # five fresh C checks of each, build/single-c.json
make replay                  # install the replay kernel and exercise the controls
CPU=18 make replay-single    # independent kernel check, build/single-hol.log
```

The converter renumbers all four ID spaces, interns exact named terms,
retains the first definition of each symbol and replaces later cut imports
with references to earlier proofs. Only the initial cut may introduce X.
It exports just FERMAT_LAST_THEOREM. When the label points to an earlier
claim, an empty term substitution puts the same sequent last.
[Tests](tests/join.py) cover repeated declarations, imports, changed
statements and both types of goal position. Run them with `make test-join`
after `make reference`.

[Five C checks](RESULTS.md#single-file-fermat-proof) took a median of
137.36 seconds on the 3.92 GB pruned file.

Treat both output files as untrusted proof inputs. The converter counts
three initial axioms and retains the requested name. A separate replay
must check their actual statements, the definitions and the final goal.
C accepts arbitrary X lines. A malicious label alone can name any theorem.

[The independent replay](scripts/replay-single.sh) starts a new HOL Light
process with no theorem imports. The restore worker can introduce checked
definitions. It compares all the claims, forbids new axioms and fails on
an unresolved X. After restoring, the script checks the exact closed
statement written before replay and checks the axioms again. The [full pruned replay](RESULTS.md#independent-kernel-replay-of-the-pruned-file)
checked 109,639,392 claims and matched all three axioms without adding any.
A negative control with the FERMAT_LAST_THEOREM label attached to ONE_OR_PRIME passed
the C checker and the kernel inference checks. The final statement
comparison rejected it.

### Reproduce a shorter native proof

After `make prune-fermat`, the [offline producer](benchmark/reduce.py)
can remove redundant derivations and substitute into earlier general
theorems. The result is a standalone HOLTrace 1 proof. The linked
checker reads it from the beginning with exactly the original FLT task.

```sh
CPU=17 make challenge-sparse
taskset -c 17 build/verified-holtrace --huge-pages fermat build/fermat-sparse.50
```

The first command generates the [shorter proof](CHALLENGE.md#reproduction)
and runs both checkers without page advice. The second runs the same
released checker with huge pages requested. For the [four alternating
pairs](CHALLENGE.md#the-30-second-run), run
`CPU=17 python3 benchmark/layout_time.py --baseline`. Add `--plain`
to repeat the comparison without page advice.

The older reduction and checker experiments have separate targets.

```sh
CPU=18 make test-reduce                      # public controls, including restart
CPU=14 THROUGH=atoms-partitioned make reduce-fermat
make fused-checker                           # build the faster linked checker
make prove-fused                             # fresh proof of its image
taskset -c 17 build/checker-fused --huge-pages fermat build/fermat-atoms-partitioned.50
CPU=17 make bench-partition-atoms            # compare both layouts on the same core
CPU=17 make bench-fused-partition            # compare with the preallocated C control
```

The [timed layout](RESULTS.md#partitioned-atomic-proof) starts from
`fermat-atoms.50` in the table below. It assigns term IDs to reduce
collisions between variable and constant masks, adding 548,504 unused
variable declarations. It changes no inference. This is a separate
branch from the last reduction. Use `CPU=14 THROUGH=data make reduce-fermat`
to generate the input to the norm replacement, or omit `THROUGH` to stop at atomic
substitution. `make challenge` includes these reductions and reproves the norms.
`make challenge-shared` adds the substitution search and shared lemmas.
`make challenge-lifted` then generalizes repeated derivations twice.
`make challenge-merged` removes new duplicates and prunes the final proof.
`make challenge-sparse` changes variable placement for that proof.

| Stage | Native FLT proof in `build/` | Claims | Named term declarations |
|---|---|---:|---:|
| [Pruned](RESULTS.md#single-file-fermat-proof) | `fermat-pruned.50` | 109,639,392 | 212,606,319 |
| [Sharing and reflexivity](RESULTS.md#proof-shortening-and-sharing) | `fermat-shortened.50` | 99,098,991 | 208,563,556 |
| [Fewer assumptions](RESULTS.md#reusing-proofs-with-fewer-assumptions) | `fermat-subsumed.50` | 96,113,704 | 203,663,095 |
| [Term substitution](RESULTS.md#reusing-instances-of-earlier-theorems) | `fermat-instances.50` | 89,833,265 | 193,982,776 |
| [Closed subterms](RESULTS.md#matching-closed-subterms-as-literals) | `fermat-closed.50` | 86,840,379 | 188,471,146 |
| [Under binders](RESULTS.md#matching-free-occurrences-under-binders) | `fermat-lambda.50` | 85,265,785 | 185,181,071 |
| [Atomic substitution](RESULTS.md#matching-atomic-terms-by-type) | `fermat-atoms.50` | 81,168,680 | 177,879,099 |
| [Compound substitution](RESULTS.md#matching-compound-data-terms) | `fermat-data.50` | 80,136,980 | 175,656,492 |
| [Reproved cyclotomic norms](CHALLENGE.md#reproving-the-cyclotomic-norms) | `fermat-norms.50` | 63,586,720 | 131,490,208 |
| [Shared lemmas](CHALLENGE.md#sharing-derivations) | `fermat-shared.50` | 57,093,297 | 120,602,522 |
| [Learned lemmas](CHALLENGE.md#learning-lemmas-from-repeated-proofs) | `fermat-lifted.50` | 53,023,789 | 114,612,586 |
| [Merged](CHALLENGE.md#merging-the-learned-proofs) | `fermat-merged.50` | 52,629,113 | 114,411,176 |
| [Sparse placement](CHALLENGE.md#variable-placement) | `fermat-sparse.50` | 52,629,113 | 114,641,056 |

See the [first seven reductions](benchmark/REDUCTIONS.md) and
[proof generation and timings](CHALLENGE.md#measurements).
Allow 35 GB of extra disk space for one reduction branch and about 7 GB
for the norm replacement. The stages run
serially and retain their outputs for reuse. The producer prunes
after each reduction, leaving final term placement intact. It checks
each new file with both C and the released checker and compares its
counts and SHA-256 with the published ones before installation.
Repeating the command resumes at the last available
stage after checking its digest. Even with the final file present it
reruns both checkers. It refuses to overwrite a different file.
Use `CPU=17 THROUGH=closed make reduce-fermat` to stop at the input
for `CPU=17 make bench-closed-snapshot`. To reproduce the fused comparison
run `make prove-fused` and `CPU=17 make bench-fused-atoms` after
`make reduce-fermat`. Only checking the resulting
proof is timed in the [paired studies](RESULTS.md#matched-runs-on-shorter-native-proofs).

[Source attribution and producer experiments](benchmark/PRODUCER.md)
trace surviving claims back to HOL Light files. One top-level theorem,
`CYCLOTOMIC_FIELD_PID_13`, accounts for about 22.7% of the atomic
proof. Including the [new norm proofs](CHALLENGE.md#where-the-remaining-claims-come-from)
puts it at about 3% of the new certificate. A separate [producer test](benchmark/producer-prime.json) on
`ONE_OR_PRIME` saved 5.75% of claims after the same seven reductions.
Run `CPU=18 make study-producer` after setup to repeat the smaller test.

## Incremental HOL Light sessions

For local development after setup and `make check`, [the optional installer](scripts/dmtcp.sh) builds [DMTCP 4.2.0](https://github.com/dmtcp/dmtcp/tree/f8009ce7b4ad211311ca2f72a929b975e4aa1155) into the ignored build directory. Use [checkpoint.py](scripts/checkpoint.py) to reuse a prefix in an independent HOL process.

```sh
scripts/dmtcp.sh
scripts/checkpoint.py --save foundation
scripts/checkpoint.py --from foundation --save prefix proof/fetch.ml proof/terms.ml
scripts/checkpoint.py --from prefix --save native proof/args.ml proof/apply.ml
scripts/checkpoint.py --from native --save comb proof/comb.ml
```

Each step loads a few more files on top of the previous checkpoint.

For the [raw goals and proof files](REQUESTS.md), branch from the same
foundation. The first checkpoint below can be reused after regenerating
the program. The second includes both the program proof and the native
call theorem.

```sh
make requests
scripts/checkpoint.py --from foundation --save rqcompiler proof/rq_link.ml
scripts/checkpoint.py --from rqcompiler --save rqchecked proof/rq_machine.ml
scripts/checkpoint.py --from rqchecked --repl
```

The checkpoint helper records `src/requests.inc` once `rq_program.ml`
is loaded and `build/requests.o` once `rq_x86.ml` is loaded. It refuses
older checkpoints containing the program proof without a table digest.
After a table change, restart from `rqcompiler` if its own inputs still
match. Use `make prove-requests-machine` for the independent replay.

For the [streaming path](STREAM.md#how-do-i-replay-it), run
`make prove-requests-large`. It creates a private copy with the published
engine's table width and other build options. The goals program depends
on `src/scale.inc` and the continuation on `build/scale_relay.o`. Keep
checkpoints for this variant in its own build directory. A useful split
is after `proof/startup_machine.ml`, then `proof/scale_bridge.ml`,
then `proof/scale_machine.ml`. The clean proof target uses no checkpoints.

For the [combined checker](MANY.md), build and audit both modes with
`make test-holtrace-goals`. This also runs [tests/goals-search.py](tests/goals-search.py).
Keep `build/holtrace-goals-search` alongside `build/holtrace-goals` for
automatic streaming search. The companion needs [Linux seccomp](SOUNDNESS.md#where-does-automatic-search-run).
[Process and compatibility results](benchmark/holtrace-goals-v3.txt)
include the library examples and the two-request Fermat check.
Run `make test-holtrace-goals-fermat` with the published certificate
at `build/fermat-sparse.50`.

After installing the proof dependencies,
run `make prove-holtrace-goals` with GNU `patch` available. This selects
`--large-stack --sheet` in [wide.py](scripts/wide.py). It first applies the intro
engine changes and then [specializes the reader](scripts/catalog.patch).
The [replay on `main`](benchmark/prove-goals-local.txt) covers
[`HT_READER_LOCAL`](proof/reader_local.ml) and the resulting streaming
table. To repeat the INT_NEG_0 check and audit against the original
attachments, see [the native run log](benchmark/goals-local.txt).
The [clean v4 replay](benchmark/prove-holtrace-goals-v4.txt) used
`ca6f7b9` and finished in 1 h 2 min 19 s with `HOLTRACE_GOALS_CHECKED`.
It loads [goals_example.ml](proof/goals_example.ml), including
the [initial-state theorem](ENTRY.md) and its two concrete layouts.
The [v4 checkout](MANY.md#which-revision-should-i-audit) contains this
build's specialized [sources](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4/audit),
including `build/outer-proof`. Check the reading copy from the tag root.

```sh
(cd audit && sha256sum --quiet -c REPLAY.sha256)
```

[Compare the same manifest with a fresh replay](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4/audit#how-do-i-compare-a-replay)
to check regeneration from the buildable sources in that checkout.

For the 1,024-frame build use `make holtrace-goals-small` and
`make prove-holtrace-goals-small`. The [v3 replay](benchmark/prove-holtrace-goals-v3.txt)
at `cc3bca6` took 1 h 1 min 4 s. For different stack and traversal
limits see [building a specialized checker](LIMITS.md). The [separate
retry build](LIMITS.md#can-i-retry-without-the-visit-limits) uses the
same proof targets in a private tree. [Three intermediate
replays](benchmark/goals-stage-replays.txt) isolate the stack, T/S/F and
projection changes. The [two clean replays](benchmark/goals-structural.txt)
at `2e4e272` took 57 min 47 s for the v4 bytes and 58 min 5 s for the
retry version with all three declaration cutoffs removed. The native
retry executable and companion matched those installed by the proof build
byte for byte on this host.

The [v2 clean replay at `0c034e8`](benchmark/prove-holtrace-goals-flat.txt)
finished with `HOLTRACE_GOALS_CHECKED` in 57 min 26 s.
The [earlier replay at `6dd658b`](benchmark/prove-holtrace-goals-deck.txt)
covers the same proved components. For v1 see the [clean replay at
`c7f2e7e`](benchmark/prove-holtrace-goals-sheet.txt) and
[checkout commands](MANY.md#which-revision-should-i-audit).

Use `python3 scripts/check-requests-image.py --goals` to compare the
descriptor builder, scan, runtime, both tables and engine with the
proof inputs. The [GDB audit](tests/goals-entry.py) checks the initial
layout before executing any builder instruction. It overwrites every
descriptor after the first with all ones, clears the count and checks
the reconstructed descriptors and declaration bytes. See the [native
results](benchmark/holtrace-goals-v4.txt). Run
`make test-holtrace-goals-entry`. Repeat with `HT_SCALAR=1` to force
the scalar path. The default tests include `make test-sheet-scan`,
which compares the scan with an independent C loop. On a host with
AVX and the proof dependencies, `make test-sheet-cosim` separately
checks the 14 probe instructions against the CPU using the s2n-bignum
simulator. See the [decoded cases](tests/cosim-sheet-results.txt).

The original checker is available with `make test-holtrace-goals-legacy`
and `make prove-holtrace-goals-legacy`. The latter creates a private wide tree, selects
the [combined test](proof/goals_test.ml) and [soundness proof](proof/goals_sound.ml) with `goals_basis` in
[wide.py](scripts/wide.py) and checks the inferred instruction tables
against `src/goals.inc` and `src/general.inc`. The standalone
`build/requests` keeps its original `src/requests.inc`. The final marker is
`HOLTRACE_GOALS_CHECKED`. The [clean replay at `23b4d67`](benchmark/prove-holtrace-goals-index.txt)
checks both indexed programs and transport across renamed binders.
The [earlier replay at `955329a`](benchmark/prove-holtrace-goals-order.txt)
includes the mapping proof, type-name checks and transport of derivations
and theory updates across different operator numberings. A separate
`make prove-requests-arena` replay checked the earlier streaming program
with its original instruction table. The [native checks](benchmark/holtrace-goals-index.txt)
include the image comparison, library requests and entry audits with
different type introduction orders and binder spellings.

For the earlier [ordinary-pruner build](MANY.md#can-i-use-the-ordinary-pruner-on-the-proof)
run `make test-holtrace-goals-intro`. With GDB and Python support add
`make test-holtrace-goals-intro-entry`. The proof target
`make prove-holtrace-goals-intro` uses GNU `patch` in the private
tree and checks `src/intro.inc` and `src/intro_general.inc`. It uses
the same final marker as the original combined build. Run
`python3 scripts/check-requests-image.py --intro` to compare the
linked images. The [clean replay at `a0a51cc`](benchmark/prove-holtrace-goals-intro.txt)
records the comparison with an independent native build. The two
builds have distinct engine hashes and can coexist in the same
checkout. Keep their checkpoints separate.

To try independently generated goals with the library exports, run
`make reference holtrace-goals` and `python3 tests/goals-reals.py --stock`.
For the [ordinary prune and fresh export](MANY.md#what-about-real-numbers),
`scripts/real-requests.sh` uses a separate HOL Light 3.1.0 tree with
the HOLTrace and OCaml dependencies from `make setup`. Run
`cmp build/real-requests.50 tests/real-requests.50` to check the bytes.
Repeat with `scripts/real-requests.sh --current` and
`cmp build/real-current.50 tests/real-current.50` for the separate
export from `18bf208`. Run `python3 tests/goals-reals.py --current` to
check the four answers in `hol_lib.50` and reject a misdirected answer.

For incremental work in that tree, suitable
checkpoint boundaries are `proof/scale_bridge.ml`, `proof/echo_machine.ml`,
`proof/reserve_machine.ml` and `proof/goals_machine.ml`. Keep the two
tables with the source files that generated them. The checkpoint tool
tracks `src/general.inc` and `src/goals.inc` for the combined build
and the original tables for the standalone programs.

For a separate [test of the launcher](tests/goals-entry.py) on Linux,
install GDB with Python support and run `make test-holtrace-goals-entry`.
It uses the small fixtures in `tests/`. Run `python3 tests/goals-entry.py --coin`
to check the [user-defined type](MANY.md#can-i-ask-about-a-type-i-defined).
To repeat the streaming part
on the [published proof](README.md#try-it-yourself), also run
`python3 tests/goals-entry.py --fermat`. Both commands need permission
to trace a child process and read its memory through `/proc`.

`make prove-requests-many` and `make prove-requests-arena` replay the
earlier streaming variants with `src/echo.inc`. Only the latter includes
the assembly builder. Both use the same published engine.

<details>
<summary>The full chain from the foundation to an interactive session</summary>

```sh
scripts/checkpoint.py --from foundation --save prefix proof/fetch.ml proof/terms.ml
scripts/checkpoint.py --from prefix --save native proof/args.ml proof/apply.ml
scripts/checkpoint.py --from native --save comb proof/comb.ml
scripts/checkpoint.py --from comb --save result proof/result.ml
scripts/checkpoint.py --from result --save emit proof/emit.ml
scripts/checkpoint.py --from emit --save finish proof/finish.ml proof/declaration.ml
scripts/checkpoint.py --from finish --save fullbinary proof/abstraction.ml
scripts/checkpoint.py --from fullbinary --save extend proof/extend.ml
scripts/checkpoint.py --from extend --save names proof/names.ml
scripts/checkpoint.py --from names --save nameloop proof/name_loop.ml
scripts/checkpoint.py --from nameloop --save symbols proof/name.ml
scripts/checkpoint.py --from symbols --save publish proof/publish.ml
scripts/checkpoint.py --from publish --save tyvar proof/tyvar.ml
scripts/checkpoint.py --from tyvar --save token proof/token.ml
scripts/checkpoint.py --from token --save fun proof/fun.ml
scripts/checkpoint.py --from fun --save tycon proof/tycon.ml
scripts/checkpoint.py --from tycon --save constructor proof/constructor.ml
scripts/checkpoint.py --from constructor --save atom proof/atom.ml
scripts/checkpoint.py --from atom --save typed proof/typed_fetch.ml
scripts/checkpoint.py --from typed --save variable proof/variable.ml
scripts/checkpoint.py --from variable --save unfun proof/unfun.ml
scripts/checkpoint.py --from unfun --save predicate proof/predicate.ml
scripts/checkpoint.py --from predicate --save primitive proof/primitive.ml
scripts/checkpoint.py --from primitive --save constant proof/constant.ml
scripts/checkpoint.py --from constant --save drain proof/drain.ml
scripts/checkpoint.py --from drain --save record proof/record.ml
scripts/checkpoint.py --from record --save drive proof/drive.ml
scripts/checkpoint.py --from drive --save control proof/drive_verify.ml
scripts/checkpoint.py --from control --save dispatch proof/dispatch.ml
scripts/checkpoint.py --from dispatch --save wrapb proof/wrapb.ml
scripts/checkpoint.py --from wrapb --save wrapa proof/wrapa.ml
scripts/checkpoint.py --from wrapa --save wrapterm proof/wrapterm.ml
scripts/checkpoint.py --from wrapterm --save wrapd proof/wrapd.ml
scripts/checkpoint.py --from wrapd --save stores proof/stores.ml
scripts/checkpoint.py --from stores --save protect proof/protect.ml
scripts/checkpoint.py --from protect --save preserve proof/preserve.ml
scripts/checkpoint.py --from preserve --save layout proof/layout.ml
scripts/checkpoint.py --from layout --save route proof/route.ml
scripts/checkpoint.py --from route --save room proof/room.ml
scripts/checkpoint.py --from room --save handler proof/handler.ml
scripts/checkpoint.py --from handler --save keep proof/keep.ml
scripts/checkpoint.py --from keep --save remainder proof/remainder.ml
scripts/checkpoint.py --from remainder --save boot proof/boot.ml
scripts/checkpoint.py --from boot --save operands proof/pending.ml
scripts/checkpoint.py --from operands --save pairdecode proof/duo.ml
scripts/checkpoint.py --from pairdecode --save queued proof/queue_route.ml
scripts/checkpoint.py --from queued --save state proof/state.ml
scripts/checkpoint.py --from state --save queued_boot proof/queue_boot.ml
scripts/checkpoint.py --from queued_boot --repl
```

</details>

Use `--repl` to enter HOL Light after restoring the checked prefix. Terminate phrases with `;;` and end the session with EOF. The helper records a log for every worker. If combined with `--save`, only the checked prefix is saved. Any subsequent interactive commands are local to the worker and are outside the audit.

Saving requires an unused name. Omit `--save` to test edits repeatedly. To change a loaded file, start from a checkpoint before that file. Independent processes can use the same parent with different output names. Each has a private coordinator, log and output directory. Commands load proofs from the x86 working directory. Load the complete machine driver only after generating the two Model copies used by [the clean run](scripts/prove.sh).

Some DMTCP restarts on the development host have died with signal 11. The helper retries snapshot creation when DMTCP reports an inconsistent allocator. That precaution has not eliminated all failures. For a failed restore, start further back in the chain, for example with `scripts/checkpoint.py --from handler proof/queue_route.ml`. A failed run provides no proof result.

These images contain live process memory and are executable local artifacts. Use only your own images at the same path on the same host. The helper checks repository pins, recorded proof files, referenced objects and image hashes to catch stale caches. It runs `check_axioms()` and checks for load errors. It cannot certify the saved runtime, detect all environment changes or substitute for replaying the proofs. Keep `make prove` as the independent clean acceptance test. Neither it nor the checker uses DMTCP.

## Source lock

The authority for downloads is [scripts/setup.sh](scripts/setup.sh), with SHA-256 checks on each archive and trace.

| Source | Revision |
|---|---|
| [HOLTrace](https://holtrace.cr.yp.to/download.html) | 20261122, public domain with alternatives including 0BSD and MIT per doc/license.md |
| [HOL Light](https://github.com/jrh13/hol-light) | 18bf208633d206f69a63d7691630ed5ade0626fb |
| [s2n-bignum](https://github.com/awslabs/s2n-bignum) | 662afc22c16f59e8c75d58b126958dc07be496a3 |
| [Fermat](https://github.com/hol-light-family/Fermat) | 65219203458bc475f762099ebee7ca2dec060843 |
| [Zarith](https://github.com/ocaml/Zarith) | 667d742948914aa1f80d5ad5abb98bc412335e51 |

HOLTrace's newer release includes the C pruner and a pre-5.2 Dynarray shim. Fermat's cut tracer also needs set and reset. The local driver adds them to the tracing copy for OCaml 4.14. It leaves the replay kernel unchanged. The plain reference build uses upstream flags with seccomp disabled because this host lacks its development headers. Use isolated inputs for the experimental C tools. See [NEXT_STEPS.md](NEXT_STEPS.md) for remaining work.
