# verified-holtrace

**Check Fermat’s Last Theorem from the three axioms of HOL in about
30 seconds on one CPU core.** The checker’s x86-64 machine code has a
[correctness proof](#what-the-machine-code-theorem-says) in HOL Light.
The [published certificate](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
contains all 52.6 million claims. The timed run starts with empty proof
tables and the file in the operating system’s cache, with huge pages enabled.

[Try it yourself](#try-it-yourself) · [How it works](HOW_IT_WORKS.md) ·
[FAQ](FAQ.md) · [Timings](#results-at-a-glance) · [Proof status](STATUS.md)

### Why a separate checker?

[HOL Light](https://github.com/jrh13/hol-light) can export a proof as a
log of small logical steps in Daniel J. Bernstein’s
[HOLTrace format](https://holtrace.cr.yp.to/). A separate program can
check every step and compare the result with the theorem you asked for.
That lets you use a proof without trusting the tactics, automated provers
or rewriting tools that produced it.

A bug in the checker itself could still let a false claim through. We
used John Harrison’s [s2n-bignum framework](https://github.com/awslabs/s2n-bignum)
to prove what the actual instructions do for any input. Speed matters
because even after removing unused steps, the original Fermat proof
contained over 100 million claims. A check that takes seconds makes it
practical to rerun the whole proof after each change.

## Try it yourself

You can check the [published proof](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
without installing HOL Light or OCaml. Use x86-64 Linux, Git, GCC, GNU Make,
binutils, Python 3 (tested with 3.12), curl and zstd. Allow about **16 GiB
of available RAM** and **4 GB of free disk**. The launcher reserves much
more virtual address space than it uses. A low `ulimit -v` can prevent startup.

Build the checker and compare its `.ht_start` section with the 26,621 bytes
covered by the [machine-code proof](#what-the-machine-code-theorem-says).
The hash covers the checker and its embedded data. The C launcher sits
outside that section. **Stop if any checksum fails.**

```sh
git clone --depth 1 https://github.com/JUrban/verified-holtrace.git &&
cd verified-holtrace &&
make checker &&
objcopy -O binary -j .ht_start build/verified-holtrace build/checker.image &&
echo 'a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f  build/checker.image' | sha256sum -c -
```

For a small test before the download, run
`build/verified-holtrace box tests/box.50`. It should print
`accepted box statement in trace context`.

Download the 548 MB certificate, check both hashes and run the checker.
The uncompressed file is 2.03 GB.

```sh
curl -fL --retry 3 -o build/fermat-sparse.50.zst \
  https://github.com/JUrban/verified-holtrace/releases/download/fermat-sparse-v1/fermat-sparse.50.zst &&
echo '0855db88317c7b866f121e678625fe30aeecb068cf89a2a91ca0bc1a4fbd576b  build/fermat-sparse.50.zst' | sha256sum -c - &&
zstd -d build/fermat-sparse.50.zst &&
echo 'edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac  build/fermat-sparse.50' | sha256sum -c - &&
time build/verified-holtrace --huge-pages fermat build/fermat-sparse.50
```

Expect `accepted fermat statement with 26 declaration checks` and shell
exit status 0. The optional `--huge-pages` flag asks Linux for transparent
huge pages. Omit it if your system does not support them. The check is
the same. [Troubleshooting](FAQ.md#what-if-the-command-fails) ·
[Upstream notices](benchmark/fermat-sparse-NOTICES.txt) ·
[Regenerate the proof](CHALLENGE.md#reproduction)

## Results at a glance

* **Any input.** The [machine-code theorem](#what-the-machine-code-theorem-says)
  says that if the checker returns success under its calling conditions,
  the requested theorem follows from the allowed foundations.
* **Fermat on one CPU core.** The original pruned proof took about
  [73 seconds versus 137 seconds for Bernstein’s C checker](RESULTS.md#combined-checker-without-page-advice).
* **Shorter proof.** The same release checked a
  [52.6-million-claim proof in 29.99 seconds median](CHALLENGE.md#the-30-second-run)
  on one core with huge pages. Without page advice it took 37.30 seconds.
* **Mathematical meaning.** A [further theorem](SOUNDNESS.md#fermat-in-host-arithmetic)
  gives FLT in HOL Light’s own arithmetic under an explicit assumption
  about a universe containing an infinite domain.
* **Checking part of the checker.** A [proof about the code that finds record boundaries](RESULTS.md#rechecking-the-scalar-framer-proof)
  passed a larger-stack x86 build, C and Candle. The full checker proof
  has yet to be exported.

[Mission status](STATUS.md#mission-status) · The released checker beat C in the paired tests. Sub-second FLT remains open. The [proof-shortening challenge](CHALLENGE.md) keeps the checker and theorem fixed.

## How this fits in

[Candle](https://www.cakeml.org/candle/) is a verified interactive HOL
prover. [Oskar Abrahamsson’s OpenTheory checker](https://doi.org/10.1016/j.jlamp.2020.100530)
uses its kernel and the CakeML compiler. [cake_lpr](https://www.cs.cmu.edu/~mheule/publications/LPR-TACAS.pdf)
uses CakeML to check propositional unsatisfiability proofs.
[Metamath Zero](https://arxiv.org/abs/1910.10703) designs a logic and
binary format for efficient verification. Here we keep HOLTrace as the
input format and prove the checker instructions directly. The timings
above compare two programs checking the same files.

## Reading the results

| Term | Meaning here |
|---|---|
| Trace | A sequence of records introducing types, expressions and logical steps. |
| Claim | One result to check, including the assumptions it depends on. A `t` record gives the claim. |
| Pruned proof | A trace with unused steps and declarations removed. |
| Certificate | The complete proof file supplied to the checker. |
| Task | The requested conclusion, allowed axioms and required definitions, specified independently of the proof file. |
| Checked theory | The axioms and definitions admitted after the checker has applied the task’s rules. |
| Call contract | What the caller must supply, including the correct code and task, readable input, working memory and stack. |

## What has to be trusted

* HOL Light’s proof kernel and the OCaml environment that runs it.
* The s2n-bignum model of x86-64 instructions, the processor and the OS.
* The launcher to meet the [call contract](SOUNDNESS.md#fermat-trust-boundary),
  load the intended task, keep the input stable and report the return value correctly.

The checker proof applies to the actual bytes, so it requires no assumption
that a compiler translated the checker correctly. The surrounding launcher
is outside that proof. The checker reads the whole certificate from the
beginning. A digest, a pruner’s decision or a proof generator’s assertion
cannot justify a mathematical step.

## What the machine-code theorem says

**[HT_TASK_MACHINE](proof/typed_assembly.ml#L128)** is a HOL Light theorem about a 25,981-byte x86-64 HOLTrace checker. For any input bytes and [task](proof/typed_task.ml), under the call contract, returning 1 implies a derivation of the specified closed goal with empty hypotheses in the checked theory. The task supplies three permitted axiom statements and a list of required declarations. The proof covers parsing, all ten inference rules, definitions, subset types and the final comparison.

[HT_START_TASK_MACHINE](proof/startup_machine.ml#L14) covers the measured checker from the first instruction of its 125-byte initializer to return. [Clean HOL Light replays](RESULTS.md#combined-checker) verified the entire 26,621-byte image, including 515 bytes of data. The [Fermat corollary](proof/startup_machine.ml#L29) fixes [Fermat’s Last Theorem](proof/plain_fermat.ml), eta, choice, infinity and 26 declarations. The same code also has [prime and Jordan corollaries](SOUNDNESS.md#library-instances) in their traces’ own theories.

**Use `build/verified-holtrace`.** Add `--huge-pages` before the task to request transparent huge pages. Other build names refer to [earlier versions](HISTORY.md) or [experiments](STATUS.md).

**One core, 109,639,392 claims.** Without page advice, the checker verified the complete pruned FLT proof in **72.89 seconds** median, using **46.58% less time** than Bernstein’s unmodified C checker by median paired ratio. Each row gives five alternating pairs on the same core and warm file, including startup, allocation, input and exit. Other cores were running proofs.

| Memory policy | x86 median | C median | Median paired x86 / C | [Huge-page coverage at 45 s](benchmark/PAGES.md) |
|---|---:|---:|---:|---|
| [No advice, unmodified C](RESULTS.md#combined-checker-without-page-advice) | 72.89 s | 136.87 s | 0.534 | Both 0% |
| [Huge pages, modified C allocator](RESULTS.md#combined-checker-with-huge-pages) | 58.75 s | 127.92 s | 0.460 | x86 99.998%, C 99.731% |

The second row uses `--huge-pages` and a [modified C control](benchmark/reference-thp.py) that reserves vectors and an input buffer to obtain comparable huge-page coverage. The x86 launcher uses an [external SSE2 scan](RESULTS.md#finding-declaration-names) to propose declaration names. The verified checker validates the proposals.

**Shorter FLT proof.** [Seven reductions](benchmark/REDUCTIONS.md), [new proofs of 62 norm identities](CHALLENGE.md#reproving-the-cyclotomic-norms) and [sharing learned lemmas](CHALLENGE.md#merging-the-learned-proofs) removed **52.00%** of the original claims. The [matched timings](CHALLENGE.md#the-30-second-run) went from 42.50 s to 37.30 s median without page advice and from 34.23 s to 29.99 s with huge pages. Timings exclude proof generation. [Reproduction commands](#reproduce-a-shorter-native-proof) · [Cold input and zstd timings](RESULTS.md#local-storage-and-compressed-input)

[Earlier proof layouts and alternative checker builds](RESULTS.md#fusing-the-application-handler)
are reported separately.

[Technical report](REPORT.md) · [Verification status](STATUS.md) · [Results](RESULTS.md) · [Proof history](HISTORY.md) · [Open work](NEXT_STEPS.md) · [Project specification](HANDOFF.md)

## Reproduce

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
