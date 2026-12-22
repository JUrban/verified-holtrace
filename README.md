# verified-holtrace

**Check Fermat’s Last Theorem from the three axioms of higher-order
logic (HOL) in about 30 seconds on one CPU core.** The checker’s x86-64
machine code has a
[correctness proof](#what-the-machine-code-theorem-says) in HOL Light.
The [published certificate](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
contains 52.6 million claims, each a result to check. The timed run
starts with empty proof tables and the file in the operating system’s
cache, with huge pages enabled.

**One executable checked both Fermat and [its own correctness proof](SELF_CHECK.md).**
In a [separate experiment](RESULTS.md#one-executable-for-both-proofs), the
build with a larger work list took 30.65 seconds for Fermat (median)
and 16.44 seconds for its own proof (one run). Run `make self-check`
to verify both builds’ correctness proofs without installing HOL Light.

[Paper (PDF)](paper/itp/paper.pdf) ·
[Extended paper with a guide to the proofs (PDF)](paper/itp/extended/paper.pdf) ·
[Try it yourself](#try-it-yourself) · [Check your own theorem](TASKS.md) ·
[Self-check (PDF)](paper/checker-proof.pdf) ·
[Technical report (PDF)](paper/verified-holtrace.pdf) ·
[LaTeX and scripts](paper/README.md) · [How it works](HOW_IT_WORKS.md) ·
[FAQ](FAQ.md) · [Timings](#results-at-a-glance) · [Proof status](STATUS.md) ·
[Development time and cost](EFFORT.md) · [Credits](#credits)

## Why a separate checker?

[HOL Light](https://github.com/jrh13/hol-light) can export a proof as a
log of small logical steps in Daniel J. Bernstein’s
[HOLTrace format](https://holtrace.cr.yp.to/). A separate program can
check every step and compare the result with the theorem you asked for.
That lets you use a proof without trusting the tactics, automated provers
or rewriting tools that produced it.

A bug in the checker itself could still let a false claim through. We
used John Harrison’s [s2n-bignum framework](https://github.com/awslabs/s2n-bignum)
to prove what the actual instructions do for any input.

In AI proof search, the checker can run in the inner loop. Each proposed
proof must pass before it counts as a success or earns a training reward.
Faster checks let a prover try more candidates in the same time. They
also let readers recheck a large proof on an ordinary computer after
each change, even when building the proof took hours.
[Appendix B of the extended paper](paper/itp/extended/paper.pdf) discusses
these reasons at length, together with what producing a certificate costs.
On the [published Fermat proof](RESULTS.md#published-fermat-certificate),
the verified checker took about half the time of Bernstein’s unmodified
C checker on the same core, with neither program requesting huge pages.

## Try it yourself

You can check the [published proof](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
without installing HOL Light or OCaml. Use Bash on x86-64 Linux with Git,
GCC, GNU Make, binutils, Python 3 (tested with 3.12), curl, zstd and the
standard GNU tools (coreutils, grep and cmp). Allow **16 GiB of available
RAM** and **4 GB of free disk**. The launcher reserves much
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

## Check your own theorem

If you have a [HOLTrace goals file](GOALS.md), run the two-file checker.
Each extra axiom in the first file requests a theorem. Its proof can
appear anywhere in the second file. Use `--expect` to guard against a
missing request. This example finds `TRUTH` and `IDENTITY` at claims
8 and 2. Both optional launchers need a C++17
compiler and use the same proved image as `build/verified-holtrace`.

```sh
make goals-checker
build/check --expect 2 tests/goals.50 tests/truth.50
```

The separate [file launcher](TASKS.md) takes a goal and required
definitions from an `HTTASK01` file. You can also use it to inspect
the final claim of a proof and save a proposed task for review.

```sh
make task-checker
build/holtrace-task propose tests/truth.50 -o build/truth.task
build/holtrace-task show build/truth.task
```

**Review the task before checking.** A trace can propose a different
statement or a different definition of a familiar symbol. Here the goal
is the Boolean constant `T`, with its definition fixed by one equation.
Once satisfied, check against the saved task.

```sh
build/holtrace-task check --task build/truth.task tests/truth.50
```

To [select a named theorem](TASKS.md#how-do-i-select-a-named-theorem),
prune the trace first. `show --infix` gives a shorter reading of the
formulas. Plain `show` gives the exact task. [Bernstein’s `flt.50`](TASKS.md#how-do-i-check-bernsteins-flt50)
and the published certificate both passed with the same goal and
26 definitions. The released `make checker` and `build/verified-holtrace
fermat` commands are unchanged.

## Results at a glance

The first four rows compare this checker with Bernstein’s
[HOLTrace C checker](https://holtrace.cr.yp.to/) on the **same file** in
each pair. Both check each proof step. Our checker also verifies the
independently specified Fermat statement and definitions. Times are
medians on one Xeon Platinum 8173M core with warm input, including
startup, allocation, input and exit. The remaining rows measure
different work.

Our server is a 2017 machine shared with other jobs, with no control over
frequency scaling, so its absolute times are pessimistic. Pairs on the same
file are a fair comparison. Rows from other machines are not: for the same
HOL Light replay of the 20 segments, the Fermat authors report 4 h 24 min
of CPU time ([their notes](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/holtrace/README.md)),
about a quarter of ours. On a [2024 laptop](benchmark/laptop-xps13.txt)
the checker took 14.98 s on the published proof.

| Program | One core | What was timed |
|---|---:|---|
| [This checker / C](benchmark/paired-sparse-snapshot.json) | **29.89 s** / 68.65 s | Published proof, 52.6M claims. Both requested huge pages. C used [modified allocation](benchmark/reference-thp.py). |
| [This checker / C](benchmark/paired-sparse-base.json) | **37.47 s** / 75.70 s | Same proof, no page advice, unmodified C. |
| [This checker / C](benchmark/paired-checker-snapshot.json) | 58.75 s / 127.92 s | Original pruned proof, 109.6M claims. Both requested huge pages. C used modified allocation. |
| [This checker / C](benchmark/paired-checker-base.json) | 72.89 s / 136.87 s | Original pruned proof, no page advice, unmodified C. |
| [C, separate segments](RESULTS.md#linked-fermat-replays) | 238.35 s | Sum for 20 unpruned segments, 207.5M claims. C treated imports as axioms. |
| [Candle](benchmark/candle/follow-20.json) | 3,597 s | Linked replay of the 20 segments, excluding startup, waiting and final printing. |
| [HOL Light replay](RESULTS.md#linked-fermat-replays) | 61,483 CPU s | Linked replay of the 20 segments including the goal check, on our server. The Fermat authors report 4 h 24 min on their machine. |
| [HOL Light source build](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/README.md#loading-the-proof) | About 4 h | The Fermat authors report about 7 GB to load the proof scripts on their machine. |
| [Lean 4](https://github.com/anthropics/fermats-last-theorem) | Unmeasured here | [A different formalization](FAQ.md#how-does-this-relate-to-lean) in a different logic. |

The [sparse proof comparison](RESULTS.md#published-fermat-certificate)
uses four alternating pairs per page policy. The original comparison
uses five. The [proof-shortening study](CHALLENGE.md#the-30-second-run)
compares two certificates on the same checker.
[Cold input and compressed files](RESULTS.md#local-storage-and-compressed-input)
have separate timings.

## What the machine-code theorem says

For every input, including malformed files, the checker **returns** if
the caller meets the [entry conditions](SOUNDNESS.md#fermat-trust-boundary).
The formal [meaning of `hoare`](HOW_IT_WORKS.md#the-machine-theorem-line-by-line)
requires eventual return on every execution in the x86 model.

* **Return 1** means the requested statement follows from the permitted
  axioms in a checked theory containing the required declarations.
  No hypotheses remain.
* **Return 0** makes no mathematical claim. Even a valid proof can run
  into a capacity limit.

[HT_START_TASK_MACHINE](proof/startup_machine.ml#L14) covers the
[26,621-byte image](RESULTS.md#combined-checker) from initialization
to return. It includes the [core checker](proof/typed_assembly.ml#L128)
for all ten inference rules, definitions, subset types and the final
comparison. The [Fermat instance](proof/startup_machine.ml#L29) fixes
the [statement](proof/plain_fermat.ml), eta, choice, infinity and
[26 declarations](SOUNDNESS.md#the-required-fermat-declarations).
A [separate theorem](SOUNDNESS.md#fermat-in-host-arithmetic) gives Fermat’s
Last Theorem in HOL Light’s own arithmetic under an explicit assumption
about a universe containing an infinite domain.

### Can it check the proof about the checker?

The Fermat checker [rejects its own proof](SELF_CHECK.md#which-image-can-check-the-proof)
when its fixed work list fills up at 3,072 entries. It returns 0 and
the launcher exits with status 100. The 384 KiB build has room for
24,576 entries and checked all
[14,081,173 claims](benchmark/machine-deep.json) about its own machine code.
It also checked the Fermat checker’s proof in [18.27 seconds](benchmark/machine.json).
HOL Light, C and Candle
[checked the same files](RESULTS.md#rechecking-the-complete-machine-proofs).
Candle used extra kernel steps on a shared expression.
[Repeat the self-check](SELF_CHECK.md#how-can-i-repeat-it) ·
[Read the three-page addendum (PDF)](paper/checker-proof.pdf)

## What has to be trusted

* HOL Light’s proof kernel, its foundations and the OCaml environment
  that checked the proof about the checker.
* The s2n-bignum model of x86-64 instructions, the processor and the OS.
* The [launcher](src/typed_launch.c) and its toolchain to load the intended
  checker and task, set up memory and the stack, keep the input stable
  and report the return value accurately.

The proof concerns the checker bytes directly. The C launcher and optional
C++ task tools are outside that proof. [Trust boundary and launch tests](SOUNDNESS.md#fermat-trust-boundary)
· [What a self-check can establish](FAQ.md#has-it-checked-its-own-proof)

## Reading the results

The [walkthrough](HOW_IT_WORKS.md) illustrates these terms with a one-step proof.

| Term | Meaning here |
|---|---|
| Trace | A sequence of records introducing types, expressions and logical steps. |
| Claim | One result to check, including the assumptions it depends on. A `t` record gives the claim. |
| Pruned proof | A trace with unused steps and declarations removed. |
| Certificate | The complete proof file supplied to the checker. |
| Task | The requested conclusion, allowed axioms and required definitions, specified independently of the proof file. |
| Checked theory | The axioms and definitions admitted after the checker has applied the task’s rules. |
| Call contract | What the caller must supply, including the correct code and task, readable input, working memory and stack. |

## How this fits in

[Candle](https://www.cakeml.org/candle/) is a verified interactive HOL
prover built on [work by Kumar, Arthan, Myreen and Owens](https://doi.org/10.1007/s10817-015-9357-x).
[Abrahamsson’s OpenTheory checker](https://doi.org/10.1016/j.jlamp.2020.100530)
uses the verified HOL kernel and CakeML compiler. [cake_lpr](https://www.cs.cmu.edu/~mheule/publications/LPR-TACAS.pdf)
uses CakeML to check propositional unsatisfiability proofs.
[Metamath Zero](https://arxiv.org/abs/1910.10703) designs a logic and
binary format for efficient verification. Astra wrote this checker for
[HOLTrace](DESIGN.md#file-semantics) directly in x86-64 assembly.
HOL Light proves the resulting machine code correct.

[Technical report](REPORT.md) · [All results](RESULTS.md) · [Verification status](STATUS.md) ·
[Proof-shortening challenge](CHALLENGE.md) · [Earlier builds](HISTORY.md) ·
[Open work](NEXT_STEPS.md) · [Original specification](HANDOFF.md)

## Credits

Josef Urban prompted the project. He credits Astra (xhigh 6.3) with the
checker, machine-code proofs, measurements and tools, proof shortening
and documentation. Claude (Opus 5.5, xhigh) read the repository during
development and suggested changes.

[What did it take to build the checker?](EFFORT.md) Codex tasks were
open for about 50 hours over a 64-hour span. At published Standard
rates, the model usage would cost **about $1,373**. The report shows
the estimate by milestone and measures local CPU time separately.

* D. J. Bernstein designed [HOLTrace](https://holtrace.cr.yp.to/format.html)
  and provided the C checker and pruner. John Harrison developed HOL Light,
  its [Model development](https://github.com/jrh13/hol-light/tree/18bf208633d206f69a63d7691630ed5ade0626fb/Model)
  and [self-verification results](https://www.cl.cam.ac.uk/~jrh13/papers/holhol.html).
  We use the [s2n-bignum framework and x86 model](https://github.com/awslabs/s2n-bignum/tree/662afc22c16f59e8c75d58b126958dc07be496a3)
  of Harrison and the s2n-bignum contributors.
* The [HOL Light Fermat authors](https://github.com/hol-light-family/Fermat/tree/65219203458bc475f762099ebee7ca2dec060843)
  built the proof we check. They [ported parts](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/doc/DIFFERENCES.md)
  from the [Lean formalization](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/README.md#licence-and-attribution),
  which credits the Imperial College London FLT project led by Kevin
  Buzzard, flt-regular and Mathlib.
* Ramana Kumar, Rob Arthan, Magnus O. Myreen and Scott Owens informed
  the [treatment of definitions](EXTENSIONS.md#model-extension).
  Oskar Abrahamsson’s OpenTheory checker and the CakeML and Candle teams
  provided [precedents for verified checking](#how-this-fits-in).
* [Astra’s four-colour paper](https://github.com/JUrban/Micromath/blob/6ee24dcc66d56c195cfbcc19f0dcd5ae007fc340/prover/four-color/paper/four-color-compression.tex)
  inspired the shortening challenge. It builds on the work of
  [Mirek Olšák and the Micromath project](https://olsak.net/mirek/micromath-4-color/).

## Reproduce

This section covers the full development, including the HOL Light proof
of the checker. For a single Fermat check, use the [short build](#try-it-yourself).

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
