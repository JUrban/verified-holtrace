# verified-holtrace

**A fast proof checker for [HOL Light](https://github.com/jrh13/hol-light),
itself proved correct.** It reads a complete log of a proof and checks
every step. The checker is written in x86-64 machine code, and a HOL Light
[theorem](#what-the-machine-code-theorem-says) covers those exact bytes
for every possible input.

It checks a proof of **Fermat’s Last Theorem** from the three axioms of
higher-order logic (HOL) in about **30 seconds on one CPU core**, with the
file already in memory and [huge pages](FAQ.md#what-happens-in-30-seconds) enabled. The
[published proof](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
has 52.6 million claims, each a result to check. You can repeat this
[without installing HOL Light](#try-it-yourself).

| You want to | Start with | You need |
|---|---|---|
| Check Fermat’s Last Theorem yourself | [Try it yourself](#try-it-yourself) | x86-64 Linux, GCC, 16 GiB of RAM, a 548 MB download |
| Check the newer ATG Fermat proof | [ATG instructions and diagnosis](ATG.md) | The ATG trace and `make holtrace-goals` |
| Check a HOL Light theorem of your own | [Check your own theorem](#check-your-own-theorem) | x86-64 Linux, GCC, a [HOLTrace](https://holtrace.cr.yp.to/) export, and C++ for automatic proposals |
| See how it works | [A walkthrough](HOW_IT_WORKS.md) starting from a proof you can read in full, and the [FAQ](FAQ.md) | |
| Read about it | The [paper](paper/itp/paper.pdf), or its [extended version](paper/itp/extended/paper.pdf) with a guide to the proofs | |
| Know what to trust | [The theorem](#what-the-machine-code-theorem-says) and [what it assumes](#what-has-to-be-trusted) | |
| Rebuild everything | [Reproduction guide](REPRODUCE.md) | HOL Light, many hours of CPU time and tens of GB of disk |

The checker has also checked [its own correctness proof](SELF_CHECK.md),
in a build with a larger work list. That build took 30.65 seconds for
Fermat (median) and 16.44 seconds for its own proof (one run) in a
[separate experiment](RESULTS.md#one-executable-for-both-proofs). Run
`make self-check` to repeat this, also without HOL Light.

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

You need x86-64 Linux with Bash, Git, GCC, GNU Make, binutils, Python 3
(tested with 3.12), curl, zstd and the standard GNU tools. On Debian or
Ubuntu, `sudo apt install build-essential git python3 curl zstd` installs
them. No HOL Light or OCaml is needed.

**1. Build the checker.** This takes a few seconds. The last command
compares the 26,621 bytes covered by the
[machine-code proof](#what-the-machine-code-theorem-says) with the
published hash.

```sh
git clone --depth 1 https://github.com/JUrban/verified-holtrace.git &&
cd verified-holtrace &&
make checker &&
objcopy -O binary -j .ht_start build/verified-holtrace build/checker.image &&
echo 'a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f  build/checker.image' | sha256sum -c -
```

Expect `build/checker.image: OK`. **Stop if any checksum fails.** The hash
covers the checker and its embedded data. The small C program that starts
it sits outside.

**2. Check a tiny proof.** This 42-line file introduces a new type.

```sh
build/verified-holtrace box tests/box.50
```

Expect `accepted box statement in trace context`.

**3. Check Fermat’s Last Theorem.** Allow **16 GiB of available RAM** and
**4 GB of free disk**. The proof is a 548 MB download and unpacks to 2.03 GB.

```sh
curl -fL --retry 3 -o build/fermat-sparse.50.zst \
  https://github.com/JUrban/verified-holtrace/releases/download/fermat-sparse-v1/fermat-sparse.50.zst &&
echo '0855db88317c7b866f121e678625fe30aeecb068cf89a2a91ca0bc1a4fbd576b  build/fermat-sparse.50.zst' | sha256sum -c - &&
zstd -d build/fermat-sparse.50.zst &&
echo 'edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac  build/fermat-sparse.50' | sha256sum -c - &&
time build/verified-holtrace --huge-pages fermat build/fermat-sparse.50
```

Expect `accepted fermat statement with 26 declaration checks` and exit
status 0. The program compared the end of the proof with a
[statement of the theorem](HOW_IT_WORKS.md#how-the-caller-specifies-fermat)
built into it, and the 26 definitions behind that statement with its own
copies of them. A proof cannot pass by redefining `+`.

`--huge-pages` asks Linux for larger memory pages. The check is the same
without it, only slower. The launcher reserves much more address space
than it uses, so a low `ulimit -v` can prevent startup.
[Troubleshooting](FAQ.md#what-if-the-command-fails) ·
[Upstream notices](benchmark/fermat-sparse-NOTICES.txt) ·
[How the proof was made](CHALLENGE.md#reproduction)

## Check your own theorem

Put the statements you want proved in `goals.50`. Each extra axiom there
requests a theorem. HOL Light can write this file from a script that
uses `CHEAT_TAC` as the entire proof of each request. Get a separate
`allegedproof.50` from anyone who claims to have proved them.

**Start with [`holtrace-goals`](MANY.md).** On x86-64 Linux, use the
same build tools as above and a C++17 compiler. No HOL Light installation
is needed. Try two goals in reverse proof order, then your own files.

```sh
make holtrace-goals
build/holtrace-goals --expect 2 tests/goals.50 tests/truth.50
build/holtrace-goals --stream --expect 2 tests/requests-coin-goals.50 tests/stream-coin.50
build/holtrace-goals goals.50 allegedproof.50
```

Keep `holtrace-goals` and `holtrace-goals-search` together if you
install them elsewhere. Automatic streaming search uses a [separate
process with a Linux seccomp filter](MANY.md#which-process-reads-my-proof).
General mode and `--hints` use the checker alone.

The [machine-code theorem](proof/goals_flat.ml) starts with the
original file bytes. Under the [call contract](MANY.md#what-does-the-launcher-still-do)
the call returns. Success gives the exact request count and a proof
of each request without hypotheses, using the three standard axioms and
checked definitions that agree on shared names. The launcher can supply
untrusted hints. Both modes check their inputs in proved code.

**For large goals files use `main`.** The streaming reader checks shared
terms when they enter the archive. [Bernstein's two INT_NEG_0 files](MANY.md#why-did-the-int_neg_0-files-run-out-of-memory)
now pass at the default limits. The reader allocated 1.80 GB of pairs,
down from 39.11 GB. The [clean replay](benchmark/prove-goals-local.txt)
covers the new instruction table and the same two-file theorem.

**If only the requests and definitions matter in the first file**,
try [`make holtrace-statements`](STATEMENTS.md). It skips the proof
steps in that file and checks the supplied proofs in full. On the
[unpruned library example](benchmark/statements.txt) this cut the
two-file check from 238 s to 63 s and peak RSS from 28.5 to 5.8 GiB.
One executable selects a streaming stack from `ulimit -s`.
[All nine machine proofs](benchmark/prove-statements.txt) replayed
from scratch. The [reader still counts instructions](STATEMENTS.md#how-do-the-limits-work).
The strict command remains available.

**For the earlier release with a bundled audit**, use [`holtrace-goals-v4`](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4).
[One checkout](MANY.md#which-revision-should-i-audit) contains the loader,
search companion and [exact sources used by HOL Light](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4/audit).
The [loader checklist](ENTRY.md) starts at the first instruction.
The [clean replay](benchmark/prove-holtrace-goals-v4.txt) proves
`HT_GOALS_FLAT_MACHINE` and constructs a starting state for each mode.
[Native checks](benchmark/holtrace-goals-v4.txt) compare the code and
instruction tables with v3. The default now has **65,536 frames** and
checks [Bernstein's published ATG Fermat trace and both local prunings](ATG.md)
against the independent Fermat goal. You can
[change the stack and traversal budgets](LIMITS.md) in a separate proof build.

On `main` after v4, `make holtrace-goals-retry` builds a [second
checker](LIMITS.md#can-i-retry-without-the-visit-limits) with a 96 MiB
work area and no streaming visit or projection cutoff. Use a timeout
on shared proofs. A tiny file can require exponential work.

**The same command accepts [ordinarily pruned proofs](MANY.md#can-i-use-the-ordinary-pruner-on-the-proof).**
It checks definitions even when `holtrace-prune` dropped their equation claims.
For example, the following proof introduces a new type and omits its
representation law. The checker verifies the law using the original
type definition. The goals file can define more symbols than the proof
needs. Both modes check the meaning of every shared name, including
type operators and their two conversion functions. The [streaming
reader](MANY.md#can-i-use-the-ordinary-pruner-on-the-proof) now extracts
these names from the original proof in proved code.

```sh
build/holtrace-goals --stream --expect 2 tests/requests-coin-goals.50 tests/requests-coin-proof.50
```

**The files can come from different HOL Light sessions.** For example,
[four requests about the reals](MANY.md#what-about-real-numbers) from a
fresh HOL Light session use type number 7 for `real`. The library uses
13. An export from a later HOL Light version also changes bound names
in 24 definitions. The checker verifies the names and definitions and
transports the proof back to the goals file's [numbering](proof/operator_transfer.ml)
and [binder names](proof/binder_entry.ml).
To try it with the ordinary output of `holtrace-prune`, run

```sh
make reference
build/holtrace-goals --expect 4 tests/real-requests.50 build/hol_lib.50
build/holtrace-goals --expect 4 tests/real-current.50 build/hol_lib.50
```

In [one single-core run](MANY.md#what-does-the-declaration-scan-cost)
the first command after `make reference` took 8.37 s, including the
search and both file checks. The [loader audits](MANY.md#what-does-the-launcher-still-do)
cover both exports and the published Fermat certificate.
See the [reproduction instructions](MANY.md#how-do-i-reproduce-the-proof).

* **One large proof.** Answers can occur anywhere. In the [Fermat
  example](MANY.md#can-i-ask-for-several-arithmetic-theorems-too), one
  proof answers eight requests, including associativity, distributivity
  and Fermat's Last Theorem. Other examples cover
  [real numbers](MANY.md#what-about-real-numbers) and
  [a user-defined type](MANY.md#can-i-ask-about-a-type-i-defined). The streaming mode
  needs [matching declarations](MANY.md#which-files-fit).
* **Small proofs and ordered imports.** The [general mode](REQUESTS.md)
  handles more kinds of definitions. A later file can use theorems
  established in earlier files. Append the files in order on the command
  line. The checker uses this mode for several proofs or one of at most
  128 KiB. Use `--stream` or `--general` to choose explicitly.

Use `--expect N` to catch an accidental empty or incomplete list.
If a large HOL Light startup export exceeds the [reader limits](LIMITS.md),
[pruning the goals file](REQUESTS.md#can-i-export-the-goals-and-proof-independently)
can help.

**For a single final goal**, the [original streaming checker](STREAM.md)
can read the proof directly from its file mapping. Its
[clean replay](benchmark/prove-requests-large.txt) covers the transfer
to the unchanged Fermat engine. With the published proof downloaded above,

```sh
make requests-stream build/fermat.hints
build/requests-stream --hints build/fermat.hints tests/fermat-goals.50 build/fermat-sparse.50
```

The [request](tests/fermat-goals.50) came from a separate HOL Light
session that never loaded the Fermat proof. The [same request and
hints](STREAM.md#without-page-advice) also passed on the original
pruned proof and Bernstein’s `flt.50`.

**For a location report or optional label checks**,
[`build/check`](GOALS.md) still works. Its C++ front end interprets
goals outside the machine theorem.

```sh
make goals-checker
build/check --expect 2 tests/goals.50 tests/truth.50
```

[Step by step for a HOL Light theorem](GOALS.md#how-do-i-check-a-theorem-from-hol-light) ·
[How the two-file theorem works](MANY.md#what-should-i-read-in-the-proof)

If you check many attempts at the same theorem, or have only a proof file
and want to see what it proves, use the [task launcher](TASKS.md) instead.
It saves the goal and its definitions in a file for you to review once.
The task launcher and `build/check` run the same proved bytes as
`build/verified-holtrace`.

## Words used here

The [walkthrough](HOW_IT_WORKS.md) illustrates these terms with a one-step proof.

| Term | Meaning here |
|---|---|
| Trace | A sequence of records introducing types, expressions and logical steps. |
| Claim | One result to check, including the assumptions it depends on. A `t` record gives the claim. |
| Pruned proof | A trace with unused steps and declarations removed. |
| Certificate | The complete proof file supplied to the checker. |
| Task | The requested conclusion, allowed axioms and required definitions, specified independently of the proof file. |
| Goals file | A second trace that states the theorems you want, together with your definitions. The launcher builds the task from it. |
| Pin | A required definition. The proof has to define that symbol in exactly this way. |
| Checked theory | The axioms and definitions admitted after the checker has applied the task’s rules. |
| Call contract | What the caller must supply, including the correct code and task, readable input, working memory and stack. |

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

The proof concerns the checker bytes directly. The C launcher is outside
that proof, and so are the C++ programs that read your own
[goals](GOALS.md#how-can-a-single-goal-checker-handle-this) and tasks. [Trust boundary and launch tests](SOUNDNESS.md#fermat-trust-boundary)
· [What a self-check can establish](FAQ.md#has-it-checked-its-own-proof)

## Finding your way around

| Document | What it covers |
|---|---|
| [HOW_IT_WORKS.md](HOW_IT_WORKS.md), [FAQ.md](FAQ.md) | Introductions, with a small proof explained line by line |
| [GOALS.md](GOALS.md), [TASKS.md](TASKS.md) | Checking theorems of your choice |
| [Paper](paper/itp/paper.pdf), [extended paper](paper/itp/extended/paper.pdf) | The whole story. The extended version adds a guide to the proof files and appendices on the self-check, the cost and the goals interface |
| [SOUNDNESS.md](SOUNDNESS.md), [STATUS.md](STATUS.md) | Exactly what is proved, tested and assumed |
| [DESIGN.md](DESIGN.md), [REPORT.md](REPORT.md) | The file format and the checker’s design, and a [technical report (PDF)](paper/verified-holtrace.pdf) |
| [RESULTS.md](RESULTS.md) | All measurements |
| [SELF_CHECK.md](SELF_CHECK.md) | Checking the proof about the checker, with a [three-page summary (PDF)](paper/checker-proof.pdf) |
| [CHALLENGE.md](CHALLENGE.md) | How the Fermat proof was cut from 109.6 to 52.6 million claims, and how to go further |
| [REPRODUCE.md](REPRODUCE.md) | Rebuilding the proofs, the Fermat export and the experiments |
| [EFFORT.md](EFFORT.md) | Time, tokens and cost of building the checker |
| [HISTORY.md](HISTORY.md), [EXTENSIONS.md](EXTENSIONS.md), [NEXT_STEPS.md](NEXT_STEPS.md), [HANDOFF.md](HANDOFF.md) | Earlier builds, further results, open work and the original specification |

In the source tree, `src/` holds the assembly and the launchers, `proof/`
the HOL Light proofs, `tests/` the regression tests, `benchmark/` the
measurements and proof-shortening tools, and `scripts/` the build scripts.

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

## Credits

Josef Urban prompted the project. He credits Astra (xhigh 6.3) with the
checker, machine-code proofs, measurements and tools, proof shortening
and documentation. Claude (Opus 5.5, xhigh) read the repository during
development and suggested changes, and drafted the ITP paper. Claude
(Opus 5.6) reviewed the goals interface, wrote about it in the extended
paper and reorganised this page.

[What did it take to build the checker?](EFFORT.md) Codex tasks were
open for about 50 hours over a 64-hour span. At published Standard
rates, the model usage would cost **about $1,373**. The report shows
the estimate by milestone and measures local CPU time separately.

* D. J. Bernstein designed [HOLTrace](https://holtrace.cr.yp.to/format.html)
  and provided the C checker and pruner. He also proposed the
  [two-file goals interface](GOALS.md). John Harrison developed HOL Light,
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

[REPRODUCE.md](REPRODUCE.md) covers the full development: the
[proof of the checker](REPRODUCE.md#build-and-prove-the-checker), the
[export of the Fermat proof](REPRODUCE.md#fermat), its
[conversion to a single file](REPRODUCE.md#single-file-conversion) and
[shortening](REPRODUCE.md#reproduce-a-shorter-native-proof), and the
[pinned sources](REPRODUCE.md#source-lock). These need HOL Light and
much more time and space than checking a proof.
