# Work log: FLT in under 2 s, then under 1 s

Branch `flt-2s`, local only. Newest entries at the end. Times are UTC.
Data and builds are in `build/flt2s/` (not in git).

## 2027-01-01 Setup and baseline

* Host: Xeon Platinum 8173M (Skylake-SP), 2 sockets, shared with other users,
  251 GB RAM of which most is page cache and other users' shared memory.
  User-mode cycles over user time give about 3.2 GHz in these runs.
* `flt-atg-opt.50` has the SHA-256 of the handoff (55818277…fb98a), the file
  without `t` lines also (f4023b5f…2318).
* holtrace-opt is at 956aa55, built with rustc 1.101.0.
* Baseline (`baseline.json`, medians of 3, CPU 40):

| Checker | Wall | User | System |
|---|---:|---:|---:|
| holtrace-statements, FLT goal, huge pages | 27.2 s | 15.0 | 12.4 |
| holtrace-statements, no goal, huge pages | 25.2 s | 12.2 | 13.1 |
| holtrace-statements, no goal, 4 KB pages | 14.5 s | 11.4 | 3.1 |
| C holtrace-verify | 25.0 s | 22.7 | 2.3 |
| holtrace-opt validate (no `t` lines) | 18.6 s | 16.3 | 2.4 |

* Scaling: this host is close to the VM of the handoff (14.5 against 15.8 s,
  25.0 against 21.7 s, 18.6 against 17.2 s). If Bernstein's 7.35 s was also
  without huge pages, his Zen 4 is about 2.0 times as fast as this host. So 2 s there is
  about 4.0 to 4.3 s here, and 1 s about 2.0 to 2.15 s.
* Huge pages cost 12 s of system time here. I suspect compaction, as the
  memory is full of page cache. A small working set avoids this.
* Profile of our checker (user time, `engine_profile.py`): 3,000 cycles and
  4,100 instructions per inference. Comparing instantiated terms with claims
  about 25-30%, reading numbers and operands 15%, the nameless copy of the
  terms 12%, hash probes 10%.

## 2027-01-01 C version of the fastcheck layout (`hc.c`)

Accepts `nc.50` (11,917,380 inferences) in 5.2 s user, 13.0 s wall, the
difference being the kernel looking for huge pages for 29M term nodes.

Statistics per file: 81.6M applications built, 54.4M of them exist already;
61.6M nodes visited by INST; 21.9M by comparisons up to bound names; 38.3M to
find out if an abstraction still has a variable free. 1.8M of 2.1M DEDUCT
steps are followed by the EQ_MP that makes them PROVE_HYP. Most results of
INST are used once, by DEDUCT or EQ_MP. 75% of the theorems are dead after
two more steps.

## 2027-01-01 Larger steps (`plan.h`, `count.c`)

`plan.h` joins INST, the DEDUCT + EQ_MP pairs that discharge hypotheses, and a
final EQ_MP into one step: "use lemma L". On `nc.50` this gives 7,492,140
steps instead of 11,917,380 inferences. `count.c -DDEBUG` recomputes the
hypotheses of every result from the larger steps and found no difference from
the original inferences.

* Bug found on the way: DEDUCT also removes hypotheses that are equal only up
  to bound names. The first version of the merge test compared for identity,
  which left hypotheses behind (one set grew to 24,208 elements).
* Node visits needed: 33-35M to match premises, 42M to build results, 59-78M
  to check that a result which exists already is the right one. 20.7M nodes
  are new.
* Without any memo of visited nodes the visits rise only from 59M to 78M and
  no step passes 20,000 visits. So nodes can be read-only and 24 bytes.

The `max` optimizer run was stopped by my memory watch (limit 39 GB) in its
`share` pass. The default run continues.

## 2027-01-01 First complete check with large steps: 2.0 to 2.2 s here

`conv.c` (untrusted, 15.6 s) writes `flt.ls`, 227,299,800 bytes; `chk.c` with
the kernel in `kern.h` checks it. C prototype, **unverified**, and the
statement is only printed, not yet compared with the goal file.

| Run (CPU 40, whole process, file in page cache) | Wall |
|---|---:|
| chk, 4 KB pages | 2.17, 2.27, 2.24 s |
| chk -h, huge pages | 2.05, 2.03, 1.95 s |

Memory 340 MB. By the scaling estimate of 2.0 this is about 1.1 s on the
Zen 4. 6.69 G cycles, 8.84 G instructions, 91M branch misses, 6.7M cache
misses.

The converter runs the kernel on each step and compares every conclusion and
every set of hypotheses with the original proof.

Cases that had to be added on the way: a lemma variable that becomes `=` only
by instantiation (the equation appears only then), both in premises and in
the conclusion used by EQ_MP.

## 2027-01-01 Second version of the kernel: 1.8 to 2.2 s

* Region of 2,048 / 8,192 / 32,768 / 131,072 steps: 2.3 / 2.2 / 2.1 / 2.1 s.
  Now 32,768 by choice of the argument.
* Premises are matched up to bound names in the fast path: slow lemmas went
  from 349,005 to 117,155, but the time did not change.
* 40 / 52 / 60 private filter bits: 2.2 / 2.2 / 2.4 s.
* 16-byte nodes, leaf tests inline, batches of applications: about 5% faster.
* gcc -O2 and -O3 are equal. A profile-guided build was tried, but it
  probably did not find its profile, so it says nothing.
* Stalls (user cycles of 6.9 G): memory 1.8 G, of that last-level misses
  0.6 G; 89M mispredicted branches.
* Visits: walk 45M, build 22M, slow lemmas 12M, clearing of filter bits 27M,
  comparison up to bound names 8M, type instances 5M.

## 2027-01-01 Cross-check of what the prototype accepted

`exp.c` writes the steps that the kernel accepted back as HOLTrace 1 text,
with the values of the variables that the kernel found.

* Source: the output of `holtrace-opt --preset default` on `flt-atg.50`
  (`opt/default.50`, 187,166,245 bytes, 11,909,161 inferences, SHA-256
  454fe388…6d2; 55 minutes, 20.7 GB). `conv` makes `flt.d` of it, 7,835,632
  steps.
* `exp flt.d`: 11,916,731 inferences, 360,645,675 bytes, 8 s.
* `holtrace-opt validate`: valid, BEAL_FERMAT_DIRECT, 3 axioms (17.5 s).
* With claims added by `holtrace-opt prune --claims` (484,760,140 bytes):
  `holtrace-statements --expect 1 tests/fermat-goals.50` accepts it (15.9 s).

## 2027-01-01 Speed, continued

User cycles, CPU 40, huge pages, with the goal:

| Version | Cycles | Wall |
|---|---:|---:|
| exact check when filter bits collide | 6.08 G | 1.89 to 1.94 s |
| cache lines asked for ahead (10.6M lines) | 5.77 G | 1.78 to 1.86 s |
| the same kernel, proof from `opt/default.50` | 5.55 G | 1.71 to 1.73 s |

Tried and dropped:

* leaf test without branches: 6.74 G, and as many mispredicted branches;
* walk with a work list and no recursion: 7.50 G, mispredictions 93M -> 91M;
* 50 or 58 private filter bits instead of 40: 6.24 G and 6.69 G.

Distribution: no lemma is used so often that it matters alone. The 40 most
expensive lemmas have 2.6% of the node visits. 35M of 64M node visits check
results that exist already.

## 2027-01-01 Tests, and four holes in the first kernel

`tests.py` runs Hanno's 160 test files, and damaged copies of a proof. What the
kernel accepts after damage is exported and must be valid for `holtrace-opt
validate`. `attack.py` builds 98 small proofs by hand, 78 of them false with
one broken condition each.

**The kernel up to commit b83e8c was unsound.** I found these by reading every
rule again, not by random damage, which 60,000 copies had passed:

1. slow lemma, conclusion an equation only after instantiation: the result of
   the comparison of the premises was not used. `{p} |- q` could be proved.
2. INST_TYPE: a constant could keep its old type while the rest changed.
3. steps after the last one could reuse the place of the final theorem.
4. a second type operator with the same number could stay undefined (this one
   is not a contradiction, but the statement check could not see it).

All are fixed; `attack.py` shows that the old kernel accepts these four files
and the new one refuses all 78. The time did not change (5.53 G cycles, 1.72 s).
The times reported above are from the old kernel, which accepted true steps in
the same way, but they must be measured again for any report.

Hanno's files: 121 of 121 invalid ones refused, 19 of 39 valid ones accepted.
The 20 others have claims (`HOLTrace 1`), which `conv` does not read.

Other damage reports that were not bugs of the kernel: names with unprintable
characters or `]`, and the fixed name of the variable in the exported type
definition. The kernel now refuses the first two as the text format does.

## 2027-01-01 The goals file: types of a definition

Lemma steps now have one copy of the code for each shape: 1.67 s instead of
1.73 s. Sharing the filter bits by how often a variable is instantiated, or
other numbers of private bits (24, 32, 48), gave nothing.

200 damaged copies of the full FLT file: none accepted without a valid export.

Damaged goals files (`tests.py goals`): most damage is in the goals file's own
proofs, which are not read, or in terms only they use, so most are accepted.
The test reads the statement a second time in Python and compares. Two gaps:

* `goal.h` did not compare the types of `c` and `=` in a definition `c = t`
  (nor of `=` in a goal that is an equation). Only an ill-typed goals file
  could pass. Fixed.
* a second request in a goals file was ignored. Now refused.

Of 600 damaged files none is accepted with another statement now. `attack.py` has
five small goals files for a goal that is an equation; the old `goal.h` fails two.

Cross-check of the present `flt.d` (SHA-256 e325af98…5c39), exported with `exp`:
valid for `holtrace-opt validate`; with claims accepted by `holtrace-statements
--expect 1` with the goals file and by the C `holtrace-verify`. 20,000 damaged
copies of the small proof again with the kernel with lemma shapes: none accepted
without a valid export. Times and hashes are in `REPORT-2.md`.
200 damaged copies of the FLT file (seed 2) with the same kernel: none accepted
without a valid export. `FORMAT.md` now has the words of each step.

## 2027-01-01 First time from a faster machine, and experiments without gain

Josef's notebook, Core Ultra 7 258V, core 2, 4 runs: **0.959 s** with the goal and
huge pages, 1.004 s with 4 KB pages (`REPORT-2.md`).

On the Xeon, all dropped:

| Idea | Cycles (before: 5.42 G) |
|---|---:|
| profile-guided compilation | 5.38 G |
| a flag in the parent for closed children (saves 41M loads) | 5.49 G |
| a table of the pairs (pattern, instance) met in a step | 5.33 to 5.44 G |
| at most 0, 4, 12, 40, 150 nodes to clear a filter bit | 5.34 to 5.57 G (before: 5.34 G) |

Compiled patterns cannot pay: half of the node visits are in lemmas used 2 to 15
times. Where the instructions go: lemma walks 25%, building 17%, steps 30%,
clearing of filter bits 9%, the slow comparison 9%, comparison up to bound names
4%. Type instances need 1.26M of the 5.9M nodes that the file spells out, and
are then compared again: the kernel could build them itself.

Notebook again, 15 runs: 0.963 s (0.944 to 0.987) with the goal and huge pages,
1.008 s with 4 KB pages.

`twalk` in `kdefs.h`: type instances are compared without looking at binders, if no
two variables become the same one; else `gwalk` as before. 5.31 G cycles instead of
5.42 G; 1.68 s against 1.70 s in 7 alternating runs. The proof file is the same.

Fusing pairs of steps: the most frequent pair with a theorem used once (a lemma whose
result is a premise of another, 498K) would save 2% at best, the others 0.5%. Not done.

## 2027-01-01 Filter bits

`kother` looked at 34.6M nodes to see if the bit of a bound variable may go from the
filter of an abstraction. Now the file can say "leave it" (always sound). The converter
says so in the rule for abstractions, slow lemmas and type instances, and where the
look would take 2,000 nodes. After that private bits are of no use (0, 8, 16: the same;
24, 32, 40, 48: slower), and they are gone from the kernel.

| Version | Cycles | Instructions | Wall |
|---|---:|---:|---:|
| notebook's (13dae03) | 5.42 G | 7.62 G | 1.68 s |
| quicker type instances | 5.31 G | 7.52 G | |
| leave bits, 40 private bits | 5.25 G | 7.41 G | |
| leave bits, no private bits | 5.12 G | 7.27 G | 1.60 s |

Checks of this version, all passed: the three independent checkers accept the export of
the new `flt.d` (977788934…1b49); `attack.py`; Hanno's files; 20,000 damaged copies of the
small proof, 200 of FLT, 300 of the goals file. Kit: `flt-check-3.tar.zst`.

## 2027-01-01 No assembly, and aarch64

`chk.c` gets its large stack with `makecontext` instead of x86 assembly; same time.
Compiled for aarch64 (gcc 13.3) and run in qemu 8.2.2: the FLT file is accepted with the
goals file, and all 108 proofs and 5 goals files of `attack.py` get the right verdict. No
time from real hardware. Kit for other machines: `flt-check-4.tar.zst`.

The four files of the checker are formatted with clang-format 23.1.8 (`.clang-format`),
for readers. The programs made from them are the same byte for byte (`chk` with three
sets of options, `conv`, `exp`).

## 2027-01-01 Notebook: 0.895 s

Core Ultra 7 258V, `flt-check-4` (c3179c3), 15 runs: 0.895 s (0.873 to 0.911) with the
goal and huge pages, 0.933 s with 4 KB pages, 0.894 s without the goal. 7% less than the
first version timed there (0.963 s); on the Xeon the difference was 5%.

## 2027-01-01 A second reader finds two holes: the kernel accepted |- F

An independent reading (another Claude agent, without my conclusions) gave two files that
**all versions up to ba1110b accept, also with a goals file**, and that prove `F`:

1. *Binders.* A step counts the binders that it passes, and gives up on exactness beyond
   2^14. The counter had 32 bits. A term of 2 KB with much sharing passes 2^32 binders, the
   counter wraps, and the binder that catches a variable is forgotten. 20 seconds.
2. *Names.* A node has 27 bits for a name, and the number of names had no limit. With
   more than 2^27 names (2.3 GB) two variables look the same to INST_TYPE.

Looking for the same kind of mistake I found three more, without making a file of them:

3. the stack of 1 GB had no guard: a deeper term would have overwritten nodes, and not
   crashed as `FORMAT.md` said;
4. the last set of hypotheses could run over the end of its area by up to 256 KB;
5. a sum of 32 bits in the table of types could wrap, with a file of 16 GB.

Fixed: a step is refused if it passes more than 2^14 binders (the counter stays there); at most 2^26 names, 2^27 types; a guard of
1 MB; lower limits. Both files are refused now, and `attack.py` has tests for 1 and 2.
The random damage tests (over 100,000 copies) had not found any of this.

The FLT proof itself is not in doubt: the verified checkers accept the exported steps.

All checks again with the fixed kernel (934d5c8): the three independent checkers accept the
export, Hanno's files, 20,000 damaged copies of the small proof, 200 of FLT, 300 of the goals
file: nothing wrong. Xeon, 7 alternating runs: 1.628 s (1.582 to 1.672) with goal and huge
pages, 1.734 s with 4 KB pages; the unfixed kernel 1.662 s (1.605 to 1.666).

## 2027-01-01 The second reading finds another hole: node 0

Commit 934d5c8 and all before it **accept a file of 560 bytes that proves `F`, also with a
goals file.** Node 0 is no term; a theorem with right side 0 has no right side. But a file
could name node 0, and INST_TYPE tested the right side in the file instead of the one of the
theorem: with a 0 there the sides were not compared, and `|- l = r` became `|- l`.

I made seven files with node 0 that were accepted, for example `p = 0 |- p`, so the cause
was that node 0 could be named at all. Now each reference to it is refused, and INST_TYPE
tests the theorem. No cost in time (1.587 s before and after, 7 alternating runs).

Also fixed:
* `goal.h` had one flag for a constant and a type operator of the same name. With an
  incomplete goals file the definition of such a constant was not compared; a complete one
  with both was refused.
* `more()` passed when the reading place was already past the end. The step was refused later.
* A read of 64 bits at a place that is a multiple of 4 only, which C leaves undefined.

New tests, most of them by the reader: `model/fuzz.c` does random steps in the kernel and
evaluates each stored theorem in small finite models. It finds this hole at once.
`model/mutants.py` breaks the kernel in 48 places, and the fuzzer finds 46; the other two
change nothing, as the reader argues. `model/defs.py` has 51 files for definitions and goals.
The fuzzer does not reach definitions, type definitions, the tables and `goal.h`.

My random damage never wrote a 0 on purpose. It does now.

All checks with the fixed kernel (f2a2f69): three independent checkers accept the export;
30,000 damaged copies of the small proof, 200 of FLT, 300 goals files: nothing wrong. 40 runs of
`model/fuzz.c` (91 CPU minutes) with 359 million accepted steps that make a theorem: no violation.

**The converter of f2a2f69 was broken**: it runs the kernel on its own steps and had set
"no end" as the address ~0, which the new signed test in `more()` takes as negative. It
refused 9 valid files of Hanno's, and could not have made the FLT file. The checker was not
affected. Fixed: the converter sets the true end for each step. It makes the same FLT file
as before, byte for byte. `tests.py hanno` now fails if a valid file without claims is refused;
before it only printed the number.

## 2027-01-02 The third reading: no false file; one hole when the file changes during the run

A new reader read all four files and wrote a checker of its own in Python, which shares no code
with the kernel. It derived again every step that the kernel accepted: tens of millions, from
damaged and random files, with definitions, type definitions and tables. **No file was found
that is accepted with a theorem that does not follow.**

One acceptance was wrong: the file was mapped with `mmap`, and a change by someone else during
the run was seen. The lemma step reads some words twice. With one word changed between, a
hypothesis disappears (`model/race.py`). Bernstein's `holtrace-verify` reads the file into
memory for this reason.

Now each byte is read once. Copying the whole file cost 5% with huge pages and 8% without.
Reading the steps through a window of 256 KB costs about 1 to 2% (7 alternating runs: 1.647 s
against 1.638 s with huge pages, 1.775 against 1.735 without), and takes 0.13 GB of memory
instead of 0.35. Sizes of the window from 16 KB to 512 KB are equal. A file that is cut during
the run is refused; before, the program crashed.

Also: the type variables on an `A` line of the goals file are compared now. Before they were
skipped. `build.sh` left the old programs in place when a compilation failed, and I tested
an old one for a moment. It deletes them first now, and fails.

Tests with a window of 64 words, so that small files cross its border: the same verdicts.

All checks with ac1df24: three independent checkers accept the export; Hanno's files as before;
30,000 damaged copies of the small proof, 200 of FLT, 300 goals files: nothing wrong; 30 runs of
`model/fuzz.c` with 108 million accepted steps that make a theorem: no violation. Kit 5
(sha256 f44867c8...4d1d) has these sources.

Josef's notebook with kit 5 (ac1df24), 15 runs: 0.902 s (0.891 to 0.934) with goals file and
huge pages, 0.953 s (0.938 to 0.982) with 4 KB pages, 0.901 s (0.888 to 0.932) without the
goals file. So the repairs cost 1% and 2% there against c3179c3, in different series.

## 2027-01-02 The reading of the new code: nothing wrong

The third reader read the change in ac1df24 (how the file is read) and tested it with windows of
three sizes, long steps at each place of the border, 2^32 - 1 words of steps, and files that change
during the run. **Nothing is accepted wrongly, and no byte is read twice.** So kit 5, which has
exactly these sources, can be passed on.

`oracle/` has the reader's tools: a checker for single steps that shares no code with the kernel,
generators, and a separate reading of goals files. I ran them again from here with other seeds
(12 processes, 4 minutes): 18.9 million damaged and 19.1 million random accepted steps, 0 wrong.

Not fixed, as it is no wrong acceptance and I did not want to change reviewed code: the tables are
read before their sizes are tested against the limits, so a small sparse file can cost
gigabytes of memory before it is refused. The goals file is read before its size test too.

`prime.ls` is in git now, as the tools and a first proof need it.
