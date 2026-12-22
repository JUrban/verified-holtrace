# Measured results

Use the [single-core comparison](README.md#results-at-a-glance) to
choose a baseline. This file gives the inputs, controls and experimental
conditions behind those numbers. To run the Fermat check alone, follow
the [short instructions](README.md#try-it-yourself).

## Published Fermat certificate

Both programs accepted the [downloadable proof](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
from the beginning on every run. `fermat-sparse.50` contains
[52,629,113 claims in 2,032,863,302 bytes](benchmark/challenge-sparse.json).
Both series against C used `build/verified-holtrace` with the fixed `fermat` task.
We timed one process at a time on CPU 17 of the [benchmark host](#conditions),
with the input already cached. Each series ran four pairs, alternating
which program ran first. Wall time includes startup, allocation, input,
checking and exit. It excludes proof production and decompression.

| Policy and raw data | x86 median | C median | Median paired x86 / C | x86 peak RSS KiB | C peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| [Huge pages, reserved C allocation](benchmark/paired-sparse-snapshot.json) | 29.89 s | 68.65 s | 0.4391 | 12,171,520 | 12,898,336 |
| [No advice, unmodified C](benchmark/paired-sparse-base.json) | 37.47 s | 75.70 s | 0.4972 | 11,943,744 | 12,863,916 |

The [huge-page C control](benchmark/reference-thp.py) reserves space
for growing vectors and the input buffer. It retains the upstream input
read loop and inference checks. At 24 seconds, [per-process samples](benchmark/PAGES.md#published-sparse-proof-against-the-reserved-c-snapshot)
showed 99.996% of resident anonymous memory backed by huge pages for
x86 and 99.337% for C. The [series without advice](benchmark/PAGES.md#published-sparse-proof-against-unmodified-c)
used the unmodified C executable and measured zero coverage throughout
its eight samples. The two C series differ in allocation as well as page
policy. The host was shared and we did not control clock frequency.

The [proof-shortening study](CHALLENGE.md#the-30-second-run) measures
how much time the shorter proof saves by alternating this file with
`fermat-norms.50` on the same x86 checker. The [original checker comparison](#combined-checker-without-page-advice)
still uses the 109,639,392-claim control.

We also tested the [quickstart](README.md#try-it-yourself) from a
fresh anonymous GitHub clone. The extracted checker section and both
certificate hashes matched, and the launcher printed `accepted fermat
statement with 26 declaration checks`. This run is outside both series.

### Repeat the paired runs

With `build/fermat-sparse.50` from the [download](README.md#try-it-yourself)
or [regeneration](CHALLENGE.md#reproduction), run the following in the
current checkout. Choose an available CPU in place of 17. Skip
`make reference` if you already ran `make setup`.

```sh
make reference
CPU=17 make bench-checker-sparse
python3 benchmark/page_report.py build/paired-sparse-snapshot.json
python3 benchmark/page_report.py build/paired-sparse-base.json
```

The [harness](benchmark/paired.py) verifies the certificate digest,
checker image, C control and both verdicts. The C build uses
`-march=native`. A different toolchain or CPU can change the C image
and fail the [benchmark identity check](benchmark/run.py). This
restriction applies to reproducing the paired experiment. The
[checker-only instructions](README.md#try-it-yourself) work without C
reference binaries. To audit the archived data, run `make test-pages`.

## Linked Fermat replays

The [upstream run](REPRODUCE.md#fermat) exited successfully with the exact
closed FERMAT_LAST_THEOREM conclusion and only ETA_AX, SELECT_AX and
INFINITY_AX. The [20 segments](benchmark/segments-20.json) contain
6,423,149,474 bytes, 821,039,030 lines and 207,528,152 claims. HOL Light
answered all 122,200 import requests using earlier proofs. It exported
129,050 names, of which 33,441 were used later. The independent Python
linker agreed on the imports, the three axioms, 4,078 constant definitions
and 34 type definitions.

| Check | Time reported | Scope |
| --- | ---: | --- |
| C | 238.35 s | Sum of 20 elapsed times, peak 5,357,228 KiB. Imports treated as axioms |
| HOL Light | 61,483.2 s | Final replay CPU time including the linked context and goal check |
| [Candle](benchmark/candle/follow-20.json) | 3,597.114 s | Sum of timed linked replays, excluding startup, waiting and the final print |

Candle took about 15 times as long as C on these 20 segments. The
work differed. Candle checked 122,200 imports against earlier exports,
while C accepted imports as axioms in each segment. Each checker used
one thread. Other jobs overlapped on the host. These times exclude the
separate four-worker Python linking pass. The x86 checker uses the
single-file input described below. For reproduction see the [upstream commands](REPRODUCE.md#fermat)
and [Candle instructions](benchmark/candle/README.md#fermats-last-theorem).

The linker's [printed goal and dependencies](benchmark/fermat-target.txt)
identify 22 constant equations and the types num and prod under the
statement. This output is a diagnostic. The [independent HOL specification](proof/fermat_goal.ml)
also fixes the meaning of ONE_ONE and ONTO for the axiom policy.

## Single-file Fermat proof

[Conversion](REPRODUCE.md#single-file-conversion) retained 207,386,250 claims
in 6,775,192,809 bytes. The SHA-256 of joined.50 is
`cbcc78988ae79518a2a15759b0d2c2f085ea616a8126a61fa10c1a37830b0a2a`.
A second conversion on CPU 17 matched the first byte for byte.
It took 272.40 s including comparison and peaked at 7,462,800 KiB.
After `make join-fermat` reproduce the comparison in Bash with

```sh
set -o pipefail
taskset -c 17 /usr/bin/time -v build/join-fermat build/flt/run/seg.*.50 | cmp - build/joined.50
```

Pruning for FERMAT_LAST_THEOREM took 545.57 s and peaked at 15,725,740 KiB.
The resulting 3,915,837,298 bytes have SHA-256
`6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36`.
They contain three X requests, 3,558 C records and 25 A/D pairs.
The C checker counts 109,639,393 inferences and 109,639,392 claims.
One definition has no subsequent t record.

Bernstein's C checker accepted both files in five fresh processes each.
The joined file has 207,386,250 inferences and the same number of
claims. It uses all 34 type introductions.

| Input | Median s | Range s | User s | System s | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Joined](benchmark/single-full.json) | 235.429 | 234.283–237.413 | 204.215 | 31.203 | 41,919,404 |
| [Pruned](benchmark/single-pruned.json) | 137.356 | 135.895–138.711 | 120.716 | 16.803 | 23,052,332 |

After conversion and pruning run `CPU=19 make verify-full` and
`CPU=19 make verify-pruned`. Each batch excludes preparation, uses warm
files and includes reading the entire proof. Proof builds ran on other
cores. A memory guard interrupted an earlier joined batch during run
five. I discarded the entire batch, closed idle prover sessions and
repeated all five samples. The table uses only the completed batches.

These are baseline measurements. The C program accepts X statements
as supplied and does not check the meaning of the final label. The [wide x86 checker](#checking-the-fixed-flt-history) checks both files with the fixed goal and dependencies.

The [public checkout](https://github.com/JUrban/verified-holtrace/tree/d36fbdea4fd734fb7b7f836330fcadb82345d958)
rebuilt the same `build/typed-wide` executable and checker section
[identified below](#checking-the-fixed-flt-history). A first unpruned
run on CPU 17 accepted in 300.002 s with 275.758 s user, 24.235 s
system and 34,684,260 KiB peak RSS. The [entry audit](tests/entry.py)
also passed on this file with 4,146 manifest rows and 59 disjoint
regions. A reproduction of the pruned run from a separate source
archive took 164.255 s with 145.965 s user, 15.794 s system and
22,097,236 KiB peak RSS. Both commands ran alongside proof builds.
Run `CPU=17 make run-typed-joined` or `CPU=17 make run-typed-pruned`.
Use the [six-order experiment](#all-six-orders-on-one-core) for a
controlled comparison of the pruned file.

[Five more fresh processes](benchmark/typed-joined.json) checked the
unpruned file with the same public build on CPU 17. All five accepted.
The median wall time was 289.416 s, range 288.681–296.821 s, and the
peak RSS was 34,684,260 KiB. Proof jobs ran on other cores and the
first sample overlapped a lifetime analysis. These times are unpaired.
Reproduce with `CPU=17 make bench-typed-joined`.

### Last use and peak live sets

The pruned trace has one named key per term declaration. For lifetime analysis we count wire declarations, including
any repeated ones, as separate nodes. Peaks in different rows can occur
on different lines.

| Resource | Pruned total | Pruned peak | Fraction | Joined total | Joined peak |
|---|---:|---:|---:|---:|---:|
| Addressable term slots | 212,606,319 | 4,171,415 | 1.962% | 363,373,411 | 6,049,128 |
| Reachable named terms | 212,606,319 | 7,384,673 | 3.473% | 363,373,411 | 10,574,707 |
| Addressable theorem slots | 109,639,392 | 261,193 | 0.238% | 207,386,250 | 262,639 |
| Theorem bodies including pending uses | 109,639,392 | 261,194 | 0.238% | 207,386,250 | 262,640 |
| Sequent cells | 234,489,498 | 342,264 | 0.146% | 415,503,935 | 344,156 |

The [analyzer](benchmark/live.cpp) scans the bytes once. It decodes
the zero-based, relative and shortcut indices and records the last
explicit reference to each term and theorem. Slot lifetimes run from
declaration to that reference. A declaration with no uses still occupies
a slot on its own line. A second calculation accounts for data kept
alive even when its wire index can be forgotten.

* An ordinary request keeps its operands and premises until the claim.
  An A record checks its witness immediately. The final theorem is needed at EOF.
* Each claim keeps all its hypotheses and conclusion for its lifetime.
  We retain each C equation and A predicate through EOF. These are the
  roots of the named term graph along with explicit term references.
* One pass over term declarations in reverse order extends the lifetime
  of each child through its latest surviving parent. Both children of
  applications and abstractions count, including the binder variable.
* A prefix sum of additions at birth and removals just after last use
  gives the peak. The header counts as line 1. Within one line all inputs
  and the new result count together. The [forward oracle](tests/live.py)
  recomputes reachability on every line of 12 small generated graphs.

Run `CPU=17 make live-pruned` and `CPU=17 make live-joined` after
conversion. The [wrapper](benchmark/live.py) checks file hashes and
totals against the C runs. See the [pruned](benchmark/live-pruned.json)
and [joined](benchmark/live-joined.json) results for peak locations
and counts at EOF. The offline analyzer itself used up to 10,607,812
and 18,579,548 KiB respectively in the initial runs.

On pruned FLT the reachable graph peaked at 1/28.79 of all declared
terms. A live theorem store would need about 1/420 as many bodies at
peak. These ratios describe a hypothetical store with last-use knowledge.
They exclude the input, names, types, projection cache, temporary nodes,
hash buckets, ID maps and the cost of deciding when to free entries.
The current checker does no such reclamation. No computed last use is
a trusted input or a premise of the soundness theorem.

### Transparent huge pages and hardware counters

The [optional launcher](src/typed_launch.c) uses anonymous Linux mappings
and `MADV_HUGEPAGE` for allocations of at least 128 MiB. The kernel
chooses the actual page size. On this host, samples of
`/proc/PID/smaps_rollup` during the two preliminary runs showed
13,322,240 KiB and 14,446,592 KiB of `AnonHugePages` respectively,
within 316 KiB of anonymous RSS in each case. Those runs accepted in
109.440 s (wide) and 93.827 s (compact).

The [next three processes](benchmark/page-counters.json) ran one at a
time on CPU 17 with concurrent proof builds on other cores. Each read
the complete pruned file and accepted the independent goal and 26
declaration checks. The counter wrapper and scaling method are described
[below](#measuring-reuse-in-the-named-dictionary). All four events ran
for about 75% of their enabled time. Counts are estimates for the entire
user process, including the launcher.

| Program | Wall s | System s | Minor faults | User cycles per inference | Instructions per inference | LLC load misses (M) | dTLB load misses (M) |
|---|---:|---:|---:|---:|---:|---:|---:|
| wide with huge page hint | 108.834 | 3.870 | 70,959 | 3,031 | 3,171 | 723 | 282 |
| compact with hint | 93.771 | 3.812 | 70,904 | 2,586 | 3,198 | 444 | 146 |
| wide, ordinary allocation | 152.145 | 14.534 | 5,724,214 | 3,926 | 3,170 | 1,053 | 649 |

For the wide checker the instruction counts agree within 0.1%, while
system time and user cycles both fall. The compact interner stores a
32-bit filter in the high half of each bucket and skips the chain on
a definite miss. With the hint it ran slightly more instructions and
incurred fewer misses than wide. These are single samples under varying
load. Generic hardware event definitions are processor dependent.
Use the separate repeated trials to compare with C.

After preparing the pruned file, reproduce the measurements with

```sh
CPU=17 make test-thp-entry test-counters
for name in typed-wide-thp typed-compact-thp typed-wide
do
    taskset -c 17 build/counters build/$name fermat build/fermat-pruned.50
done
```

The build compares each variant's checker bytes and character table
against the corresponding ordinary build. The page hint changes only
the external adapter. The entry and altered-dependency tests run on
both executables. The [JSON](benchmark/page-counters.json) includes
the SHA-256 digests of the executable, checker, character table and input.

### Page advice for both programs

`CPU=17 make bench-start-hints` times the linked starter against a
[separate C build](benchmark/reference-thp.py). The upstream archive
and original executable remain unchanged. The script copies the
verifier sources into `build/reference-thp`, checks the vector header
digest and adds `madvise(MADV_HUGEPAGE)` after vector reallocations of
at least 128 MiB, before zeroing new entries. It retains the upstream
growth policy, compiler flags and command-line interface. The typed
launcher requests the same advice on its large anonymous arrays.
Equal hints do not imply equal kernel page choices.

[Five alternating pairs](benchmark/paired-hints.json) on CPU 17 checked
the same warm 3,915,837,298-byte pruned file. The programs ran one
at a time in fresh processes. Proof jobs were active on other cores.
Both accepted every time. Times include process startup and exit.

| Program | Median wall s | Range s | Median user s | Median system s | Median minor faults | Max RSS KiB |
|---|---:|---:|---:|---:|---:|---:|
| C with advice | 126.002 | 125.548–128.078 | 117.323 | 8.862 | 1,310,659 | 23,052,636 |
| `typed-start` | 90.288 | 90.070–90.865 | 86.461 | 3.783 | 70,903 | 22,064,920 |

The median within-pair wall-time ratio was 0.717415, or **28.26% less
time** for `typed-start`. The C executable with advice has SHA-256
`97dec35e3a5f6e6d41f7e48db13c1801a9f438859cb7b94f2593ed6a958dce94`.
The [startup image and ELF](#linked-startup-trial) matched the trial.
The C program checks supplied axiom lines without enforcing the separate
FLT goal and declaration policy. The [unmodified C comparison](#all-six-orders-on-one-core)
is a different experiment.

The first run of this C variant on CPU 17 accepted in 125.660 s with
117.165 s user, 8.485 s system, 1,310,156 minor faults and 23,052,248
KiB peak RSS. After about 65 s, `smaps_rollup` reported 2,631,680 KiB
of anonymous huge pages and 14,530,584 KiB of anonymous memory.
Run `make reference-thp build/measure` and then

```sh
taskset -c 17 build/measure build/reference-thp/holtrace-verify --latency <build/fermat-pruned.50
```

### Measuring reuse in the named dictionary

`CPU=17 make bench-reuse` runs a diagnostic for this particular pruned
input. [The offline analysis](benchmark/live.cpp) assigns a reusable
slot to each named term when the preceding occupant has passed its last
reachable use. All 212,606,319 declarations fit in 7,384,673 slots.
The 850,425,280-byte assignment file contains the slot count followed
by one 32-bit physical slot per insertion. Generation took 51.10 s wall
and 10,607,840 KiB peak RSS on CPU 18, separately from checking. The
[tests](tests/live.py) check that every simultaneously reachable set
has distinct physical slots.

The [probe](benchmark/reuse.py) replaces just the named dictionary
operation, leaving the backing graph, logical IDs, projection and
theorem archive intact. The [replacement](benchmark/reuse.h) unlinks
the old key on slot reuse, scans the new bucket for exact matches and
stores the key, logical ID and next link. The lookup and deletion counts
exclude the direct head accesses. It aborts on a hit because this file
has one unique key per declaration. The [experiment](benchmark/reuse-run.py)
also runs the original dictionary with the same dispatch hook.
This is a test of the cost of the named hash table alone. It does
not measure reclaiming the full graph. The slot hints are unverified,
the probe has no soundness theorem, and it produces no acceptance verdict.

The [counter tool](benchmark/counters.c) uses Linux per-process
`perf_event_open` from exec to exit, restricted to user mode. It reports
raw values, enabled and running nanoseconds, or the error number if an
event is unavailable. For multiplexed events use raw × enabled / running
as an estimate. A zero running duration supplies no measurement. RSS,
CPU times and faults use `wait4` independently of the hardware counters.

The [five samples](benchmark/reuse-results.json) used CPU 17, ordinary
pages and the same dispatch hook. The reference row uses the original
eight-byte heads. The others have four-byte heads and the same set of
7,384,673 reusable cells. The first 128 MiB sample overlapped a file
digest on the same core. Its 151.32 s and all its raw counters are
retained under `excluded`. The repeat ran last and produced the same
lookup and deletion counts. Proof builds ran on other cores throughout.

| Heads | Wall s | User s | Peak KiB | Lookup steps (M) | Unlink steps (M) | LLC load misses (M) | dTLB load misses (M) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 32 MiB | 153.90 | 141.13 | 20,979,092 | 155.87 | 8.41 | 1,005 | 759 |
| 128 MiB | 142.16 | 129.25 | 21,077,652 | 44.76 | 5.41 | 913 | 649 |
| 1 GiB | 142.20 | 128.58 | 21,995,156 | 12.53 | 4.54 | 925 | 632 |
| 2 GiB | 146.55 | 131.88 | 23,043,476 | 10.26 | 4.48 | 968 | 639 |
| 2 GiB original | 152.98 | 138.38 | 22,097,224 | — | — | 1,041 | 650 |

The 128 MiB run took about 7% less time than the original and saved
roughly 1 GiB of peak RSS. At 32 MiB, the lookup work more than tripled
relative to 128 MiB and both miss counts rose. The 128 MiB and 1 GiB
times were within 0.04 s. This sample gives no evidence that fitting
the heads into 32 MiB improves throughput on this host. The extra slot
file, deletion cost, unchanged projection and retained terms all matter.
We have yet to measure reclamation of the graph itself or its interaction
with compact filtering and huge pages. The [compact page-hint result](#transparent-huge-pages-and-hardware-counters)
used neither last-use hints nor the diagnostic hook.

### Independent kernel replay of the pruned file

`CPU=18 make replay-single` finished with `SINGLE_REPLAY_OK` on the
3,915,837,298-byte file above. The [script](scripts/replay-single.sh)
starts HOL Light afresh, disables theorem imports, compares the claims
and checks the exact closed conclusion. The [source lock](REPRODUCE.md#source-lock)
identifies the unmodified HOLTrace restore worker. Its counts were

| Items | Total | Matched existing | Introduced |
| --- | ---: | ---: | ---: |
| Axioms | 3 | 3 | 0 |
| Type definitions | 25 | 16 | 9 |
| Constant declarations | 3,558 | 240 | 3,318 |

The kernel processed 568,791 types, 212,606,319 terms and 109,639,392
claims. The sole named theorem was `FERMAT_LAST_THEOREM`. The script
compared it against the statement fixed before restoration, checked
that the hypothesis list was empty and compared the axiom lists before
and after. The process exited successfully with 30,472.09 s user time,
253.96 s system time and 36,098,688 KiB peak RSS. The 9 h 32 min 16 s
wall time includes pauses during separate timing experiments. This is
an independent correctness check. The x86 checker consumes only the
proof file and its own initialized state.

## Conditions

Ubuntu 24.04.3, Linux 7.0.0-44-generic x86-64, glibc 2.39. Intel Xeon Platinum 8173M, nominal 2 GHz, 56 physical cores and 112 logical processors exposed by /proc/cpuinfo. MemTotal 263665776 KiB. No control over frequency or turbo and no exclusive host access. CPU 18 was pinned unless specified otherwise, with concurrent proof work on the host. Hardware cycles were unavailable under perf_event_paranoid=4.

GCC 13.3.0 (Ubuntu 13.3.0-6ubuntu2~24.04.2), GNU binutils 2.42. [Source revisions](REPRODUCE.md#source-lock) and [input hashes](scripts/setup.sh) are pinned. The reference build runs `make -B -j4 DSECCOMP= LIBSECCOMP= holtrace-verify holtrace-prune` in the release tree, with upstream `gcc -O3 -fwrapv -Wall -Wextra -g -march=native -mtune=native`. Debug paths and native CPU tuning can change the reference binary hash. [Makefile](Makefile) records all slice flags. The x86 implementation is assembled directly.

Each row uses five fresh processes reading identical uncompressed local files through stdin, with the file cache warmed by SHA-256. [The timer](benchmark/run.py) starts before launching [a small wait4 helper](benchmark/measure.c) and stops after exit and output validation. It includes process launch, reading input and result reporting. User and system times are separate medians in seconds. RSS is the largest child peak in KiB. These are warm-file measurements. The [separate input tests](#local-storage-and-compressed-input) include cold page-cache starts.

## Shared inputs

| Trace | Checker | Bytes | Inferences | Wall median and range (s) | User / system (s) | Peak KiB |
|---|---|---:|---:|---|---|---:|
| derive.50 | C | 106 | 5 | 0.00262 (0.00260–0.00409) | 0 / 0.00158 | 1836 |
| derive.50 | x86 slice | 106 | 5 | 0.00246 (0.00169–0.00261) | 0 / 0.00096 | 940 |
| synthetic chain | C | 7,000,099 | 1,000,004 | 0.38355 (0.38079–0.38661) | 0.36838 / 0.01398 | 26028 |
| synthetic chain | x86 slice | 7,000,099 | 1,000,004 | 0.01986 (0.01966–0.02128) | 0.01493 / 0.00398 | 7212 |

[The shared generator](benchmark/shared.py) repeats the V!! transitivity step a million times in the native format. Both programs accepted. The specialized slice checks the exact hypothesis-free beta equation in [DESIGN.md](DESIGN.md). C reports counts. Independent HOL Light replay checked both short fixtures against the exact term with an unchanged context. The long chain keeps eight terms and needs two live theorems. Its timing demonstrates the benefit possible for a very restricted regular language. It gives no evidence of parity on a general proof. Process startup dominates the short case.

## Library and Fermat inputs

| Trace | Bytes | C inferences | C wall median and range (s) | User / system (s) | Peak KiB | Early fixed beta slice |
|---|---:|---:|---|---|---:|---|
| prime.50 | 2,398,513 | 91,068 | 0.07727 (0.07648–0.07896) | 0.06683 / 0.00909 | 18860 | reject |
| hol_lib.50 | 37,503,246 | 1,335,789 | 1.21301 (1.21013–1.22155) | 1.06077 / 0.15001 | 257196 | reject |
| multi.50 | 878,049,841 | 28,085,600 | 28.54291 (28.29788–28.70519) | 24.77240 / 3.77408 | 5938732 | reject |
| Fermat segment 1 | 303,846,857 | 11,161,282 | 10.13003 (10.01041–10.24622) | 8.93298 / 1.18494 | 2008876 | reject |
| Same segment pruned | 193,188,431 | 6,739,926 | 6.35690 (6.32591–6.44034) | 5.60841 / 0.75692 | 1264300 | reject |
| [Single-file FLT, pruned](benchmark/single-pruned.json) | 3,915,837,298 | 109,639,393 | 137.35619 (135.89522–138.71096) | 120.71649 / 16.66969 | 23052332 | unsupported |
| [Single-file FLT, unpruned](benchmark/single-full.json) | 6,775,192,809 | 207,386,250 | 235.429 (234.283–237.413) | 204.215 / 31.203 | 41919404 | unsupported |

C accepted all seven measured rows. The last column refers to the original fixed beta slice. The [typed executable](#single-file-fermat-proof) accepts both full Fermat files. It takes axiom statements as given. Independent replay confirmed ONE_OR_PRIME for prime.50. The two library files are collections of theorems. The first generated segment is a prefix of the FLT development, with no imported theorems. A fresh HOL Light session restored this segment with three axioms, 610 definitions, 50 type-definition theorems and 18,413 exported names. The pruned segment retains dependencies of all exported names. The pruner was idempotent on this file. The cut points and live theorem names may change across OCaml runtimes. The historical trace described in the handoff remains unmeasured.

Run `make benchmark` and, after the first cut is complete, `benchmark/segment.sh`. Raw samples with SHA-256 and exact outputs are in [reference.json](benchmark/reference.json), [native.json](benchmark/native.json), [slice.json](benchmark/slice.json) and [segment.json](benchmark/segment.json). Regenerated results go under build/.

## Binary identity

| Artifact | SHA-256 |
|---|---|
| C holtrace-verify | `89f5ba894c30aabfec4fdee70f940fbb6b2d94d1f5803225e4c3915ff60ef0b4` |
| slice ELF | `a7b2165b4cb7c127c6698b2a9d5748235c07a14094967751546fb65f6af0a98f` |
| walk.o | `287ff2432cce78e332768bdf4d5b6a10557ca1b4fcac77d29d8deae6d7745e28` |
| 33-byte .ht_code | `93cc8849f27d719898b2a22ccc69d32756252315519463ec26f85058ec884a5c` |
| 65536-byte .ht_table | `98c2fc59e8d1aafbc022d93985c8801ef41a9dee6abd9569f3c90a171ff278f5` |

A separate source checkout and setup reproduced the slice, object, code and table hashes. Only the subroutine and its table are connected to the proof. [SOUNDNESS.md](SOUNDNESS.md) explains the launcher.

## Profiling

The independent C checker sustained 30.76 MB/s on multi.50. [profile.sh](benchmark/profile.sh) uses a separate instrumented build with -pg and -no-pie. The profiling copy retains the inherited descriptor limit so gprof can write gmon.out. [The flat profile](benchmark/profile.txt) attributes 32.27% of sampled self time to term_new_eval, 9.38% to subid, 8.33% to term_is, 6.08% each to type_is, type_new_app and finish_T, and 1.31% to hypotheses_extract_th. main accounts for 13.78% including inlined code. These percentages exclude kernel work and are sensitive to instrumentation, inlining and symbol attribution. In particular gprof's tag_A count disagrees with actual type-definition frequency. No separate cost of I/O, allocation, interning or reclamation can be inferred from this profile. The reference retains the global arenas and truncates temporaries after checking each theorem.

[The instrumented census](benchmark/census.py) counts reference forms directly in subid_core, excluding literal arities. Run `python3 benchmark/census.py build/first-pruned.50 build/multi.50` after the segment benchmark. [Counts by tag](benchmark/census.json) show that 37.57% of references use one of the ten backward shortcuts in the pruned segment and 36.90% in multi.50. On the latter, 188,115,197 of 298,105,497 references still need base-32 decoding. Application records account for 163,927,311 references.

One coverage issue appears in the pruned segment. Line 36855 defines one with `C!one`, followed by two declarations and then a new inference at line 36858. The pruner retained the context change without the theorem claim. This accounts for a difference of one between the C inference count and the theorem count. Context extensions must take effect at the inference itself even if no corresponding t line survives.

## Isolated base-32 optimization

[The numeric test](tests/scan_traces.py) instruments a separate reference parser to cross-check value and cursor against [the new scanner](src/scan.S). Across prime, hol_lib, the pruned first Fermat segment and multi, all [240,075,054 comparisons](benchmark/scan-traces.txt) matched, including literal arities. Run `make scan-traces` after the segment benchmark. The guard-page regression covers every pair of octets, specific overflow boundaries, empty input and 100,000 seeded cases.

[The microbenchmark](benchmark/scan.py) extracts the 42,741,950 numeric magnitudes from the first pruned segment in parser order with an LF after each. It preloads 130,799,877 bytes and times a loop with an indirect function call per number, cursor advancement, delimiter check and checksum. It excludes file I/O, extraction, theorem replay and the rest of ID decoding. CPU 18, six samples each, alternating ABBA, in each of two link orders. The harness extracts the linked candidate's symbol bytes and checks equality with the proof input.

| Trial | Link order | Scalar median (s) | Unrolled median (s) |
|---|---|---:|---:|
| [Initial](benchmark/scan-initial.json) | Scalar first | 0.43797 | 0.40641 |
| Initial | Unrolled first | 0.45198 | 0.42072 |
| [Repeat](benchmark/scan.json) | Scalar first | 0.44301 | 0.41182 |
| Repeat | Unrolled first | 0.44333 | 0.41086 |

The [baseline](benchmark/scalar.S) is the routine from commit 1ea2525 with 64-byte entry alignment. A [preliminary unaligned variant](benchmark/scan-unaligned.json) with two unrolled add instructions was faster in one link order and slower in the other. The retained version aligns both routines and uses lea in both unrolled steps. Its medians were 6.9–7.3% lower. This is a joint effect of changes in code and layout on these inputs and this host. It does not measure a speedup for the checker. Reproduce the retained comparison with `make scan-benchmark`.

The retained scanner has 125 code bytes with SHA-256 `d023b81d28653beaaae52c0daaa4197b5f20d170951fea3afec922d9e1426fb7`. Its digit table hash is `ca64515dc9145023e763b83bd05d0c8c4e7b8f2f17117d28f49ece1170fbb05e`. The shared object hash is `b18e8c0c6bf97a94f174403b6abce8b4acf2316aa070f2d52755cb00f1f4db38`.

## Full numeric references

`make index-traces` calls the [x86 ID decoder](src/index.S) on every non-arity subid invocation in the reference reader. All [381,057,377 distances and cursor positions](benchmark/index-traces.txt) matched across the four inputs. [The direct test](tests/index.c) also checks rejection against an independent unsigned 128-bit computation. It covers twelve arena sizes through UINT64_MAX, all one- and two-byte inputs ending at a guard page, overflow, padding, missing digits, and seeded random runs. These are differential tests, with no speed measurement for full ID parsing.

| Artifact | SHA-256 |
|---|---|
| index.so | `ff1dd8b0b55f7f9a315f9a0e1d87543187615b77098d70698a090f0c532bb243` |
| 292-byte .text | `d7a633fb0c4172850de18458ab74daea9b1907dc9e823f9900b06388ac037529` |
| 512-byte .ht_classes | `201f78132d1c709950194015c2cd47a0a29baa065579700f5a030cb8937b02b6` |

## Coverage beyond the fixed machine grammar

[The pure fixture](tests/pure.50) has SHA-256 `8c1865cea3eeaaa798d1e865067900c06e3645e267df357523a992e1e03d61e2`. [The generator](tests/pure.py) builds a single connected derivation of the exact fixed target using R, T, S, F, E, B, V, U, P, Z and V. It has 253 bytes, 51 lines, eight types and 19 terms. Independent C verification accepted all 11 inferences. Independent kernel replay checked theorem 10, the export HT_PURE_BETA, and unchanged axioms, definitions, types and constants. HOL evaluation computed the same conclusion directly from these bytes. It also checked the two shorter fixtures and rejected 17 mutations including reversed type substitution, a nonvariable binder, wrong combination operands, a duplicate name and an unauthorized axiom. The x86 slice rejected the mixed trace as expected. No general checker timing is claimed.

A fresh Git archive of 3cfb24b reproduced the slice, scan.so, index.so and their code and tables byte for byte. The independent build ran setup from pinned source and cached compressed downloads, passed the regression suite and replayed the machine and semantic proof gates at that revision. The later functional reference proofs use the same machine bytes.

## Word arena and reference resolution

`make fetch-traces` replays each C reference on [ht_fetch32](src/fetch.S) with a prefix of a synthetic arena initialized using [ht_put64](src/put.S). Multiplication by a fixed odd 64-bit constant assigns distinct words to absolute slots. Each loaded value and suffix length agreed with the independent C index and cursor on [381,057,377 references](benchmark/fetch-traces.txt). This exercises real wire inputs with synthetic stored values. It measures no theorem-checking throughput. The direct tests cover guarded input and arena memory, capacity errors, sentinel-valued entries and attacker-controlled distances.

| Artifact | SHA-256 |
|---|---|
| arena.so | `0557bcd5eb83313f5f9c7d775677579930c4ed78768e6f6a0e6a64ae2554274c` |
| 21-byte lookup | `f9ce8fc1f122cd59164df54bb223513bc6a39190d5832e39ab8547d17042592f` |
| 16-byte append | `dc89d77883ef6bb6c71c20369cbdc4a2135bce5d733bacee401676d0abc16b38` |
| fetch.so | `53aea0c2b2bf0566d06f4aa5bb19079cd91f3f81e0a5d8d6c35477e505936a18` |
| 319-byte combined routine | `2aa76412eafd236483ac2ab660fc9a3785ffb59afde07dc78f856da37da71620` |

## Segmented Fermat progress

[The first nine closed segments](benchmark/segments-9.json) total 2,736,023,463 bytes and 93,959,623 C-reported inferences. The independent HOL session restored them with a running table of 76,423 exported names, three axioms, 2,408 definitions and 60 type-definition theorems. Each C measurement in the snapshot is one invocation in the concurrent upstream run, outside the five-run protocol above. The manifest counts inferences differently from C, particularly for imported theorems. The replay hook counts resolved axiom requests separately. The [reporting script](benchmark/segments.py) records these as distinct fields. The snapshot establishes neither the final links nor the FLT conclusion.

## Definition fixtures

[truth.50](tests/truth.50) is the first 47 lines of the pruned first Fermat segment. It concludes the named theorem HTL_1. [conj.50](tests/conj.50) extends it to 99 lines through the definition of conjunction, 473 bytes and 18 inferences. [omitted.50](tests/omitted.50) is a 115-byte variation in which C installs T but the pruner can omit its theorem. Bernstein's checker accepted each. Independent kernel replay matched TRUTH, AND_DEF and the reflexive equation T = T with unchanged context. The fixed executable rejected all three.

Changing the final claim of truth.50 from t9 to t7 replaces the constant by its definition. The expansion-only interpretation gives the same answer on both inputs. C reports a conclusion mismatch. The named HOL reader proves acceptance of the original and rejection of the mutation. The clean proof suite also tests ten definition mutations, a hidden type variable, reserved names, and a repeated type variable whose two instances must agree.

## Isolated interning performance

`make intern-benchmark` extracts all 12,147,554 declared application child-ID pairs from the pruned first Fermat segment while the C checker verifies it. Each pair fits two 32-bit fields. Every pair was distinct. [The sample](benchmark/keys.py) contains no temporary terms generated by kernel rules. It is an insertion-heavy test, with no reuse of identical keys. The input of 97,180,432 bytes has SHA-256 `0969ca3fdf6505d78d6d8f6d777915d5dd836ced287d074c65c5ee69906f746f`.

[The timer](benchmark/intern.c) measures a single pass in RAM, excluding key extraction, loading, allocation, initialization and the post-run chain scan. The caller uses the top 24 bits of a multiplicative hash to index 16,777,216 buckets. [The driver](benchmark/intern.py) checks linked machine bytes, alternates conditions on CPU 18 and compares entry counts and returned-ID checksums. [Raw times](benchmark/intern.json) cover six fresh processes per condition per link order.

| Median seconds | Composed 86 bytes | Fused 55 bytes | Fused with experimental caller prefetch |
|---|---:|---:|---:|
| Composed linked first | 0.52827 | 0.44682 | 0.32357 |
| Fused linked first | 0.53060 | 0.45569 | 0.32751 |

Fusing the loop saves 14–15% of the measured time in this test. The additional prefetch 32 keys ahead is an unverified C harness experiment using a buffered key array. Whether comparable lookahead is possible during actual decoding is open. None of these numbers includes the rest of the checker. The 86-byte routine has SHA-256 `e6ebf65d5d8fa05dd40a54a1c8dad58bc2d2f6f0dde6738c79322ce7ef76e6da` and the 55-byte routine `91f4d01c7d60cbbfc5b671643dca36632b0ce67324330f3a5836f34f5fc98960`.

## Application type test

`make app-traces` compares the linked [59-byte routine](src/app.S) with the C type judgement. Across [six inputs](benchmark/app-traces.txt) it produced the exact application keys on 69,531,417 declarations. Replacing the domain operand or the result type by the function type gave 139,062,834 rejections. [The harness](tests/app_traces.py) uses the upstream structural comparator to number types, treats other type constructors opaquely and supplies the resolved operands. This is a differential component test. It gives no machine verification of extensions or of the enclosing C reader. [The direct test](tests/apply.c) also constructs separate pure type and term dictionaries, calls the combined routine, and exercises guarded memory, capacity and duplicate handling.

| Artifact | SHA-256 |
|---|---|
| bind.so (13184 bytes) | `357739a3ad43a260692e4b4a797dea32c34108ff75ec796ae8e5dce28b4cbd7a` |
| rawbind.bin (77 bytes) | `4ecc213c81040e9ab8124ad77cf6a53be641fc517ceda1bdda7f609a66a955d8` |
| node.so (13184 bytes) | `6544357110d2abebbb4263b79ba0589a34206415249a15f636b9943b2523f514` |
| rawnode.bin (124 bytes) | `06e707d0433cc9b79bb3532d6f6b8d56bd39e0e915a5d3d5490278f35e2efbad` |
| app.so (13184 bytes) | `d405ec055d6d52a4f51bbbe96b04dd0aee7e268a1f78036ca3c3ce75fa8f3a75` |
| rawapp.bin (59 bytes) | `56784b20c7abdfa0ab869a060ea37b27966f265c61388ff3059a29d9656baa39` |
| apply.so (13184 bytes) | `fe7f1899b3520519142b0cf64749d3c7fed489d8467725cf69ff30ad7735f564` |
| rawapply.bin (172 bytes) | `39af036a652bc849a2a675deda50ea1529cf09fa85bbceca6f097f1da25e00f2` |
| pair.so (13296 bytes) | `1c7ba86572ca8f4bca3827710461d702daaf9bb1d47f0f7b8e67eaedf25f7566` |
| rawpair.bin (365 bytes) | `95e24fab61aadbe346f6eb1fc9b80c61bb2f89048157fd95a4967171d60c40d8` |
| args.so (13296 bytes) | `31ef5a937c87afc5e6b323520554366f067aa1c685827ba06da15dac99e75dcd` |
| rawargs.bin (419 bytes) | `d530057946eaff1d059bd3e867aba42bbf334ee815b13221f56cbd869772988d` |
| comb.so (13296 bytes) | `8b2d7a24348a603aff9b636d844dfe98822e3e0b71c305e2b8ffa3adc8c8b38b` |
| rawcomb.bin (666 bytes) | `80f1405a31f98ee07dc83dcb693ed82112dbe8d8cf6a954e27be88525a0ec5d1` |

## Individual application declarations

`make comb-benchmark` extracts all 12,147,554 e payloads from the pruned first Fermat segment, 65,877,459 bytes excluding opcodes and line feeds. [The profile](benchmark/payloads.txt) counts shortcuts (S), absolute (A) and relative (R) IDs. The type operand uses absolute encoding 11,859,254 times. The three bytes `0@!` alone account for 1,215,344 applications.

[The harness](benchmark/comb.c) uses preloaded reference slots from the instrumented C checker, opaque term IDs derived from declaration positions and the required function type records. It creates a separate, empty application dictionary with 2^24 buckets and prefaults the output and dictionary arrays. The timed loop includes writing each pair of returned IDs. Outside the loop it validates each stored key and result type. Each mode inserted the same sequence of distinct keys and gave the same ID checksum. [The driver](benchmark/comb.py) compares linked bytes for the three symbols and class table against the proof inputs. The [six fresh processes per condition](benchmark/comb.json) ran on CPU 18 in rotating order.

| Timed call | Input supplied | Median wall seconds | Range |
|---|---|---:|---:|
| ht_bind | Packed key | 0.5192 | 0.5181–0.5292 |
| ht_apply | Resolved references and type ID | 0.7506 | 0.7424–0.7539 |
| ht_comb32 | Native payload and length | 2.1319 | 2.1109–2.1603 |

The modes read different input representations. Their differences include changes in memory traffic. These measurements exclude prefix construction, line framing, theorem inference and file I/O. The supplied synthetic state exercises the instruction paths without establishing the semantic prefix invariant. The measurements give no full-checker comparison.

## Abstractions and declaration updates

[The direct regression](tests/apply.c) inserts a Boolean variable and a function, builds an application and abstracts the variable. A sequence of duplicate declarations checks that the slot count grows independently of the dictionary count. The test compares the joined machine calls with an explicit split between checking and storing, checks rejection of three non-variable binder shapes with matching result types, and uses inaccessible pages to test early exits on full arrays. The earlier payload timings exclude the additional caller code.

| File | SHA-256 |
|---|---|
| abs.so (13296 bytes) | `c503db388750f99eba33cb11d4f80125411396069c963df9a80d800dda12be88` |
| rawabs.bin (631 bytes) | `726585219486db1737bc86670192cca161d3d2fb3a700255697dca14cae08ec1` |
| emit.so (13184 bytes) | `3a2d816ab023867876cbd6c0fd9c06a2bf16075d6beabcfc5a39c21d6aaa03e5` |
| rawemit.bin (35 bytes) | `89447649c4dd53b1705afe5a0fba2f2d2f5742601dd3093c1bc875d6f1bb45de` |
| extendcomb.so (13304 bytes) | `85d370f01193b52e69cf8c510ec7ba92341a39f0e418527b4741049e8ace4c8c` |
| rawextendcomb.bin (774 bytes) | `b72ddda5287c4db8f5ecf5dda0a6e3ed2c7a15182b1f4fd68f79dc3f9fdccfb1` |
| extendabs.so (13304 bytes) | `f7407863e07e098502d2f39536e59ca4e3fa0e24020bc93d0cbe0cb71b6b1839` |
| rawextendabs.bin (739 bytes) | `03d13ced5475bd15bdc589afc7881093498e7fb40a859c2eb84371ee74e86808` |

## Symbol and type dictionaries

[The symbol test](tests/name.py) compared all key records and returned IDs for 199,003 distinct suffixes against a Python dictionary of byte strings. It included all 256 one-byte names, embedded zeros, suffix sharing, a page-long string, seeded random inputs, guarded reads and exhaustion during an insertion. [The type test](tests/publish.c) checks duplicates, the zero key and both capacity cutoffs against guarded slots and records.

| File | SHA-256 |
|---|---|
| name.so (13184 bytes) | `486bc635af075066ca08c34c06a16b6f9516c199c5bfa59d8bce8071db7edad4` |
| rawname.bin (152 bytes) | `d5a0ed1fb4cf6f6412ecc173159b0c09eedd4fcafad6b3b2f7ab0e63636837be` |
| publish.so (13184 bytes) | `8a43d555b2960f7094e62b4d77ac474f0a45f5aa03515f09235cc11204e53063` |
| rawpublish.bin (126 bytes) | `8bf2c4e150fbe9553b07f91f908d6666a020e74d2d38a9720387a5dff23faf40` |

[Type variable tests](tests/tyvar.c) track name and type counts and reference slots through reuse, suffix sharing and capacity failures. [Keyword tests](tests/token.c) check all octets at every position in lengths one through seven, with zero and 255 padding, at both edges of a readable page. The [ID tests](tests/index.c) compare the packed function key to a C model on every two-byte prefix before "fun", including invalid byte pairs. They also cover longer references and damaged keywords.

| Artifact | SHA-256 |
|---|---|
| tyvar.so (13184 bytes) | `4c62edc199e605989532feaff03e1d7b7bfe09a2c99e01962de5ab6db303931a` |
| rawtyvar.bin (338 bytes) | `cc2cba7a56664ce3f72a717bd665f9b2344cf12eff9d2e3d32aa1bf24b8ef394` |
| token.so (13184 bytes) | `10156d4cc5b4ba8719882381b3761ab0942133a465d724e8967cf8c24c6966dc` |
| rawtoken.bin (37 bytes) | `95992e354b48a091a61065d46f45a3917e1a56e200b5f6d6c698411bdc587bbf` |
| fun.so (13296 bytes) | `de36593981c3eb080ac01cb21c447589c922ca26e0da24e5cbd8e439338c2eae` |
| rawfun.bin (474 bytes) | `da3ded07564486724e158bca8e244a4683105a97943eb06d8655324d417f3243` |

[Constructor tests](tests/index.c) replace each byte of five representative b payloads with all possible values, including the original. [Mixed declarations](tests/constructor.c) exercise both a and b on a single dictionary, including nested function types, alias slots and exhaustion. [Term slot tests](tests/publish.c) check the high and low halves of the stored reference across duplicate terms at capacity. [Variable tests](tests/variable.c) distinguish the same name at different types and reuse a term for different wire IDs representing the same type.

| Artifact | SHA-256 |
|---|---|
| tycon.so (13296 bytes) | `e56823e4cc65111677c72604227a4392b001eb4e73d9d97788a32a538a07d399` |
| rawtycon.bin (578 bytes) | `760a2323390454dae5237413af8757724c66f7444ec378c85f1084e16a810c66` |
| constructor.so (13304 bytes) | `86a601a7d9c903611700361d3cd945ed2b5cfee6b10ee5cefe53141f061c80f4` |
| rawconstructor.bin (760 bytes) | `fa5771d2d45339d3eafa99b52a32a249522ef46ee2f5a3a3e567d1ea533bc6a6` |
| atom.so (13184 bytes) | `b48235ba52e6886aa6ab7b8f0e6911ffa3d2c7ab391c62239b3e2311f705c2b9` |
| rawatom.bin (153 bytes) | `1616ed17af4ff8f8dd3356c32e2393aac6a3f50e4469d8ef8e7d685f222a662a` |
| variable.so (13304 bytes) | `7937546fd25a9a4b7417bec0bbf7d3181fd4ae87c160510e5093c8a0b7d7675e` |
| rawvariable.bin (723 bytes) | `219ae8b38ef0d7055e66c5a0d3143ce3870fc1d91423ccf82f89b678a04c73b8` |

[Primitive tests](tests/primitive.c) use guarded type records, including Bool at ID 3, non-function types, two large child IDs, incorrect domains and wrong result types. [The declaration integration test](tests/declarations.c) sends the eight type declarations and nineteen term declarations from pure.50 through the corresponding a through f handlers in order. It checks every term key and both fields of each term slot. It then tests choice, an alias and malformed records. It skips inference, claim and name records, so this is strictly a test of declaration processing.

| Artifact | SHA-256 |
|---|---|
| unfun.so (13184 bytes) | `89c06ba9fa5deeb1d0012bff2442ae541258104a932bf0c8ec1b9a0eb260c8c8` |
| rawunfun.bin (46 bytes) | `f146a65fbaa71131c5fba63150d8b71b2ad5f398fa9c86c829c1237a28081ee5` |
| predicate.so (13184 bytes) | `9365c053501837cb4712576d864ba8dca359e9ced73937ab24334b56df571d7c` |
| rawpredicate.bin (77 bytes) | `5ef5ced8039e246a7e5880e91e72865ae0f6fe13272db3ccec3a136348eb4b35` |
| primitive.so (13184 bytes) | `4f337e9cd9a7de8eea212b46d27feb5b644123e3efa30915cfccd8f8ce8229fb` |
| rawprimitive.bin (141 bytes) | `a61efd7fbac97656af04bfb571f6b62d64ffd6a33e9fc65adbbf1a911002281c` |
| constant.so (13304 bytes) | `125dca274b56a43a71e2a9811f93d24aca1013309680f6051dfa549ba123463b` |
| rawconstant.bin (716 bytes) | `9deceb9b6b5c8884680d0d158e9d9c0527a7671c0e7bc399e1fb0f5910105d99` |

## Forward processing

[The machine framing test](tests/line.c) checks every header byte mutation, short inputs, all byte pairs, every possible position of the LF within one page, and buffers ending at an inaccessible page. On [four real traces](benchmark/line-traces.txt) the header, line and record routines agreed with independent scans across 1,111,140,031 bytes and 146,351,407 records. Reproduce with `make line-traces`.

[HOL evaluation](proof/stream_examples.ml) derives the exact hypothesis-free beta equation from pure.50 with the forward function. Its reduction rules exclude the equivalence theorem. Eleven negative tests cover empty input, a wrong header, a nonprintable byte, a blank line, ill-formed or incorrect instructions and claims, a missing final LF and a pending instruction at end of file.

| Artifact | SHA-256 |
|---|---|
| line.so (13184 bytes) | `208737f9ce79bac2441d524b7986ca8d4293a09d9f5a6e70ff2b7e68506186d2` |
| rawline.bin (49 bytes) | `1704f324e0cfefafa3b4f480e133ed66640fca4b01a7b04544dfd748c4ec134d` |
| header.so (13184 bytes) | `d7eaa72ddda7d6441c1d6898a3d26f328ca2a4b152e5f9f12af5fcbf09454cca` |
| rawheader.bin (55 bytes) | `9d8df4c704622ce0d624a1f40bdad3b708fec7d7edaa5843b5c366189c7cdd57` |
| record.so (13184 bytes) | `2371588a7d039075eb30361e504081e4d4f10a70109bc97d1f3ae728f165a184` |
| rawrecord.bin (87 bytes) | `58988998483b1e1acdf51ad0845f35f709ca0ec84fbafae6da42e6f7bc27385a` |

## Driver and dispatch

`make test` exercises the [control flow](tests/drive.c) with a C callback, including deliberate early stops at every call in pure.50 and a million-record input. The [declaration test](tests/declarations.c) runs the assembly driver and [dispatch](src/dispatch.S) on independent arrays. All dictionary keys, collision links and slots agree with calls from C on pure.50. Removing each of the 27 declaration payloads one at a time resulted in failure before EOF. Type and term slot limits one below the required capacities also caused early failure. The harness skips the other 23 records.

| Extracted bytes compared with the linked test | SHA-256 |
|---|---|
| rawdrive.bin (229 bytes) | `16ad26663feab851e6ab67fd19445ce5171d7a66e14156a6ed0b6a2d8936b7bc` |
| declprefix.bin (4904 bytes) | `fce4d179b5ffde3163df21db47e26b8c34789ef848bddb1a9160f2b7971cd6b0` |
| fixedprefix.bin (5422 bytes) | `54e5901da208dfe875a734924dfe7998ad663f0688f67812181066539322d00f` |
| queueprefix.bin (5990 bytes) | `b53b8e39e094fb15ba4cfe4f7072894f678ef72387283632df1049164a319298` |

At the 5422-byte milestone the queue test passed the original pure.50 through this prefix and inspected nine fixed-arity instructions when their claims arrived. It also checked 27 bad prefixes covering missing and surplus operands and a second inference while one is pending. A test callback counts claims and stands in for the two substitution instructions. It accepts no mathematical result. The [guard-page test](tests/index.c) compares the assembly slot decoders against a separate C model, including two references with different array bounds.

An anonymous clone of [5015034](https://github.com/JUrban/verified-holtrace/commit/50150342b59d9d7007db48690180a9a96c03b331) passed `make reference` and `make -j2 test` on this host. The rebuilt fixedprefix.bin matched the development file byte for byte. This check covers the published build and test workflow. A complete formal replay separately requires `make setup` and `make prove`.

The queue prefix now stores the pair header at byte 288, after the claim and projection fields. This changes only the last 568 bytes of the prefix. The [nine-rule build](HISTORY.md#nine-rule-executable) uses the same prefix. Its extracted section has SHA-256 `97731a7942d8493d2c4c7bc17d2218804f6d8667a25fd57a3c8dcb985689df68`. The eight-rule binary was unchanged.

The [current observer](tests/fixed.c) receives the outputs of the 5990-byte prefix for all 11 inferences of pure.50. It checks all ten operand forms, including the theorem slot, pair order and stable references across intervening declarations for S and T. Variants exercise zero and two pairs, 39 malformed prefixes, small capacities and a canary past the array. The observer advances the theorem count on each claim without validating the sequent. The [separate decoder test](tests/index.c) covers a million references with a guard page.

## Comparing hypothesis lists

Using the pinned 20261122 verifier, [the diagnostic](benchmark/claim_order.py) runs the ordinary C checks and also computes a second hypothesis list for each claim. It applies the [Model list policy](benchmark/claim_order.c) to the same parent claims. For E, P, V and Z it keeps the last representative in each alpha class after any Z filtering. For S and T it saves the mapped hypotheses before sorting and removing duplicates. Assertions check mutual coverage modulo alpha. All counts below are local comparisons. A difference does not change the inputs to later comparisons.

| Trace | Accepted claims | Order only | Duplicates collapsed by C | Different alpha representatives | Total differing lists | Claims where C renamed a binder |
|---|---:|---:|---:|---:|---:|---:|
| pure.50 | 11 | 0 | 0 | 0 | 0 | 0 |
| prime.50 | 91,068 | 999 | 4 | 0 | 1,003 | 211 |
| hol_lib.50 | 1,335,789 | 19,081 | 35 | 0 | 19,116 | 2,181 |
| Fermat segment 1 | 11,161,282 | 320,079 | 53 | 21 | 320,153 | 201,108 |

The three difference columns are disjoint, with unequal lengths classified first. Renaming is a separate, possibly overlapping count. It measures the C implementation adding primes during substitution. Model specifies freshness abstractly, so the diagnostic cannot predict Model's fresh string. It uses C's term construction, alpha test and substitution, with the original named symbols and types. It does not evaluate the HOL checker over libraries or measure whole-trace acceptance. Those traces require additional rules. For example, prime.50 has its first list difference on line 617, an EQ_MP claim.

Run `make reference` and `make claim-order` to reproduce [the small traces and libraries](benchmark/claim-order.json). With the first unpruned cut available, reproduce [the segment results](benchmark/claim-order-flt1.json) with

```sh
python3 benchmark/claim_order.py build/flt/run/seg.0001.50 >build/claim-order-flt1.json
cmp build/claim-order-flt1.json benchmark/claim-order-flt1.json
```

[order.50](tests/order.50) isolates an EQ_MP claim with the two hypotheses in HOL Light order. [collapse.50](tests/collapse.50) substitutes a for z in a proof with both assumptions. C accepts both and rejects [alpha.50](tests/alpha.50), which changes a bound name in the conclusion of REFL. The last example intentionally distinguishes exact syntax from logical equivalence.

## Candle replay

[Five fresh processes per trace](benchmark/candle/README.md#measurements) replayed prime.50 and the first Fermat segment through the Candle kernel with a separate HOLTrace reader. Median replay took 0.265 s for prime, 58.50 s for the full first segment and 36.62 s for the pruned segment. Including interactive startup, export and exit, the corresponding wall times were 7.97 s, 71.08 s and 48.84 s. This experiment uses file input and host-timed output markers. The independent HOL Light replay checks the encoded prime target and axiom statements. The Candle reader is unverified and the segment runs establish no FLT conclusion.

## Eight fixed-arity rules

[The 171-byte fixture](tests/eight.50) uses 5 types, 12 terms and 9 claims. All eight instructions contribute to the final theorem. The pinned C verifier accepted the trace. A fresh HOL Light replay checked theorem 8, its empty hypothesis list and unchanged context. Regenerate with `python3 tests/pure.py` and reproduce with `make test` and `make replay`.

A separate [assembly path](src/claims.S) appends 632 bytes after the 5,422-byte prefix. The 6,054-byte concatenation has SHA-256 `17d501e3e6cfae5eefac74273a8911d88b67fbf2e19cf3476c5471edc77e0346`. The build compares these bytes against the linked test executable. The decoder writes absolute term positions into the next free interval. The final position is the conclusion. The pending opcode and theorem count change only after validation. The path rejects names and S and T. A [C test callback](tests/claims.c) implements alpha comparison, both hypothesis inclusions, rule checks and exact final-goal comparison on small fixtures. Its recursive traversal is intended only for these tests. The positive result still depends on this unverified code. No verified checker speed is attributed to the harness.

A second harness entry includes the [x86 EOF path](src/target.S) and [exact goal comparison](src/goal.S) before the C rule callback. Its 6,439-byte prefix has SHA-256 `1a7c22326a29df57b0404a614d99f0282bc9dc9ef0daca29265936cefe5035ef`. Both entries run the same tests including a free variable in an ABS assumption, duplicate and reordered hypotheses, capacity failures, pending rules and the wrong variable names q and pp. The aggregate result still depends on the C rule callback.

## Projected terms and sets

[Five-run measurements](benchmark/projection/README.md) on already decoded segment 1 found a median of 2.489 seconds to project 20,114,456 declarations using a free-variable filter and 0.288 seconds to sort hypotheses and check the sets for 8,435,605 fixed-rule claims. Adding a direct-mapped cache halved the remaining binder visits but increased median projection time to 2.622 seconds. These C experiments omit several checking steps and have no machine proof.

## Independent Candle replay of linked cuts

[The first nine segments](benchmark/candle/README.md#linked-prefix-in-one-session) passed in one Candle session with 50,021 imports resolved from earlier closed exports. Candle took 887.77 seconds wall time including startup. Segment eight took 321.49 seconds of replay alone. The logs agree on context counts and import resolutions. The Candle harness remains unverified and this prefix contains no final FLT verdict.

## Eight-rule executable

`CPU=18 make eight-benchmark` after setup generates three inputs under
the 16 MiB adapter limit. The [generator and runner](benchmark/eight.py)
alternate five pairs of fresh processes on one logical CPU. Each pair
reads the same warm file. The [record](benchmark/eight.json) includes
the verdicts, exact binary, code, table and input hashes, wall time,
user and system CPU time and peak resident memory. The [verified
call](proof/eight_semantic.ml) includes parsing, all eight fixed-arity
rules, claim comparison and final target validation. Timings include
the external adapter. The reference checks the trace without the
additional fixed target test.

| Synthetic input | Inferences | x86 median | C median | C / x86 | x86 peak KiB | C peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| Shared | 720,000 | 0.1170 s | 0.4171 s | 3.57 | 37,676 | 108,460 |
| Distinct | 720,000 | 0.7045 s | 0.4238 s | 0.60 | 461,484 | 109,356 |
| Nonempty | 560,000 | 0.1253 s | 0.3899 s | 3.11 | 42,156 | 146,092 |

The first two inputs repeat [a nine-step proof](tests/eight.50)
80,000 times, adjusting absolute references in both. The first uses
the same variable throughout. The second uses a different variable
for each copy, ending with p. This changes symbol lengths, the number
of distinct terms and the pages touched by dictionary operations.
The third repeats [the nonempty ABS fixture](tests/abs.50) 80,000
times. These workloads are small proofs with high structural repetition.
They cannot predict the cost of substitution, extensions or FLT.

### Fewer hash buckets

`CPU=18 make compact` builds in a [separate directory](scripts/compact.sh).
The index uses 19 high bits of the same multiply instead of 24. This
concentrates bucket accesses in fewer pages. Collisions still require
a key comparison. The virtual reservation is unchanged. Before timing,
the script runs the regression suite and both proof replays from scratch,
including the byte check on the new 12,055-byte section. The section
SHA-256 is `05378830aaffac7bca997ea48f63b11b7a20063f4d1dfd16ca365ab0c749cb19`.

The [second run](benchmark/eight-compact.json) used the same input hashes,
counts, verdicts and reference executable as above. Each row has its own
five paired runs. Both experiments shared the host with other jobs.

| Synthetic input | x86 median | C median | C / x86 | x86 peak KiB | C peak KiB |
|---|---:|---:|---:|---:|---:|
| Shared | 0.1142 s | 0.4101 s | 3.59 | 37,676 | 108,460 |
| Distinct | 0.2340 s | 0.4159 s | 1.78 | 80,684 | 109,356 |
| Nonempty | 0.1221 s | 0.3830 s | 3.14 | 42,156 | 146,092 |

The distinct-name case used 82.5% less peak resident memory and its
median wall time fell by 66.8%. This variant is intended for small
dictionaries. The first unpruned Fermat segment alone has over 23 million
projected nodes. A 19-bit table would average over 44 nodes per bucket
at that size. The default remains 24 bits pending a scale-sensitive
choice and a measurement on real library traces.

### Large input adapter

`CPU=18 make eight-large` generates a 900,601,949-byte **synthetic**
trace in a temporary file. This matches the length of Fermat segment
11. [The test](tests/large.py) inserts repeated type declarations before
the body of the eight-rule fixture. It exercises long input offsets and
large slot counts with very few distinct keys. The adapter checks for
EOF and keeps the bytes in a private buffer through return. The build
compares both the executable checker section and the lookup data with
the 16 MiB build. The external memory and I/O contract is unchanged.

In [one single-core run](benchmark/eight-large.json) the checker accepted
the complete trace, rejected after a one-byte change to the final claim,
and the launcher returned 111 for a file one byte over 1 GiB. CPU time
was 4.25 s for the valid file and 4.22 s for the wrong claim, including
input. Both peaked at 1,885,228 KiB RSS. Other cores were busy. These
are addressing and capacity tests only. They give no estimate of real
library checking speed. The default tests repeat the positive and
negative cases at 16 MiB plus one byte.

### Cost of the older driver proofs

A fresh timed machine replay through [the S comparison](proof/sclaim_run.ml)
at the proof revision in `79aad8a` passed both proof gates. The
[exclusive CPU times](benchmark/proof-times.json) sum to 1,318.17 s
inside HOL Light's `needs` calls. The files reachable only through
the four older driver imports in `proof/machine.ml` took 0.67 s in
total (0.051%). The eight-rule proof itself imports the cached,
five-rule and seven-rule code proofs. Removing the earlier top-level
theorems would leave those costs in place. The regression theorems
remain in the default gate.

```sh
PROOF_TIMING=1 PROOF_LOG_SUFFIX=-timed make -j2 prove
python3 scripts/proof-times.py build/machine-timed.log
```

The timing hook delegates each request to the original loader and
subtracts nested loads. The script follows the source tree's explicit
proof imports. Use the same checkout as the replay log. This measures
proof-file loading only. HOL startup, the separate semantic process,
compilation, standalone tests and the final linked-byte and theorem
audits are outside that total. The largest timed loads on this run
were the x86 base (162.17 s) and the shared term wrapper (56.70 s).

## Nine-rule executable

Run `make reference` and `CPU=18 make nine-benchmark`. The [generator](benchmark/nine.py)
feeds the same native bytes to both checkers, pinned to one logical CPU.
Five fresh processes per checker alternate order. Timings include process
startup, input, allocations, checking and output. Other cores were busy.
The [raw results](benchmark/nine.json) include hashes, verdicts, wall and
CPU samples and peak memory. Wall times below are medians, RSS is the
maximum over the five runs.

The default has 24 bucket bits. `CPU=18 make compact` builds an isolated
19-bit variant, runs the tests, proof and byte audit, then repeats the
paired measurements. The [compact results](benchmark/nine-compact.json)
use the same input hashes, C binary, adapter limits and CPU. The two
sets of medians use their own paired C runs. Both builds passed clean
`make -j2 prove` replays from source. The isolated run used `74aa1f0`.

| Synthetic trace | Bucket bits | Bytes | Inferences | C seconds | Nine seconds | C / Nine | C KiB | Nine KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Shared | 24 | 15,799,211 | 800,000 | 0.4731 | 0.1379 | 3.43 | 127,276 | 42,156 |
| Shared | 19 | 15,799,211 | 800,000 | 0.4739 | 0.1378 | 3.44 | 127,276 | 42,156 |
| Distinct names | 24 | 16,110,797 | 800,000 | 0.4782 | 0.7194 | 0.66 | 128,172 | 465,068 |
| Distinct names | 19 | 16,110,797 | 800,000 | 0.4789 | 0.2737 | 1.75 | 128,172 | 84,268 |
| Capture avoidance | 24 | 14,720,191 | 320,009 | 0.4101 | 0.1204 | 3.41 | 161,324 | 37,676 |
| Capture avoidance | 19 | 14,720,191 | 320,009 | 0.4129 | 0.1209 | 3.42 | 161,324 | 37,676 |

The 13,447-byte sections differ at ten shift immediates (40 to 45).
The compact build still reserves the same virtual space. It touches fewer
bucket pages, which helps on distinct names. At millions of distinct keys,
longer collision chains could outweigh this gain. The two choices are
separately proved, with no runtime selection yet.

The first two repeat [all nine rules](tests/nine.50) with 80,000
substitutions. The second introduces a fresh variable name in every block.
The third repeats [the binder collision](tests/scapture-rel.50) 160,000
times before a final eight-rule block proves the target. Each substitution
has one pair. Repeated terms and short hypothesis lists make these inputs
inexpensive. They provide no timing for library traces or FLT.

## Ten-rule executable

Run `make reference` and `CPU=18 make ten-benchmark`. The [samples](benchmark/ten.json)
use the nine-rule timing protocol above. All three earlier inputs have
identical hashes. [The T workload](tests/tcapture-rel.50) shares eight
types across 160,000 blocks, each with a reflexivity and a type
instantiation that requires capture avoidance, followed by the same
nine-inference finish. The high degree of sharing and short substitution
lists limit what these results say about library performance.

| Synthetic trace | Bucket bits | Bytes | Inferences | C seconds | Ten seconds | C / Ten | C KiB | Ten KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Shared | 24 | 15,799,211 | 800,000 | 0.4717 | 0.1367 | 3.45 | 127,276 | 42,156 |
| Shared | 19 | 15,799,211 | 800,000 | 0.4730 | 0.1370 | 3.45 | 127,276 | 42,156 |
| Distinct names | 24 | 16,110,797 | 800,000 | 0.4785 | 0.7177 | 0.67 | 128,172 | 465,068 |
| Distinct names | 19 | 16,110,797 | 800,000 | 0.4774 | 0.2772 | 1.72 | 128,172 | 84,268 |
| S capture | 24 | 14,720,191 | 320,009 | 0.4106 | 0.1202 | 3.42 | 161,324 | 37,676 |
| S capture | 19 | 14,720,191 | 320,009 | 0.4102 | 0.1204 | 3.41 | 161,324 | 37,676 |
| T capture | 24 | 10,560,261 | 320,009 | 0.4679 | 0.1091 | 4.29 | 132,652 | 29,612 |
| T capture | 19 | 10,560,261 | 320,009 | 0.4656 | 0.1086 | 4.29 | 132,652 | 29,612 |

`CPU=18 make compact` reproduces the [19-bit comparison](benchmark/ten-compact.json).
Both sizes passed separate clean HOL Light replays, linked byte checks and
regression tests. The 14,603-byte sections differ only in ten right shift
immediates. The C executable, measurement harness and four input hashes
match between runs. On distinct names, reducing the bucket count cuts
peak RSS from 465,068 to 84,268 KiB and wall time from 0.718 to 0.277 s.
On the other three inputs the median times are within 1% of each other.
The bucket count is still a build choice.

## Caller-supplied goal

An isolated source archive of [cebdfd5](https://github.com/JUrban/verified-holtrace/commit/cebdfd56be6c2d70d4ea1de3ee2e5fed9ec067f2)
passed `make -j5 prove test` with all four fresh HOL Light processes.
The logs contained `SEMANTIC_CHECKED`, `MACHINE_CHECKED`,
`EXPORTS_CHECKED` and `SPECIFIED_CHECKED`. The 15,185-byte
`.ht_inference` section and ELF also matched the development build.

| Artifact | SHA-256 |
| --- | --- |
| build/specified.bin | `7c05bdcf3b159f62c97227011412228104f0839e79ec5f67fd61d7eb915819bf` |
| build/specified | `1c5b8cc102c8fec2ae09da0bae8db315d6efb311f099b1814054fcd9008ec54d` |

[The tests](tests/specified.py) accept the supplied goals for pure.50
and tcapture.50, reject the swapped goals and check each truncation and
one bit flip at each byte of these encodings. The exact-name test uses
an alpha-equivalent R claim. The deep application test reaches the 6,144
pending-reference limit, then checks rejection one argument beyond it.
[The proof](proof/specified_semantic.ml) covers this call with its
[entry and memory assumptions](SOUNDNESS.md#the-separate-goal-comparison).
The executable still rejects constant definitions.

## Adaptive table measurements

The [capacity mask](SOUNDNESS.md#adaptive-bucket-selection) lets one x86
program use different bucket counts. To reproduce the original measurements at commit b6adcb0, run `make reference`, provide
Fermat segment 1, then run
`CPU=18 taskset -c 18 make core-benchmark prex-benchmark unique-benchmark`.
The [harness](benchmark/core.py) ran 25 fresh processes per condition
after a warmup, rotating the order and checking the verdict. The timer
includes process creation, startup, input, checking and exit. Other
cores were busy. All fifteen x86 conditions used identical 17,682-byte
checker sections with SHA-256
`2b5cdaf74c464d0e6be57858a2cbf73e504084879cb3df0eb55c62ffbc9e1f5f`.
Only the launcher and its inputs vary. The three targets have separate
pinned goals and two different definition histories. C has no external target to compare.

| Input | C ms | Automatic ms | Bits | C / automatic | Minor faults | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [MONO_EXISTS](benchmark/core-adaptive.json) | 3.698 | 2.116 | 12 | 1.75 | 238 | 940 |
| [EXISTS_UNIQUE](benchmark/exists-unique.json) | 7.463 | 4.525 | 14 | 1.65 | 562 | 1,836 |
| [Before first X](benchmark/prex-adaptive.json) | 8.060 | 4.907 | 14 | 1.64 | 567 | 1,836 |

Times and minor faults are medians. Faults and peak memory are for
the automatic setting. The same process measurements with the width
forced in the launcher give the following medians in milliseconds.

| Input | 24 bits | 19 bits | 14 bits | 12 bits |
| --- | ---: | ---: | ---: | ---: |
| MONO_EXISTS | 19.472 | 10.347 | 2.512 | 2.120 |
| EXISTS_UNIQUE | 48.870 | 13.488 | 4.689 | 4.495 |
| Before first X | 52.920 | 14.584 | 5.031 | 4.852 |

[A full-segment experiment](benchmark/projection/README.md#transparent-huge-pages-on-segment-one)
measures page policy on extracted terms separately from these checker calls.

The heuristic avoids most of the cost of first touches on small inputs.
It also changes the record capacity and projection budget. It reserves
additional virtual space in the launcher. These results do not measure
the cost of long chains or memory pressure on multi-million-node inputs.
The older fixed-width data below used a different multiplication and
shift for indexing. Use revision `6439bde` to reproduce those builds.

## MONO_EXISTS library prefix

At revision `6439bde`, `make reference` followed by `CPU=18 make core-benchmark` runs the
[measurement script](benchmark/core.py) on the first 59,336 bytes of
prime.50. This is the [unchanged library prefix](EXTENSIONS.md#first-named-target)
ending at MONO_EXISTS. It has 3,953 term slots, 2,724 claims, 980 S, 14 T
and nine C records. The new x86 driver also compares the declarations
and the final goal with separate typed inputs. The upstream C checker
validates the trace without these independent targets.

[HT_MONO_MACHINE](proof/outer_machine.ml) covers the default checker call.
The table reports separate fixed-width builds.
Neither the ratios nor the memory use predict full-library performance.

| Executable | Median wall ms | Median system ms | Median minor faults | Peak KiB | C time / time |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bernstein C | 3.629 | 1.175 | 510 | 2,732 | 1.00 |
| x86 24-bit | 37.661 | 28.298 | 15,946 | 32,300 | 0.10 |
| x86 19-bit | 12.142 | 7.962 | 4,722 | 9,900 | 0.30 |
| x86 14-bit | 2.553 | 1.191 | 462 | 1,836 | 1.42 |
| x86 12-bit | 2.058 | 0.963 | 236 | 940 | 1.76 |

[Raw samples and hashes](benchmark/core.json) include 25 fresh processes
per condition on CPU 18, rotating the order after each round, following
one warmup per condition. Other cores were busy. The [timer](benchmark/measure.c)
runs from just before fork to the return of wait4. This includes exec,
allocation, input, checking and exit. It excludes extraction and opening
the input. The verdict is checked on every run. Only the 13 hash shift
immediates differ in the linked x86 sections. All variants reserve the
same virtual memory. The reduction in minor faults and system time
accounts for most of the improvement. A table this small would have long
collision chains on a multi-million-node graph.

## Fermat prefix before the first X

At revision `6439bde` with segment 1 available, run `CPU=18 taskset -c 18 make prex-benchmark`.
The [raw samples](benchmark/prex.json) cover 25 fresh processes for
each binary after a warm-up, rotating order, pinned to one logical CPU.
Proof builds and upstream FLT jobs were running on other cores.
This uses the [same harness](benchmark/core.py) and the same checker
section hashes as MONO_EXISTS at each width. The independent inputs
change to ten definitions and an [unnamed goal](proof/prex.ml).

| Executable | Median wall ms | Median system ms | Median minor faults | Peak KiB | C time / time |
| --- | ---: | ---: | ---: | ---: | ---: |
| Bernstein C | 7.515 | 1.049 | 710 | 2,732 | 1.00 |
| x86 24-bit | 96.535 | 72.773 | 42,369 | 86,060 | 0.08 |
| x86 19-bit | 14.504 | 8.235 | 4,961 | 10,796 | 0.52 |
| x86 14-bit | 4.589 | 1.757 | 569 | 1,836 | 1.64 |
| x86 12-bit | 4.493 | 1.093 | 391 | 1,836 | 1.67 |

The input is 194,232 bytes through line 31,324. The 24-bit process
spends most of its time in the kernel. Smaller tables touch fewer
pages. The best two results are close. These sizes are separate builds,
and this prefix has only 11,983 term slots. A table chosen for this
workload could have expensive collision chains on a full segment.

At revision `6439bde` I replayed both semantic theorems from clean builds
at each of the four widths. The eight launcher executable hashes and all
eight extracted checker hashes matched the corresponding JSON records.
Each build passed both `make test-core` and `make test-prex`, including
the rejection tests. The proof covers the extracted checker under its
entry contract. Recording a launcher hash does not verify its C code.

## Five pinned equations and checked auxiliaries

The [current driver](proof/flex_semantic.ml) checks the first five
MONO_EXISTS equations against fixed patterns. The C adapter scans for
the remaining names. The x86 code validates the manifest, reads the
equations and checks the four auxiliary bodies. The nine-pin control
uses the same instructions and trace with all equations fixed.
The all-pinned Fermat targets exercise the same checker section.
Its 18,699 bytes have SHA-256
`116c0781cc850d2bec5b9d0710688c2e32596da205eab9ce694434268c9795c9`.

| Input and fixed equations | C ms | Automatic ms | Bits | C / automatic | Minor faults | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [MONO_EXISTS, 5](benchmark/basis-flex.json) | 3.558 | 2.133 | 12 | 1.67 | 239 | 940 |
| [MONO_EXISTS, 9](benchmark/core-flex.json) | 3.487 | 2.021 | 12 | 1.73 | 238 | 940 |
| [EXISTS_UNIQUE, 10](benchmark/exists-unique-flex.json) | 7.337 | 4.471 | 14 | 1.64 | 562 | 1,836 |
| [Before first X, 10](benchmark/prex-flex.json) | 7.516 | 4.591 | 14 | 1.64 | 567 | 1,836 |

Run the following after setup with Fermat segment 1 available.

```sh
CPU=18 taskset -c 18 make basis-benchmark core-benchmark unique-benchmark prex-benchmark
```

The [harness](benchmark/core.py) rotates C, automatic sizing and four
forced widths over 25 rounds after warmup. Each sample starts a fresh
process and includes the adapter and I/O. Time and minor faults are
medians. Faults and peak memory are for automatic sizing. Other cores
were busy. C verifies the trace without checking the separate target.
Each row has its own C samples. The difference between the MONO_EXISTS
rows includes run-to-run variation and both the extra input scan and
the different checking paths. The two Fermat inputs end before X.
These results cannot establish performance at FLT scale.

## Classical library prefixes

The [classical targets](EXTENSIONS.md#eta-and-choice) both allow just eta
and choice. Each trace uses both axioms. The C checker validates the
same input with a general X policy and no independent target.
At `e8f0723` all tested table widths use the same 18,877 checker bytes with SHA-256
`8ebfe8e97fb15c67b9256e8e9b29ddac4c6f85d8b957d01e3cf520e0270dd72b`.

| Input | C ms | Automatic ms | Bits | C / automatic | Minor faults | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [EXCLUDED_MIDDLE](benchmark/excluded-middle.json) | 4.360 | 2.643 | 13 | 1.65 | 344 | 1,836 |
| [PAIR_EXISTS_THM](benchmark/pair-exists.json) | 10.199 | 6.521 | 14 | 1.56 | 739 | 2,732 |

Run `CPU=18 taskset -c 18 make classical-benchmark` after setup.
The [harness](benchmark/core.py) rotates six conditions over 25 rounds
after warmup. Each sample covers a fresh process including input and
launcher work. Times and minor faults are medians. Memory and faults
refer to automatic sizing. Other cores were busy.

| Input | 12 bits ms | 14 bits ms | 19 bits ms | 24 bits ms |
| --- | ---: | ---: | ---: | ---: |
| EXCLUDED_MIDDLE | 2.548 | 2.976 | 11.423 | 26.302 |
| PAIR_EXISTS_THM | 6.646 | 6.606 | 16.758 | 82.315 |

For PAIR_EXISTS_THM the 24-bit table incurred 33,169 minor faults.
Both prefixes stop before the first type definition. The 14-bit
automatic and forced rows for that input measure the same table size.

### Guarded polymorphic matching

After [reserving the internal type marker](EXTENSIONS.md#type-operators-and-proper-types)
the checker section is still 18,877 bytes. The new SHA-256 is
`3a36a641657a4787a2da2d87d0e1b359fe7e3b661b9a4fa06fd40d66df2c66db`.
Run `CPU=17 taskset -c 17 make classical-benchmark`. The same 25-round
harness ran while other cores were checking proofs and timing C on
the joined file.

| Input | C ms | Automatic ms | Bits | C / automatic | Minor faults | Peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [EXCLUDED_MIDDLE](benchmark/middle-guarded.json) | 4.382 | 2.693 | 13 | 1.63 | 344 | 1,836 |
| [PAIR_EXISTS_THM](benchmark/pair-guarded.json) | 9.799 | 6.146 | 14 | 1.59 | 739 | 2,732 |

Both rows use the classical driver. They do not measure checking A or D.

## Type IDs on real traces

The [differential harness](benchmark/type-ids.py) reads only a, b and A
records. It checks every argument position and suffix against an
independent decoder. For every surface type it checks that equivalent
keys have the same x86 ID and distinct keys never share an ID.
The [five local routines](EXTENSIONS.md#machine-type-applications)
cover interning, arity and operand decoding, operator lookup and construction.
The harness also calls the linked [1,843-byte path](src/bfull.S)
on every b payload, including bool and fun. It checks each published
slot and count and compares IDs with the individual calls. Python
supplies the operator table and publishes type-variable slots. It
assumes the declarations and does not check witnesses, terms, claims
or goals.

| Input | Type slots | Distinct surface types | Dictionary nodes | Operator applications | Operators used |
| --- | ---: | ---: | ---: | ---: | ---: |
| [prime.50](benchmark/prime-types.json) | 597 | 597 | 625 | 15 | 7 |
| [Pruned](benchmark/fermat-pruned-types.json) | 568,791 | 568,791 | 608,044 | 21,262 | 26 |
| [Joined](benchmark/joined-types.json) | 1,456,097 | 1,456,097 | 1,599,252 | 98,552 | 35 |

Operators include ind and the introduced types. The counts exclude
bool and fun from the last two columns. Internal nodes increased the
dictionary count by 6.90% for pruned FLT and 9.83% for joined FLT.
These ratios do not estimate the cost of the full checker.

After [single-file conversion](REPRODUCE.md#single-file-conversion) and
pruning, reproduce in Bash with

```sh
set -eo pipefail
make build/tybuild.so build/tyarity.so build/typaram.so build/tylookup.so build/bfull.so
for f in prime fermat-pruned joined
do
    LC_ALL=C grep -aE '^[abA]' "build/$f.50" >"build/$f.types"
    taskset -c 17 python3 benchmark/type-ids.py <"build/$f.types" >"build/$f-types.json"
    cmp "benchmark/$f-types.json" "build/$f-types.json"
done
```

### Type declaration names

[Guard-page tests](tests/descriptor.py) check both ends of the input
and output arrays, every possible field byte, empty fields, truncation,
capacity and 4,096 seeded inputs. On actual A records the 108-byte
scanner accepted all six descriptors of prime, all 25 of pruned Fermat
and all 34 of joined Fermat. In each case reducing the row capacity by
one caused rejection. The harness extracts the suffix after the three
operands. To reproduce using the type streams above, run

```sh
make build/descriptor.so
python3 tests/descriptor.py tests/box.50 build/{prime,fermat-pruned,joined}.types
```

## Extended driver on prime.50

`make reference` prepares the C checker and the pinned prime.50 input.
`CPU=19 make typed-benchmark` runs [whole-file tests](tests/typed.py)
and writes `build/typed-prime.json`. The [benchmark](benchmark/typed.py)
uses fresh processes, one warmup each and 25 alternating pairs. C reads
stdin. The candidate maps the same regular file and scans for proposed
manifest names. Both times include launch, input and reporting.

| Checker | Median wall time | Median user time | Median peak RSS |
|---|---:|---:|---:|
| C | 78.06 ms | 65.38 ms | 18,860 KiB |
| Extended x86 | 66.17 ms | 51.60 ms | 22,512 KiB |

The ratio was 1.18 on CPU 19 with other cores busy. The x86 section
had 25,834 bytes and SHA-256
`51db05d1658e54ef772790d01b38ecf7d3b6054d4cff6d34c0a7f3806b34a64a`.
The 2,398,513 input bytes contain 597 type slots, 176,338 term slots,
91,068 claims and six type definitions.

`build/typed prime build/prime.50` reaches ONE_OR_PRIME.
`build/typed box tests/box.50` checks the small polymorphic fixture with
all axiom slots disabled. The [new gate](src/typedgate.S) joins the
type-definition handlers with the classical driver. This is executable
evidence. The new dispatch and full invariant still need proof. The
[adapter](src/typed_launch.c) compares against independently computed
goal and axiom vectors, but uses name-only declaration rows. Even a
successful comparison leaves the meanings of those names relative to
the trace. The fixed dependency history in the reference theorem has
yet to be enforced on this path. Inputs must stay immutable during
the call. The launcher reserves 128 operator rows including ind and
the code allows 16 fields per A and 16 arguments per b.

## First extended Fermat run and profile

At `4e2c68a` the same x86 section used for prime.50 stopped on pruned
claim 88,971,859 at byte 3,235,235,669 (zero based). The tag was t,
with a pending T request. The run used one core for 435.64 s wall
time and peaked at 15,769,672 KiB. It is a rejection, so it supplies
no full-file throughput result. At 81.15% of claims a linear extrapolation
gives 537 s or about 3.9 times the C median. Claim costs and chain
lengths vary. The [full run](#single-core-extended-fermat-run) below
uses larger tables. The request `T!73G-PNN` maps the
variable P to type slot 463540. Reconstructing the projected terms
of its parent gives 20,389,425 visits for the second hypothesis alone,
above the original type matcher's 16,777,216 visits. The hypothesis is
unchanged but even identical inputs to T can require inspection.

`make test-typed-case` verifies the pruned file hash, reconstructs the
[small reachable graph](benchmark/typed-case.cpp), calls the actual x86
projection and T matcher and counts visits independently. The four
counts were 94,455, 20,389,425, 1,102 and 63,558. All four matched after
raising the T limit to 67,108,864 at `28716d7`. This changes the bytes
of the ten-rule checker and all its descendants. The new extended
section hash is `1a8d7c7fe5e9bd59dfe82dc1dc323a3e310d719b7a61ccd676060a076cea9e07`.
The reconstruction is a diagnostic on a pinned fixture. It does not
check the earlier derivation.

The same reconstruction now reports source DAG sizes per request.
The probe count includes calls that find an already visited source ID.

| Pair | Unfolded visits | Projected terms | Types | Probes with reuse |
|---|---:|---:|---:|---:|
| 1 | 94,455 | 1,166 | 456 | 3,013 |
| 2 | 20,389,425 | 5,799 | 771 | 12,740 |
| 3 | 1,102 | 37 | 75 | 200 |
| 4 | 63,558 | 366 | 227 | 1,075 |

These are work counts. The x86 T matcher still uses the visit bound.
A match cache would need to distinguish term and type IDs, check the
candidate image, and belong to the current substitution. All binders in
this matcher are already projected. Closing a binder during projection
has a different dependency on the binder variable and depth.

`CPU=19 make profile-typed PROFILE_MIB=256` uses a local
`build/fermat-pruned.50`. It checks every whole line of the prefix
then rejects an appended empty line. The [sampler](benchmark/typed-sample.h)
runs in a separate adapter build with an identical checker section.
The [script](benchmark/typed-profile.py) checks the three cursors
against independent record counts and writes `build/typed-profile.json`.
On the first 268,435,450 bytes it reached 119,748 types, 17,874,783
terms and 8,775,091 claims. The named store had exactly one node per
term slot. The projected store held 21,216,479 nodes. Of 9,891 samples
in the checker, 5,929 (60%) fell inside copies of the 77-byte binder,
including 5,903 in its chain lookup and insertion code. This is a
profile of the prefix with the original code hash above. Samples do
not cover manifest construction in C or measure full-file latency.

## Single-core extended Fermat run

After [joining and pruning](#single-file-fermat-proof) use
`CPU=17 make run-typed-pruned`. The [separate build](scripts/wide.py)
changes the maximum dictionary width from 24 to 28 bits and updates
the corresponding HOL table sizes, mask bounds and instruction literal.
The term and projection pools have 2^28 buckets at this input size.
Names, types and theorem labels use 2^24. Capacity remains below
2^31. `make prove-wide` starts a separate outer replay for that build.
The ordinary and wide proof directories are independent.

At `f824b59` on CPU 17 the wider checker with the 67,108,864-visit T limit accepted
all 3,915,837,298 pruned bytes in **163.50 s** wall time, 147.98 s
user and 15.50 s system. Peak RSS was 22,097,224 KiB. The checker
section SHA-256 was
`96e5fd0f4f6f7a00826bc80dd2a0e4efba6d7986ea1b5d4aed7e976fa4fe6b1b`.
An earlier experiment with a 4,294,967,295-visit limit took 158.64 s.
The [five-process series](benchmark/typed-unpinned.json) at that commit
gave a median of **155.57 s** (154.06 to 159.29 s), or 25.17 MB/s and
704,758 claims/s. That was 13.3% longer than the [C median](benchmark/single-pruned.json)
of 137.36 s for the same file. These are separate runs on CPU 17 and
CPU 19 with other cores busy. The C checker accepts arbitrary X records
and does not require the independent FLT conclusion. The extended
checker at that commit checked the conclusion and the three axiom
vectors but still interpreted constants relative to the input.

### Checking the fixed FLT history

Starting at `2a9552a` the [extended driver](src/anchor.S) requires all
26 declarations in [the specification](proof/fermat_goal.ml) on the
`fermat` path. Only checked C and D claims can advance its separate
list of expected formulas. For C the formula is the defining equation.
For D the second bijection law contains the predicate, both conversion
functions and the new type with its parameters. The operator index
policy reserves 1 and 2 for prod and num. [HT_ANCHOR_IDENTIFIES](proof/typed_pins.ml)
proves that matching one of the vectors identifies the whole declaration
in an indexed history. HT_ANCHORS_DONE connects an exhausted list and
a successful reference check of the target to `ht_flt_check`. This
implementation requires exact named claims in the expected order.
It may reject an equivalent presentation or a file that omits an
otherwise unused definition claim.

`make test-anchors` uses the first 812,942 bytes of the pruned file,
through the defining equation of <=. All 32,667 claims pass. Four
[coherent renamings](tests/anchors.py) retain that last equation and
reach the same archive size but fail the earlier dependency checks.
The `prime` and `box` modes have no FLT dependency requirement.

`CPU=17 make bench-typed-pruned` records five fresh processes with the
fixed plan in `build/typed-pruned.json`. All 109,639,392 claims use the
single file with no imports. The [measured build](benchmark/typed-pruned.json)
has a 25,981-byte checker section with SHA-256
`7ea120b8a9addc1c5ee13081eeecec077ba4452849c371617237c17ccf86639a`.
The whole executable SHA-256 is
`e35ad007df1b40aa66ea23068e595521696d37fa50605e9bbb4f920cb440bfd5`.

| Pruned Fermat, one core | Median wall | Range | Peak RSS |
|---|---:|---:|---:|
| [C, CPU 19](benchmark/single-pruned.json) | 137.36 s | 135.90–138.71 s | 23,052,332 KiB |
| [Extended x86, CPU 17, goal only](benchmark/typed-unpinned.json) | 155.57 s | 154.06–159.29 s | 22,097,224 KiB |
| [Extended x86, CPU 17, goal and 26 declarations](benchmark/typed-pruned.json) | **158.41 s** | 156.20–158.87 s | 22,097,236 KiB |

The pinned executable took 15.3% longer than the earlier C run. The two
x86 ranges overlap. These separate runs do not isolate the cost of the
new gate. Other cores were running proofs. The pinned section is the one targeted by the [typed call proof](SOUNDNESS.md#composition-of-the-typed-driver).

`CPU=17 make profile-typed-wide` builds an independently sampled executable
and checks its inference bytes against the corresponding timed build in
the same generated directory. It requires successful acceptance and
counts type, term and claim records independently. After stopping the
sampler, [the adapter](benchmark/typed-sample.h) walks all five hash
tables, checks bucket membership and descending IDs, and records the
number of buckets at each chain length in `build/typed-wide-profile.json`.
The last bin includes all lengths at least 64 when present. The reported
insertion misses count the work to add distinct keys in an append-only
table. They exclude probes for existing keys. Profile wall time includes
the audit.

### Whole-file chain lengths

The [pinned 28-bit profile](benchmark/typed-wide-profile.json) accepted
the complete file with the same checker section hash as the timed
executable. The three cursors agreed with 568,791 type records,
212,606,319 term records and 109,639,392 claims counted independently.
No required declaration or manifest row remained.

| Store | Entries | Buckets | Longest chain | Insertion misses |
|---|---:|---:|---:|---:|
| Names | 77,376 | 16,777,216 | 3 | 5,254 |
| Types | 608,044 | 16,777,216 | 5 | 26,791 |
| Named terms | 212,606,319 | 268,435,456 | 12 | 88,702,231 |
| Projected terms | 274,946,835 | 268,435,456 | 12 | 146,568,681 |
| Export labels | 19 | 16,777,216 | 1 | 0 |

For n distinct keys assigned independently and uniformly to b buckets
the expected number of colliding pairs is n(n−1)/(2b). The two term
stores exceeded that value by 5.35% and 4.09%. The binder still drew
91,494 of 150,661 samples (60.7%), with 91,116 inside lookup and
insertion. The named store contains exactly one distinct key per term
slot on this input. That observation does not justify assuming
uniqueness on another input. Any optimized path must still handle a
repeated key, including a repeated variable, soundly.

### Which projections can reuse named terms

A [second full-file audit](benchmark/typed-origins.json) ran the same
wide machine code on CPU 17. Its input, code hashes, all five chain
histograms and final checker counts agree with the first profile.
After sampling, [the adapter](benchmark/typed-sample.h) classifies
each projected node using its already stored children. It cross-checks
the cache for all 212,606,319 named nodes. Reproduce both audits with
`CPU=17 make profile-typed-wide`. Audit time is excluded from the
three-way comparison below.

| Contains a lambda | Contains a bound index | Projected keys | Share |
|---|---|---:|---:|
| No | No | 125,398,995 | 45.61% |
| No | Yes | 20,552,014 | 7.47% |
| Yes | No | 736,545 | 0.27% |
| Yes | Yes | 128,259,281 | 46.65% |

Each key in the first row had exactly one named origin with the expected
encoding. There were 478,603 variable keys, 154,864 primitives and
124,765,528 applications. These are candidates for skipping a second
hash lookup. The next row shows why a test for lambdas alone would fail
inside a closure. Closing a free variable can introduce a bound index
before the enclosing lambda is built.

A tagged representation would need to distinguish both ID spaces in
the 31-bit child fields and preserve lookup through the substitution
matchers. An alternative is to allocate a projected slot directly for
each eligible named node. Returning the original slot when closing
leaves it unchanged is important for maintaining unique IDs. Using
free-variable mask bit 31 to conservatively exclude ineligible nodes
would leave only 25,514,009 candidates (9.28%). The audit measures
potential coverage. No timing improvement or proof follows from the
counts alone.

### Direct allocation for binder-free projections

[The experiment](benchmark/direct.py) uses a single space of physical
projected IDs. The high bit in a named node's cache entry means its
projection contains an abstraction. The stored projected child IDs have
no tag. Equality tests can compare cache entries directly. The S binding
reader and the S and T comparison readers clear the tag before indexing.
A binder-free projection gets the next dense ID without searching a
bucket. A closure that leaves a key unchanged returns its old ID.
This matters on mask collisions. [The small fixture](tests/box-collision.50)
assigns variables p and q IDs 1 and 33. Closing g p over q preserves
the application ID. Closing it over p produces a new application with
a bound child.

[HOL lemmas](proof/project_direct.ml) establish why the bypass can work.
A projected term without abstractions or bound indices determines its
named source. The direct keys already present have sources in the
processed prefix, so the next eligible named ID must have a fresh key.
Closing a term that actually changes it cannot create a direct key.
For the dictionary proof each direct key has its own logical bucket
outside the physical range. Its record stores a zero link. Adding such
a record leaves all physical heads unchanged. The machine instructions
of the experiment still need a separate refinement proof.

`CPU=17 make test-origin` checks the compact control against the
candidate on the collision fixture and prime.50. [The test](tests/origins.py)
compares all normalized projection IDs, free-variable masks, projected
keys and final verdict byte for byte. Physical hash links are intentionally
excluded. `make test-origin-fermat` extends this test to the whole
pruned file. `make bench-origin` also times five alternating pairs with
the graph output disabled. Only this diagnostic uses the experimental
projection code.

The full differential test passed on CPU 17. Both processes emitted
the same 4,149,787,365 bytes, covering 212,606,319 named cache entries
and 274,946,835 projected masks and keys. The stream including counts
and verdict has SHA-256
`f2aebe0c7d257b649f40c850012b0dbf52faee555e00da6799d762de06d24187`.
The test compares every block directly. The control checker matched
`build/typed-compact.bin` by `cmp`.

[Five alternating pairs](benchmark/paired-origin.json) on CPU 17 with
other proof jobs active gave 93.209 s median for the compact control
(range 92.716–93.292) and 84.754 s for the candidate (84.616–85.126).
The candidate used 9.04% less wall time by median within-pair ratio
and finished first every time. Peak RSS differed by less than 16 KiB.
Both requested huge pages and accepted all 109,639,392 claims with
the goal and required declarations. The 26,871-byte experimental
section has SHA-256
`ac7f7d3d82ebcbe9563361dd193c2f53cc5a1ec7da8df527d26c5a68c979644b`.
It uses tagged cache IDs and three extra calls to strip tags before
indexing. These changes remain outside the verified checker.

### Keeping the projected IDs unchanged

`CPU=17 make test-mask-origin` tests a second variant of the
[direct append](src/project.S). It sets the top bit of a mask
for every abstraction. The bit propagates by OR through applications.
A clear bit on an empty-environment projection therefore rules out
binders. A variable whose ID ends in 31 modulo 32 can set the same
bit. That costs a bucket lookup and can trigger extra visits when
closing a binder. Bound indices inside a recursive close are handled
separately. A changed term still uses the normal interner.

The new code shares the interner inside close and fits within the
original 744-byte projection routine, leaving the full section at
25,981 bytes. The bytes differ from the verified compact checker.
The collision fixture and prime.50 passed. The [control](benchmark/direct.h)
adds the same extra mask bit by an independent pass over the final
graph before comparing the two outputs. `make test-mask-fermat`
extended this comparison to pruned Fermat. Both runs produced
4,149,787,365 identical bytes covering 212,606,319 named entries,
274,946,835 projected masks and keys, counts and verdict. The SHA-256
of this stream is
`a7f8f7780658fc8d1f176ed3d55ea44ffcc3a9c7e939e968993d4715dba48f01`.
`make bench-mask` runs it before five alternating pairs with both
dumps disabled.

[All ten timed processes](benchmark/paired-mask.json) accepted on
CPU 17. The control median was 94.015 s and the mask variant took
91.956 s. The median of the five within-pair ratios was 0.9731
(2.69% less time). The variant finished first in all five pairs.
Several proof replays were running on other cores. The tagged version
and mask version were timed in separate series. The mask version can
visit more nodes on collisions. Neither comparison isolates that cost.

The [mask test](proof/project_filter.ml) is proved at the level of
projected terms. The [shared interner](proof/lintern.ml) also has a
machine theorem allowing other keys to occupy logical buckets outside
the physical table. [HT_MEMIT](proof/mask_emit.ml) composes the x86
sign test with the [direct write](proof/mask_append.ml) or the
[ordinary lookup](proof/mask_store.ml). The theorem assumes a prepared
key, its correct mask and the processed prefix invariant. It covers
both paths through publication of the projected record, including the
out-of-space exit. [HT_MCLOSE_SUBROUTINE](proof/mask_verify.ml)
covers the 374-byte recursive close, including a false positive
that leaves the key unchanged and returns the original ID. Both
passed incremental replay, as did the [outer loop](proof/mask_step.ml).
The loop tracks the named origin of every binder-free projection in the
processed prefix. A new named slot therefore cannot append a duplicate.

`make prove-mask` runs a separate [driver proof](scripts/project_mask.py)
with the changed routine in place. The fresh `8ecac1b` replay passed
`TYPED_CHECKED` through HT_START_TASK_MACHINE, HT_START_MACHINE
and HT_START_MODEL_MACHINE. The ELF, startup image and checker bytes
matched the measured build. `make prove-compact` checks the new subroutines independently
while retaining the original routine in its linked image.
`CPU=17 make test-mask-start` passed the pruned FLT entry audit and
the dependency regressions. The prime.50 entry audit passed as well.
The 25,981-byte tail of `build/typed-mask-start` matches the timing
probe exactly and has SHA-256
`089bf820eb4718f2aea8d46927cef010f2cd30644adcc7fb242a9f7c6776fae8`.
The 26,621-byte image with the starter has SHA-256
`7815c641bcebe364abf05560924b757256e3d2e18ff6b2a6a080ee27e668c063`.

### Matched runs with direct projection

`CPU=17 make bench-mask-snapshot` ran five alternating pairs with
a warm input and other proof replays on the host. The [raw data](benchmark/paired-mask-snapshot.json)
and [coverage table](benchmark/PAGES.md#direct-projection-against-the-reserved-c-snapshot)
identify the same 26,621-byte mask image as above. Median times were
89.688 s for `typed-mask-start` and 122.864 s for the modified C control,
a median within-pair ratio of 0.7313. Each program had more than
99.77% anonymous huge-page coverage at the sample. All ten runs passed.
The [compact measurements](#nearly-full-huge-page-coverage-in-both-programs)
were taken in a quieter series. The [earlier paired experiment](benchmark/paired-mask.json)
compares the two projection strategies directly.

### Bucket locality experiment

`CPU=17 make bench-locality` uses a [prefix of pruned FLT](benchmark/prefix.py)
ending at the last complete claim in the first 128 MiB. A final `S`
with an empty substitution repeats the theorem defining `<=`. This
selects a known closed goal and requires the same 26 declarations.
The resulting file has SHA-256
`89b5d0326dfb6c3429ba00c12de16c7057b4ea2f7699426c72faf1ab845aeb32`.
Both C and `typed-start` accepted it. The prefix contains 4,603,293
theorem statements including the repeated one. It is a test of a
particular prefix, with no conclusion about FLT.

[Four experimental builds](benchmark/locality.py) share a single
interner in a trailer. The control uses the compact hash. For keys
with the high bit set, `sum` uses the sum of the two packed fields.
`low` adds the bottom ten bits of that sum to the larger field. `mix`
adds ten bits of the original hash to the larger field. The latter
two try to keep the bucket near the more recent child. Every hit
still compares all 64 bits. These are unverified timing probes.
[The harness](benchmark/local-run.py) rotates all four and the
unmodified mask starter over five orders. `make bench-locality-full`
performs one screening pass with each binary on the full pruned FLT
file with the Fermat goal. Keep the two workloads separate.

The [five prefix runs per build](benchmark/local-prefix.json) and
[one full run per build](benchmark/local-full.json) on CPU 17 gave
the following wall times in seconds. All accepted their targets.
HOL Light replays ran on other cores during this screening.

| Program | Prefix median | Prefix range | Pruned FLT, one run |
|---|---:|---:|---:|
| `typed-mask-start` | 3.413 | 3.384–3.431 | 90.599 |
| `local-control` | 3.399 | 3.391–3.446 | 90.229 |
| `local-low` | 2.832 | 2.819–2.892 | 78.083 |
| `local-mix` | 2.810 | 2.795–2.826 | 77.877 |
| `local-sum` | 3.126 | 3.112–3.183 | 86.142 |

Both larger-child hashes finished ahead of the other variants on both
inputs. The small gap between them on a single FLT run cannot establish
a winner. The inline variant below uses `mix`.

### Inline locality build

`CPU=17 make test-near-start` builds a separate linked candidate.
Its [specializer](scripts/neighbor.py) installs three copies of a
115-byte [routine](src/compact.S) in the two compound term handlers
and the projected dictionary. Variables and primitive and user-defined
constants in the named dictionary keep the original hash. The projected
dictionary uses the new hash for all physical lookups. The preceding
trailer experiment uses a different dispatch policy.

For packed fields `a,b` the new bucket starts at `max(a,b)`. The
routine adds the low ten bits of the compact hash and applies the
usual table mask. [HT_MAJOR_PACK](proof/near.ml) checks the unsigned
comparison on the overlapping 32-bit slices. [The probe](scripts/near.py)
keeps the existing full-key comparison and the residue filter.
A miss on a full table uses an ordinary `xor eax,eax` and `ret`.
The 14 remaining compact interners still use the overlapping return.
[Two new wrappers](src/near_wrap.S) pass the six stack arguments
directly to the application and abstraction handlers. The projected
routine consumes the last 38 padding bytes of the direct append build.
The [instruction inventory](tests/forms-near.md) covers 7,396 core
positions and the same 21 startup positions.

The standalone interner passed `make test-near`. The linked candidate
passed prime.50, the declaration regressions, the 128 MiB prefix and
the entry test on all 3,915,837,298 bytes of the pruned file. The
entry test stops before the first record. `make prove-near` runs the
machine proof in a fresh directory. At `8ecac1b` the complete replay
passed `TYPED_CHECKED`, including HT_TASK_MACHINE, HT_TYPED_MACHINE,
HT_START_TASK_MACHINE, HT_START_MACHINE and HT_START_MODEL_MACHINE.
The executable, full image and checker section from the fresh proof
tree matched the [timed build](#matched-runs-with-bucket-locality)
byte for byte. All five runs accepted the full pruned FLT file.

A [fresh public clone at `efd5ef6`](https://github.com/JUrban/verified-holtrace/tree/efd5ef66e51f7ab54aeb626c188c26638cf4229d)
ran `make setup`, `make -j2 test test-pages test-near` and
`make prove-near` on the same host without a checkpoint. It fetched
and built its own dependencies. The replay reported `TYPED_CHECKED`
through HT_START_ARITH_MACHINE. Both executables, both checker sections
and both full images were identical to the measured artifacts. The
upstream C executable had different debug data and build ID. Its
[allocated image](benchmark/run.py) without the build ID matched
the benchmark digest.

| Artifact | SHA-256 |
|---|---|
| `build/typed-near-start` | `8cb9395c10053ad327db55768b36ab4535d4aea79375815c8e3726f6e099bc90` |
| 26,621-byte image | `2c2026f327b537db4eab1a487537d02436e0038ac28487badec47331994ee4e8` |
| 25,981-byte checker | `138b1cb55a8f2017bc06746156deaa76e77794c29fbb92f671419de3b3c41e68` |

### Matched runs with bucket locality

`CPU=17 make bench-near-snapshot` ran [five alternating pairs](benchmark/paired-near-snapshot.json)
of the locality starter and the C snapshot control described
[below](#nearly-full-huge-page-coverage-in-both-programs). Both requested
huge pages. All ten processes accepted the same pruned file. The
[page samples](benchmark/PAGES.md#locality-against-the-reserved-c-snapshot)
at 45 seconds show 99.9973% coverage in the x86 launcher and
99.7291–99.7309% in the modified C control.

The starter took 74.129 s median (73.591–74.773), versus 122.051 s
(121.269–126.030) for C. The median within-pair ratio was 0.6068
(0.5894–0.6106). Other cores ran proof jobs. This series compares
the two executables within each pair. The earlier series for the
compact build used a quieter host.

### Locality without page advice

`CPU=17 make bench-near-base` ran [five alternating pairs](benchmark/paired-near-base.json)
against the unmodified C checker on the same warm 3,915,837,298 bytes.
No process requested huge pages. The [45-second samples](benchmark/PAGES.md#locality-without-page-advice)
showed zero anonymous huge pages in all ten runs. Other cores were
running proof jobs. Both programs accepted every time.

| Program | Median s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C | 136.002 | 135.585–136.368 | 119.092 | 16.717 | 23,052,332 |
| `typed-near-base` | 88.415 | 87.212–88.721 | 74.683 | 13.391 | 21,641,172 |

The median paired wall-time ratio was 0.64946 (0.64134–0.65235).
The checker used 35.05% less time and finished first in every pair.
The executable SHA-256 was
`1c438f360b7ec93b33b9ef22c47d894c1ccdb8417d9218134d00c7f26ff643c3`.
Both its 26,621-byte image and the extracted checker matched the
[clean linked proof](#semantic-proof-replay) at `f8785d8` with `cmp`.
The [page-advised comparison](#matched-runs-with-bucket-locality)
used the same verified image, a different launcher and a modified C
memory allocation policy.

### Local storage and compressed input

`CPU=17 make bench-storage bench-zstd` compares `verified-holtrace` with
unmodified C without page advice. [The harness](benchmark/ingest.py)
copies the plain or compressed file into a private work directory on
the local filesystem, syncs that copy and uses `POSIX_FADV_DONTNEED`
on it alone. Before each launch, `mincore` must show **zero** resident
pages in the input file. This tests the Linux page cache. Device,
controller and filesystem caches can still be warm. No global cache
setting changes. Each series has five pairs with alternating order.
The [warm input runs](#combined-checker) use different
conditions.

For compressed input, each timed run begins by launching zstd on the
same CPU with asynchronous I/O disabled. It creates a new local file.
The checker reads it after zstd exits. Both programs use this same
staging method. Time includes file creation, decompression, closing
the output, checking and exit. It excludes pre-run eviction and the
post-run SHA-256 comparison of the decoded trace. The combined CPU
time sums the two processes and peak RSS takes the larger of the
two. Neither decompression nor the filesystem is verified. The
machine theorem concerns the bytes actually presented to the checker.

`CPU=18 make test-ingest` passed both modes on prime.50. On this host
zstd 1.5.5 with `--single-thread --no-asyncio -3` compressed the pruned
input to 1,143,236,549 bytes, SHA-256
`b8fff64fb13d127f7edb76d3a3671a556d9746a5dbeaae5e043240925ee35e56`.
The [five plain pairs](benchmark/paired-storage.json) all started
with zero of 956,015 pages resident. Both checkers accepted every run.
The median of the five within-pair wall-time ratios was **0.5521**
(range 0.5356–0.5596). The checker and C executable hashes match the
[warm comparison](#combined-checker-without-page-advice). Other cores
were busy with proof work and some runs overlapped trace analysis.

| Plain file, CPU 17 | Median wall s (range) | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|
| Verified checker | 76.33 (73.94–76.76) | 58.59 | 15.14 | 21,136,696 |
| Unmodified C | 138.29 (135.06–141.89) | 119.35 | 17.64 | 23,052,332 |

[Five pairs including zstd](benchmark/paired-zstd.json) each started
with zero of 279,111 compressed pages resident. Both checkers accepted
all decoded files and each file had the original SHA-256. The median
of the paired total-time ratios was **0.5712** (range 0.5631–0.5983).
All 20 plain and compressed checker samples reported zero anonymous
huge pages. Each column gives its own median, except for peak RSS.

| Compressed file, CPU 17 | Total wall s (range) | Decompress s | Check s | Total user s | Total system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|---:|
| Verified checker | 82.94 (81.36–86.52) | 11.65 | 71.20 | 65.40 | 16.41 | 21,136,696 |
| Unmodified C | 145.93 (142.44–147.29) | 11.36 | 134.16 | 124.87 | 19.52 | 23,052,332 |

### Locality profile

Run `CPU=18 PROFILE_MIB=512 make profile-near` for the
[prefix profile](benchmark/typed-near-profile-512.json). It stops at
536,870,912 bytes plus an invalid empty record to force rejection.
The sample adapter uses the same [linked image](#inline-locality-build)
as the candidate, including the starter. It collects instruction
pointers every millisecond of CPU time. The [post-run audit](benchmark/typed-sample.h)
checks descending links, recomputes each physical bucket and its exact
residue mask and counts plain projections omitted from the table.
The reported wall time includes this audit. The prefix uses different
capacity bounds from a short smoke test. Omit `PROFILE_MIB` for the
complete file.

The checker processed 17,126,902 claims. Of 10,141 samples in the
checker, 1,586 landed in the larger-child interners and 650 in the
other compact interners, 22.05% together. The projection dictionary
held 35,877,953 of 42,597,651 nodes. The other 6,719,698 took the
direct path. The longest named term and projection chains measured
35 and 25 entries respectively. The audit counted 502,279 and 448,426
insertions, respectively, whose residue bit was already set in their
bucket. These counts exclude hits and include neither the table lookup
cost nor the number of chain elements compared during a lookup.

### Record reader experiment

`CPU=18 make bench-frame` compares the locality starter with two
experimental [readers](src/frame.S). Each one scans printable bytes
through LF and computes the payload length from the pointer difference.
The `quad` variant first skips complete four-byte printable groups.
The [link check](benchmark/frame.py) verifies the original 26,621 bytes
except for the 87-byte record slot. Both readers passed the [guard-page
tests](tests/line.c), all 359,399 records of prime.50, the linked prime
check and the declaration tests.

The [rotating prefix trials](benchmark/frame-prefix.json) used the same
128 MiB workload as the [locality experiment](#bucket-locality-experiment).
Medians over three rotations on CPU 18 were 2.479 s with the old
reader, 2.406 s for `byte` and 2.394 s for `quad`. Proof jobs and a
separate C comparison ran on other cores. These experimental timings
concern the prefix only. The simpler byte loop is the first proof target.

[HT_FRAME_SUBROUTINE](proof/frame.ml) passed an incremental HOL Light
replay with no open hypotheses. Its contract substitutes the 87-byte
reader in the original `ht_record_spec`. The loop retains the first
byte, checks printability and LF and computes the exact length and
both remaining cursors. The [linked inventory](tests/forms-frame.md)
has 96 forms at 7,425 core and 21 startup positions including padding.
`CPU=18 make test-frame-start` passed on pruned FLT, including the
60-region audit and declaration checks. The build used by `make prove-frame`
matches the experimental `frame-byte` executable byte for byte.

The full `make prove-frame` replay from a fresh archive of
[`6e9b37f`](https://github.com/JUrban/verified-holtrace/tree/6e9b37f0c524def23964dd12562703bafb6003ea)
reported `TYPED_CHECKED`. It includes HT_START_TASK_MACHINE, all three
linked instances, HT_START_MODEL_MACHINE and HT_START_ARITH_MACHINE.
Both `typed-frame` launchers matched the fresh executables, images
and tails with `cmp`. The two `typed-scan` executables use the faster
external name scanner below. Their full images and tails matched
the clean proof artifacts too.

A second clean `make prove-frame` used
[the report revision `1c3b054`](https://github.com/JUrban/verified-holtrace/tree/1c3b0542162a2dada41cd32a97fecebb193c3f26).
This build links both scanners under both page policies as part of
the proof target. The fresh HOL Light session reported `TYPED_CHECKED`
through HT_START_ARITH_MACHINE. All four executables, extracted images
and 25,981-byte checker sections matched the corresponding local builds
with `cmp`. This includes both timed `typed-scan` executables.

A further replay at `1c3b054` started with an anonymous GitHub clone on
this host. It ran setup, public tests, `test-pages`, `test-near` and
`make prove-frame`. The clean proof finished at `TYPED_CHECKED`.
All four executables, images and tails matched again. The original C
checker and the reserved C snapshot passed the normalized reference
checks. This repeats the build from the published sources on the same
hardware.

| Artifact | SHA-256 |
|---|---|
| `build/typed-frame-base` | `032715680885deb1a09b3dc58d816ea2c039c5c8381dace862d2eb149738b5ac` |
| `build/typed-scan-base` | `9f5c05b0911cb7e0669e7f036cf3e5fe8c62b9a15f76e8fd052baa38ab279ff4` |
| `build/typed-scan-start` | `6ffd6ae23558c9d109618b3009f4184883086d260bc667f20e675e36eae4d350` |
| `build/typed-frame-start` | `260272bf544fc74a6b7bbc974521564cf659e28a7d339b6e75d117775d04834d` |
| 26,621-byte image | `60cb8cf93942531ed1f4bb9c970923841c080802a221a6c024ba8032dbf5d63b` |
| 25,981-byte checker | `fa835d470b08cb56950c735b664962c9d1d92b30c197c23d5e6e47d9d0758668` |

### Finding declaration names

The external adapter scans the file for `C` and `A` records to propose a
name manifest. The [SSE2 version](src/hint_scan.h) checks 16 consecutive
pairs of bytes for LF followed by one of those tags. The first record
is handled separately. It supplies hints to exactly the same 26,621-byte
[reader build](#record-reader-experiment). The [machine checks](SOUNDNESS.md#testing-the-caller)
still cover every record and check the names.

`CPU=18 make bench-hint-scan` compares just the search, excluding name
parsing and checking. [Five alternating pairs](benchmark/hint-scan.json)
on the warm pruned file found the same 3,583 record offsets each time.
The 3,558 constants and the two functions of each of the 25 type
definitions supply 3,608 names. Median time was 3.165 s for one `memchr`
per line and 0.499 s for the vector scan. Both scans shared one process
and one mapping. The first scalar pass includes the initial mapping faults.
Other proof and timing jobs ran on separate cores.

`CPU=18 make test-scan-start test-scan-base` checks the [byte pairs, lanes
and guard pages](tests/hint_scan.c), audits the full entry layout and runs
the anchor regressions with and without page advice. Both executables
passed. The scanner belongs to the unverified adapter. Use
`CPU=17 make bench-scan-snapshot bench-scan-base` for whole-process timing.

### Fused reader with huge pages

`CPU=17 make bench-scan-snapshot` ran [five alternating pairs](benchmark/paired-scan-snapshot.json)
of `typed-scan-start` and the [modified C control](#nearly-full-huge-page-coverage-in-both-programs)
on warm pruned FLT, with proofs on other cores. The checker uses
the [cleanly replayed reader image](#record-reader-experiment) with
an SSE2 name scan in the launcher. Every process accepted. The
[page samples](benchmark/PAGES.md#fused-reader-against-the-reserved-c-snapshot)
at 45 s showed 99.9975–99.9976% coverage in the x86 launcher and
99.7309% in C.

| Program | Median s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Modified C | 122.011 | 121.184–122.303 | 114.518 | 7.535 | 23,074,820 |
| `typed-scan-start` | 67.354 | 66.859–68.139 | 63.491 | 3.780 | 22,064,916 |

The median paired wall-time ratio was 0.55071 (0.54809–0.55776).
This series includes the scan, allocation and process startup and
exit. It gives no separate estimate of the benefit of the new record
reader and the launcher change.

### Fused reader without page advice

`CPU=17 make bench-scan-base` ran [five alternating pairs](benchmark/paired-scan-base.json)
with unmodified C, the same warm file and proofs on other cores.
Both checkers accepted every run. All ten [samples at 45 seconds](benchmark/PAGES.md#fused-reader-without-page-advice)
showed zero anonymous huge pages. The [linked checker](#record-reader-experiment)
is byte-identical to the one in `typed-scan-start` including the
initializer and class data. The median within-pair wall-time ratio
was 0.60944 (0.60289–0.62391), a reduction of 39.06%. The medians
correspond to 47.84 and 28.88 MB/s for x86 and C respectively.

| Program | Median s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C | 135.597 | 133.989–136.534 | 119.061 | 16.368 | 23,052,332 |
| `typed-scan-base` | 81.853 | 81.750–84.722 | 68.176 | 13.577 | 21,641,168 |

### Dispatch experiment

`CPU=18 make bench-shortcut` tests [three experimental paths](benchmark/shortcut.S)
through the 38 padding bytes of the byte reader. A five-byte call is
redirected. The [builder](benchmark/frame.py) compares the rest of the
image with the control, runs prime.50 and tests changes to declarations.
The [four rotations](benchmark/shortcut-prefix.json) used the same
128 MiB prefix on CPU 18 while other jobs ran on the host.

| Routing | Median s | Range s |
|---|---:|---:|
| Original gates with fused reader | 2.410 | 2.403–2.421 |
| `e` to the ordinary dispatcher | 2.361 | 2.349–2.382 |
| Also `t` with no pending definition to that dispatcher | 2.334 | 2.325–2.342 |
| `e` to that dispatcher and ordinary `t` directly to the claim handler | 2.301 | 2.285–2.302 |

The third shortcut writes the tag before classifying it. Its proof
would have to account for the write on every path, including malformed
input and all declarations. These three programs have no machine
soundness theorem.

`CPU=18 make bench-late` repeats the [four rotations](benchmark/late-prefix.json)
with two more routes. Both first test the opcode and pending definition
flag. An `e` record always reaches the tag store. A `t` reaches it only when
the pending code is zero. The other paths enter the original anchor gate
without any preceding writes. In the direct variant, `e` reaches the
store with carry clear. The unsigned test for a pending code below 1
selects `t` with carry set. The store preserves carry and the final
branch chooses the corresponding handler.

| Routing | Median s | Range s |
|---|---:|---:|
| Original gates with fused reader | 2.399 | 2.382–2.408 |
| Direct with early store | 2.284 | 2.276–2.290 |
| Direct with delayed store | 2.291 | 2.289–2.360 |
| Delayed store, both via export gate | 2.341 | 2.322–2.400 |

The direct route with delayed store uses the full 38 bytes. Both
variants passed the same declaration and prime tests as the earlier
experiment. These prefix timings include unrelated proof load. The
direct route has a separate replay below.

`CPU=17 make test-late-start` builds the direct route from [late.S](src/late.S)
with the vector name scanner. The image matches `shortcut-4` byte for
byte. [The inventory](tests/forms-late.md) has 96 forms, 7,396 core
positions and 21 startup positions. Both page policies passed the
60-region entry audit, the declaration checks and prime.50. Standalone
HOL Light checks passed for the [tag and carry tests](proof/late_code.ml),
[declaration hook](proof/late_hook.ml), [two-way branch](proof/late_forward.ml)
and [claim entry](proof/late_inner.ml). After the 64-bit address
annotation in `40c2afa`, the incremental replay reached HT_TASK_MACHINE,
HT_START_TASK_MACHINE, all three linked instances, HT_START_MODEL_MACHINE
and HT_START_ARITH_MACHINE. They have no open hypotheses or free term
variables. `check_axioms()` and `ht_check_start()` passed, and `cmp`
matched the linked executable and image against the timing build.
The first clean `make prove-late` reached the same final theorems, then
the audit reported an open typed interface. The sole free variable was
`job` in the internal `HT_LATE_REGULAR`. At `71254a2` the audit checks
it alongside `HT_TD_REGULAR` after [generalizing the task](proof/typed_task.ml#L57).
The exported theorems still have direct closure checks. The corrected
audit passed in the incremental session.

Separate fresh builds at
[`71254a2`](https://github.com/JUrban/verified-holtrace/tree/71254a23f96d701c2fc74a86387634b22a98a5ab)
then passed `make prove-late`, `make prove-refs` and `make prove-marker`.
Each clean HOL Light process reported `TYPED_CHECKED` after the generic
task theorem, three linked task instances, model and arithmetic corollaries,
the corrected audit and the byte check. In all three builds `cmp`
matched both local executables, both linked images and both checker
sections against the rebuilt artifacts.

| Artifact | SHA-256 |
|---|---|
| `build/typed-late-start` | `f20308b04cc3bc1efd656d4543c38c0d4d861795fce10ea0fef534208299cb39` |
| `build/typed-late-base` | `aa4989604376a8d43a3f7988ee1d6a8ab0f1cc22fdda305364d8c096546b5174` |
| 26,621-byte image | `83db34c2f53ba4ac31f5f4c63bea1406f17d72f442d8d2e985c180b7256e4092` |
| 25,981-byte checker | `2db20cad7cafa40deb96d79112c8389cf752a0b1cd75e07513bc28f072e39a0b` |

### Direct dispatch with huge pages

`CPU=17 make bench-late-snapshot` ran [five alternating pairs](benchmark/paired-late-snapshot.json)
on pruned FLT. Both programs requested transparent huge pages. The
[45-second samples](benchmark/PAGES.md) cover anonymous pages and show
at least 99.73% huge-page coverage in both processes. The C program is
the modified snapshot control. All ten runs accepted.

| Program | Median s | Range s | Median user / system s | Peak RSS KiB |
|---|---:|---:|---:|---:|
| C snapshot control | 121.297 | 120.142–123.256 | 114.627 / 5.731 | 23,073,752 |
| `typed-late-start` | 65.489 | 64.429–65.972 | 61.637 / 3.765 | 22,064,916 |

The median within-pair wall-time ratio was 0.5399 (0.5329–0.5446).
This compares each program from process start to exit on the same
warm file and core with proof jobs active elsewhere.

### Direct dispatch without page advice

`CPU=17 make bench-late-base` ran [five alternating pairs](benchmark/paired-late-base.json)
on pruned FLT against the unmodified C checker. All runs accepted the
warm input. All [ten samples](benchmark/PAGES.md) at 45 seconds recorded
zero anonymous huge pages. Proofs ran on other cores.

| Program | Median s | Range s | Median user / system s | Peak RSS KiB |
|---|---:|---:|---:|---:|
| Unmodified C | 135.309 | 135.028–137.026 | 119.307 / 16.130 | 23,052,332 |
| `typed-late-base` | 81.053 | 80.667–82.072 | 67.156 / 13.578 | 21,641,168 |

The median paired ratio was 0.5977 (0.5915–0.6078), or 40.23% less
wall time. The 81.05 s median and the [earlier 81.85 s](#fused-reader-without-page-advice)
come from separate series. Their ranges overlap. These measurements
alone give little reason to switch the default build.

### Malformed inputs at the linked entry

`CPU=18 make test-linked` builds the locality, fused reader, direct
dispatch, shared operand, marker bit 15, four-byte and combined versions without page advice. It needs no FLT data. Their
[linked executables](tests/linked.py) agreed on all 2,083 cases, with
53 acceptances. The input set includes all prefixes of the box trace,
all 256 opcodes at three positions, printable and malformed records at
page boundaries and 1,024 seeded mutations. A prefix ending immediately
before the last export is a complete proof. The test checks the exact
verdict and exit status on known cases and agreement on the others.
Each executable also returned 111 with no verdict when limited to
256 MiB of address space on the valid input.

[The build script](scripts/wide.py) also runs the box and, when installed,
prime.50 [regressions](tests/typed.py) on the linked starter executables
before copying them out of the build directory. These tests cover
changes to S, T and X, a repeated definition, overflowing reference,
type and symbol collisions and a mismatched final inference. Their
purpose is to catch integration errors in the assembled programs and
launchers. Agreement alone does not establish soundness.

### Bucket widths on the direct dispatch prefix

`CPU=18 make bench-buckets` changes [only the immediate operands](benchmark/buckets.py)
for one class of interner in each series. It compares every image with
the expected patch, checks prime.50 and the declaration regressions,
then rotates the programs over the 128 MiB anchor prefix. The 14 compact
copies serve the named atoms and smaller dictionaries. The three
larger-child copies serve named compound terms and projections.
A smaller shift output or offset leaves full key comparisons intact.
The new programs are unverified timing probes.

| Rotation | Widths in bits | Median seconds, in order | Peak RSS KiB, in order |
|---|---|---|---|
| [Compact hash output](benchmark/bucket-atom.json) | 28, 25, 22, 20 | 2.146, 2.169, 2.243, 2.547 | 1,071,976, 1,071,984, 916,328, 891,760 |
| [Larger-child offset](benchmark/bucket-offset.json) | 10, 7, 12, 15 | 2.163, 2.139, 2.186, 2.306 | 1,071,984, 1,071,976, 1,071,976, 1,071,980 |
| [Smaller offsets](benchmark/bucket-narrow.json) | 10, 4, 6, 7, 8 | 2.145, 2.155, 2.139, 2.133, 2.137 | 1,071,984 for all |

The first entry of each row is the original dispatch candidate. The
first two series use four rotations each, the third five. Proof jobs
and a full-file timing series occupied other cores. Reducing the compact
hash width traded speed for memory. The seven-bit offset had the
lowest median in both offset series. The range in the last series
(2.125–2.153 s) overlaps the control (2.127–2.178 s), so these data
alone do not warrant changing the ten-bit offset.

### Reference decoding in the dispatch build

`CPU=18 make bench-quick` compares [three decoder probes](benchmark/quick.S)
with the direct dispatch build. Each replaces exactly 17 copies of
the 292-byte index decoder. They load byte classes into 32-bit registers,
process the first digit separately and test overflow before any shift
that could exceed 64 bits. [The harness](benchmark/quick.py) checks
each against the [reference parser and guard pages](tests/index.c),
compares the expected linked image, and tests box, prime.50 and the
pruned anchor prefix before the timed runs.

| First classification | Median s | Range s |
|---|---:|---:|
| Unchanged dispatch build | 2.1401 | 2.1372–2.1416 |
| Short token first | 2.1187 | 2.1153–2.1314 |
| Digit first | 2.1038 | 2.0987–2.1156 |
| Zero first | 2.1215 | 2.1170–2.1247 |

These [four rotations](benchmark/quick.json) on the 128 MiB anchor
prefix ran with proofs and a separate timing series on other cores.
Digit first took 1.7% less time by ratio of medians. These are exploratory
executables. The existing machine theorem uses the original decoder.

### Resolving three references with shared registers

`CPU=18 make bench-refs` replaces the two 419-byte decoders for
application and abstraction records in the direct dispatch build.
Both need one type and two term references. The [new routine](benchmark/refs.S)
keeps the byte cursor, remaining length and classification tables in
registers through all three lookups. Each call checks its own bounds
before reading the arena. Carry signals failure. The two specialized
probes additionally recognize absolute type index 0 and index 1 with
a space.

| Probe | First class | Specialized types | Median s | Range s |
|---|---|---|---:|---:|
| Unchanged dispatch | Short | No | 2.1458 | 2.1312–2.1535 |
| `refs-0` | Short | No | 2.0505 | 2.0417–2.0593 |
| `refs-1` | Digit | No | 2.0559 | 2.0537–2.0707 |
| `refs-2` | Short | Yes | 2.0424 | 2.0351–2.0580 |
| `refs-3` | Digit | Yes | 2.0475 | 2.0432–2.0539 |

[Five rotations](benchmark/refs.json) used the same 128 MiB anchor
prefix and preflight checks as the single-reference probes. The
simplest version, `refs-0`, took 4.44% less time by ratio of medians.
Its range overlaps that of `refs-2`. The proof uses `refs-0` to avoid
introducing special type cases.

### Shared operand decoder

`CPU=18 make test-refs-start` checks a [200-byte decoder](src/operand.S)
and [wrapper](src/fast_args.S) against the `refs-0` probe. Both the
linked image and the complete `typed-refs-start` executable matched
that probe byte for byte. The two launchers passed prime.50, the
60-region entry audit and the declaration tests. The [inventory](tests/forms-refs.md)
has 97 forms, with 7,594 core positions including padding and 21 in
the starter. The extra form is `sub r32,i8` on the rejection path.

[HT_OPERAND_SUBROUTINE](proof/operand_read.ml) checks short, absolute
and relative references, including rejection on overflow or a missing
slot. [HT_FAST_ARGS](proof/fast_args.ml) composes three calls and
checks the payload ends exactly after the third operand. It has the
same contract as HT_ARGS_SUBROUTINE with the code replaced, including
the 72-byte scratch allowance. Both passed incrementally. The application and
abstraction wrappers also passed on the new bytes in a separate
incremental session. The [clean linked replay](#dispatch-experiment) passed via `make prove-refs`.

| Artifact | SHA-256 |
|---|---|
| `build/typed-refs-start` | `c1c16e0f0a9342bc657aeff4b99908c204bb7de7eb564bdb758f90df43b79f2b` |
| `build/typed-refs-base` | `9b5c752f3e1e638b77c8c4b0c6a8a961b20df7b3bb5688203ec2dce4330130c3` |
| 26,621-byte image | `44347f7a37566b3f1c4cca6981e698a4abd3aff4aa8066c1b963baac2a1677a2` |
| 25,981-byte checker | `74f0acbaca9e51c0688cf597d525d2bf9eaa523b0fa8674472252cb8ea20855e` |

### Which mask bit to reserve

`CPU=18 PROFILE_MIB=512 make profile-refs` repeats the [locality
profile](#locality-profile) on the [shared operand image](benchmark/typed-refs-profile-512.json).
Every pool histogram, cursor and final graph count matched. The
interners accounted for 1,947 of 8,352 samples in the checker (23.31%).
That includes 1,459 in the three larger-child copies.

In the direct projection build, a lambda sets bit 31 in the mask.
A free variable whose ID ends in five one bits sets it too. Consequently a term
without a lambda can still require a lookup. The [profile
adapter](benchmark/typed-sample.h) counts each possible choice for
this shared bit after the run. The count uses only nodes with neither
a lambda nor a bound index. Their masks contain only free-variable
bits, so this gives the exact number of direct allocations for
any single marker, given the same graph. All close and substitution
tests must still treat a set bit as inconclusive.

On this prefix 13,115,611 projected nodes had neither kind of binder.
With bit 31, 6,719,698 of them took the direct path. Bit 19 would
admit 11,629,360. Whether that saves time also depends on how often
a binder or substitution variable hits this bit in the rest of the
graph.

The [full pruned profile](benchmark/typed-refs-profile.json) changed
the ranking. `CPU=17 PROFILE_MIB=full make profile-refs` accepted all
109,639,392 claims with the 26 required declarations. The larger-child
interners accounted for 15,445 of 63,865 samples and the other compact
interners for 739, or 25.34% combined. The audit found the same
125,398,995 plain projections as the [wide build](#which-projections-can-reuse-named-terms).
The maximum chain lengths were 278 in the named table and 277 in the
projection table. These lengths warrant a full-file timing comparison.

| Marker | Direct allocations on pruned FLT | Remaining projected dictionary entries |
|---|---:|---:|
| 31, current | 25,514,009 | 249,432,826 |
| 19, best on 512 MiB | 70,640,474 | 204,306,361 |
| 0 | 107,976,068 | 166,970,767 |
| 15, best on full input | 114,425,587 | 160,521,248 |

`CPU=18 make bench-marker` tests [alternative encodings](benchmark/marker.py).
It uses BTS to form the variable mask and BT to select a bucket
probe. The bit 31 version controls for changing the instruction
sequence. All candidates passed prime.50 and the declaration tests.
Each rotation checks the same [closed prefix](benchmark/prefix.py)
ending with a repeated defining theorem. The candidates are timing
probes with no linked proof yet.

| Program | [128 MiB](benchmark/marker.json), median s (5 runs) | [512 MiB](benchmark/marker-long.json), median s (3 runs) |
|---|---:|---:|
| `typed-refs-start` | 2.058 | 8.516 |
| `marker-31` | 2.057 | — |
| `marker-0` | 2.046 | 8.454 |
| `marker-15` | 2.043 | — |
| `marker-19` | 2.046 | 8.425 |

The two alternatives in the longer trial were selected from the
prefix counts before the full-file audit finished. One earlier
128 MiB series was discarded and repeated in full because prefix
generation shared the timing core. The published series retains
outliers, including a 4.885 s control run and two longer-prefix runs
with over 120,000 minor faults. Proof jobs and a full-file profile
ran on other cores. The small differences on these prefixes give
little evidence about full-file performance.

### Marker bit 15 build

`CPU=18 make test-marker-start test-linked test-marker-forms` checks
the [assembler and proof specialization](scripts/marker.py). The
launcher with page advice matched the `marker-15` probe byte for byte.
Both launchers passed prime.50, the 60-region startup test, declaration
tests and the five-way linked regression. The [instruction list](tests/forms-marker.md)
substitutes `bt r32,i8` for `shl r32,cl`. No change was made to the
31-bit operand fields or the test distinguishing a lambda from an
application in the close routine.

The variable case sets a bit in a zeroed 32-bit register using the
low five bits of the variable ID. The projection loop and recursive
close set bit 15 at each lambda. The selection, variable, application,
lambda and reassembly steps passed incrementally. The [clean replay](#dispatch-experiment)
of `make prove-marker` also passed.

`CPU=18 PROFILE_MIB=512 make profile-marker` confirmed the [predicted
count](benchmark/typed-marker-profile-512.json) of 11,540,674 direct
allocations. The projection dictionary held 31,056,977 entries
instead of 35,877,953. Its longest chain fell from 25 to 18. The two
profiles agreed on all 32 counts and on the number of named and
projected nodes. Close visits fell from 35,812,740 to 35,795,007.
These runs include a graph audit after checking, so their times are
unsuitable for a comparison with C.

`CPU=17 PROFILE_MIB=full make profile-marker` then accepted the full
pruned proof. The [marker profile](benchmark/typed-marker-profile.json)
and [operand decoder profile](benchmark/typed-refs-profile.json) agree
on the input hash, 109,639,392 claims, 212,606,319 named nodes,
274,946,835 projected nodes and the predicted counts for every bit.
The marker changes how many projected nodes enter the dictionary.

| Pruned FLT | Bit 31 | Bit 15 |
|---|---:|---:|
| Direct allocations | 25,514,009 | 114,425,587 |
| Projection dictionary entries | 249,432,826 | 160,521,248 |
| Longest projection chain | 277 | 57 |
| Projection insertion misses | 154,812,585 | 70,359,887 |
| Close visits | 387,399,905 | 389,233,484 |

The 88,911,578 extra direct allocations match the reduction in dictionary
entries exactly. The occupied bit can also trigger unnecessary recursive
traversal. Full-file visits increased by 0.47% even though the 512 MiB
prefix showed a small decrease. Both measurements include a separate
physical chain audit. Use the paired series for wall time.

| Artifact | SHA-256 |
|---|---|
| `build/typed-marker-start` | `6aca6106f25cac37317121a9c916c84e1ead429df82df013193abb7563a81606` |
| `build/typed-marker-base` | `7ea1830084351e43502e09dabbf10e3f7e047f1f50350815c2a12895b087aec5` |
| 26,621-byte image | `6bf2b259bdbb67d4ea9e40fe3e62d3db2975ca60a6789262456bdfbec835aee9` |
| 25,981-byte checker | `9b4d93cb5515a53ec5fc5410c2e49c7c2d77e146edd9175ae13c5732e2edc575` |

### Reading multiple bytes at a time

`CPU=18 make bench-octets` builds two [record readers](benchmark/octets.S)
in the spare 144 bytes of each operand routine and redirects the record
call to the first copy. The [probe generator](benchmark/octets.py) checks
the old image hash, both padding regions, the original call and the exact
patched image. These probes use the shared operand decoder and its original
projection mask. Both passed the record harness, prime.50 and the
declaration tests.

| Reader | Median s | Range s |
|---|---:|---:|
| One byte | 2.046 | 2.045–2.050 |
| Four bytes | 1.968 | 1.967–1.977 |
| Eight bytes | 1.973 | 1.969–1.978 |

[Three rotations](benchmark/octets.json) used a 134,217,708-byte pruned
prefix with an anchor goal. The two word sizes overlap. Four bytes
require fewer temporary registers. A subtraction and an addition flag
the first invalid byte with a high bit, then a bit scan finds its
offset. Only the earliest flagged byte needs to be exact. Fewer than
four remaining bytes take the original scalar path to avoid any load
past the input. These are exploratory timings, with proof jobs active
and a full-trace benchmark on a separate core.

### Four-byte machine reader

`CPU=18 make test-quartet-start` ran the record harness including
all byte pairs and the 359,399 records of prime.50. Both page policies
passed the 60-region entry audit, declaration tests and prime.50.
The page-advised executable matched the four-byte probe byte for byte.
The [instruction inventory](tests/forms-quartet.md) has 101 forms over
7,450 core and 21 initializer positions. The [linked regression](#malformed-inputs-at-the-linked-entry)
also passed with this version included.

[HT_QUARTET_SUBROUTINE](proof/quartet.ml) passed incrementally.
The first hit is selected by `BSF` only when its input is nonzero.
The last zero to three bytes reuse the scalar loop proof.
The [driver specialization](scripts/quartet.py) calls the first copy
at driver offset 1012. [HT_QUARTET_LIVE](proof/quartet_link.ml)
uses the checked dispatch image at offset 229 and a 783-byte offset
within it. Both stack words are disjoint from the 144-byte reader.
The call, loop and availability arguments passed in isolation. The
full `make prove-quartet` replay at
[`fc0c567`](https://github.com/JUrban/verified-holtrace/tree/fc0c5672fa1342251d31da119179ab7ec1f2165c)
finished with `TYPED_CHECKED` including the model and arithmetic results.
Both linked executables and their full images and tails matched the
rebuilt files exactly.

| Artifact | SHA-256 |
|---|---|
| `build/typed-quartet-start` | `755661845e0ae3dbef9c8912975ebda379ab84df424f33d3c66adb58b32fd853` |
| `build/typed-quartet-base` | `de1ca66722c68e6760a001872a3b01d3bee6542af9c0bfc692f4b7eed61a48d3` |
| 26,621-byte image | `7bb1667bef311885d89290b543c0bac2db1492a6626c4929f5070b1fd643efc3` |
| 25,981-byte checker | `ffe5bf41c28e3597b9bc48c53345493430e539ec4e05a68c4cbba35b9b05ea79` |

### Combined checker

`make checker` builds `build/verified-holtrace` with the direct dispatch,
shared operand decoder, bit 15 classifier and four-byte reader.
The external adapter selects the [active bucket count](#choosing-the-active-bucket-count-from-file-size)
and supports `prime`, `multi` and `fermat`. For example, after setup
run `build/verified-holtrace prime build/prime.50`. The optional
`--huge-pages` flag goes before the task. Both policies use one ELF.

| Artifact built at `fdb9d4a` | SHA-256 |
|---|---|
| `build/verified-holtrace` | `b5c89f4575d6113d861264a63c9da70c96c9cf40976234dc8cbcf56d2f458c79` |
| 26,621-byte image | `a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f` |
| 25,981-byte checker | `6a9c2e2c37cd5b4687d454455f23d3763d51bbce56adde27c9f924eab3ec7522` |

The [instruction inventory](tests/forms-checker.md) records 101 forms
over 7,450 core and 21 initializer positions. The [linked regression](#malformed-inputs-at-the-linked-entry)
passed across all seven binaries. `CPU=18 make test-checker`
uses public fixtures for the record harness and prime.50 under both
policies. `CPU=18 make test-checker-entry` adds the declaration tests
on a prefix of pruned FLT. The entry audit passed on all three tasks and also on pruned
FLT with `--huge-pages`. A clean `make prove-checker` at `fdb9d4a` from a
source archive finished with `TYPED_CHECKED`. This covered `HT_TASK_MACHINE`,
`HT_START_TASK_MACHINE`, the FLT, prime and Jordan instances and both
the model and host arithmetic corollaries. The build compared the linked
section with the image supplied to HOL Light. The checker, the complete
section and the ELF matched the timed build byte for byte.

A [fresh public clone at the report revision](https://github.com/JUrban/verified-holtrace/tree/7f2319f4a6b1905a90886a660bea03fde4095031)
ran `make setup`, `make -j2 test test-pages test-checker test-checker-forms test-ingest`,
`make reference-snapshot` and `make prove-checker`. This second clean
run on the same host also reached `TYPED_CHECKED`. All three SHA-256
values above matched, as did [both normalized C images](REPORT.md#reproduction).
Neither replay used a checkpoint.

The second [run record](benchmark/checker-replay.json) gives an
approximate replay duration of 45 minutes. The HOL Light log spans
2,693 seconds from filesystem creation to last write. That interval
includes loading dependencies and excludes the preceding build. It gives no CPU time. At that revision, 841 tracked
`proof/*.ml` files contained 94,722 newline characters, including
earlier drivers and other experiments. This source inventory includes files outside any single theorem’s proof.

The [recorder](benchmark/replay_record.py) checks the log markers and
compares the proved section with the executable. To collect an analogous
record on Linux with filesystem birth times, run
`make prove-checker >build/checker.log 2>&1` after setup, then
`python3 benchmark/replay_record.py build/checker.log`. Run from a
checkout with no tracked changes.

For five alternating pairs per FLT comparison, use
`CPU=17 make bench-checker-snapshot bench-checker-base`. The former
selects `--huge-pages` and the C snapshot control, the latter the default
policy and unmodified C. `CPU=17 make bench-checker-library` uses
the default policy for prime.50 and multi.50. The harness records the
arguments and verifies the linked section hash.

### Combined checker with huge pages

The [five alternating pairs](benchmark/paired-checker-snapshot.json)
on CPU 17 used warm input, with proof replays on other cores.
Both programs accepted the complete pruned FLT trace each time.
The C control uses [modified allocation](#nearly-full-huge-page-coverage-in-both-programs).
At 45 s the [samples](benchmark/PAGES.md#combined-checker-against-the-reserved-c-snapshot)
showed 99.73% of C and over 99.99% of checker anonymous RSS on huge
pages throughout the series.

| Program | Median s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| C snapshot | 127.915 | 127.164–129.399 | 115.988 | 12.412 | 23,071,960 |
| Combined with `--huge-pages` | 58.751 | 58.437–59.293 | 54.926 | 3.786 | 21,958,396 |

The median within-pair wall-time ratio was 0.4595 (range 0.4582–0.4601).
These comparisons include the whole launcher call, input mapping,
declaration checks and final goal comparison on the checker side.

### Combined checker without page advice

[Five alternating pairs](benchmark/paired-checker-base.json) on CPU 17
used warm pruned FLT and the original C executable. Proof jobs were
active on other cores. A separate trace rewrite also ran during part
of the series. All ten checks succeeded, with zero huge-page coverage
in each [45-second sample](benchmark/PAGES.md#combined-checker-against-unmodified-c).

| Program | Median s | Range s | Median user s | Median system s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C | 136.872 | 136.197–137.731 | 121.018 | 16.191 | 23,052,332 |
| Combined | 72.892 | 72.759–73.644 | 59.407 | 13.017 | 21,136,696 |

The median within-pair wall-time ratio was 0.5342 (range 0.5316–0.5354).
This uses the original pruned file with the same SHA-256 digest and
all 109,639,392 claims in both programs.

### Combined checker on unpruned FLT

`CPU=13 make check-joined` verifies the [unpruned single file](benchmark/checker-joined.json)
from the beginning. The released image accepted 6,775,192,809 bytes
and 207,386,250 claims, with the same statement and 26 declaration
checks as on the pruned file. The warm-file run used `--huge-pages`,
took 146.135 s wall (96.371 user, 45.788 system) and peaked at
34,385,588 KiB RSS. At 65 seconds only 15,243,264 of 17,556,704 KiB
anonymous RSS used huge pages. This was one coverage test under load
on a different core from the paired benchmarks.

### Combined checker on the library tasks

`CPU=17 make bench-checker-library` used the same executable and
unmodified C on warm files without page advice. All comparisons
alternated order, with fresh single-threaded processes and proof
replays running on other cores. Every run accepted.

| Input | Pairs | C median (range) | Checker median (range) | Median paired ratio |
|---|---:|---:|---:|---:|
| [prime.50](benchmark/paired-checker-prime.json) | 25 | 81.38 ms (78.30–88.76) | 41.87 ms (40.13–45.91) | 0.5130 |
| [multi.50](benchmark/paired-checker-multi.json) | 5 | 29.309 s (29.254–29.311) | 15.765 s (15.748–15.791) | 0.5380 |

Peak RSS in KiB was 18,860 versus 18,916 for prime, and 5,938,732
versus 5,685,180 for multi. These tasks require their exact closed
statements in the checked trace contexts and the standard three
axiom vectors, with no additional declaration pins.

### Exporting a checker proof

A separate `make count-proof` builds a private instrumented HOL Light
tree. [The counter](scripts/count-proof.py) shadows the ten primitive
rules and three theory-extension calls just after `basics.ml`. It counts
calls that return successfully, including repeated proofs and auxiliary
lemmas, before exporter sharing or pruning. This run reached `TYPED_CHECKED`
and reproduced the [combined image](#combined-checker). Use the stock
clean replays above for the machine proof.

| [Cumulative calls](benchmark/proof-counts.json) | Ten ordinary rules | Three extension functions |
|---|---:|---:|
| Core library | 6,082,595 | 285 |
| After x86 base | 30,615,408 | 1,910 |
| Before the scalar framer module | 54,843,282 | 2,139 |
| Before its final subroutine proof | 55,958,339 | 2,141 |
| After that proof | 56,345,214 | 2,141 |
| Generic call theorem | 455,718,099 | 3,933 |
| Generic call including startup | 461,650,197 | 3,962 |
| End of the instrumented build | 463,541,064 | 4,037 |

The [framer module](proof/frame.ml) contributed 1,501,932 ordinary
calls, or 75,097 per non-padding instruction across its twenty
instructions. The final subroutine proof alone used 386,875. The full
run loads dependencies in a different order from a framer-only export.
These counts give a cost for proving code, not a HOLTrace file size.

The [framer task](proof/frame_task.ml) obtains its exact goal from
`ht_frame_spec` independently of the exported proof. It pins operator
indices for the unpruned bootstrap. `make prove-framer-task` at
`5e8bbe3` passed a clean replay through `HT_START_FRAMER_MACHINE`
and generated the same 72,353 words as the incremental proof. The
subsequent `make link-framer-task` at `25d3976` used that goal and
checker image to reproduce the separate framer launcher. The main
executable continues to use its original three tasks.

| Artifact | SHA-256 |
|---|---|
| `build/framer.tokens` text | `584f1079471cfdb1d929cf4c6cfbe5fff00665a12653eb821d893799bb40f395` |
| `build/check-framer` ELF | `431316702f3343bf4a91e2f6cc05e3ea1ea0ddd401b8711cd3d8903e893737a8` |

The [export script](scripts/export-frame.sh) starts with an empty
file. `CPU=5 make export-frame` uses the stock exporter. `CPU=12 BUFFERED=1 make export-frame`
uses a [private copy](scripts/buffer-export.py) with buffered writes,
deeper bounded dictionary hashes and no individual lookup timers.
The kernel source is unchanged. The two exports matched for all
44,838,272 bytes of the core library (1,708,712 claims), digest
`f90fd844445eb01c41ec813981f01de49c87f913d74b4ec7005786024e0d91f0`.
The stage took 638.36 and 337.58 CPU seconds respectively in single
runs under load. See the [full machine proof exports](#rechecking-the-complete-machine-proofs) for the later experiment.

`CPU=11 INDEXED=1 make export-frame` also buffers the stream. Its
[term index](scripts/export-keys.ml) uses ordered child IDs or literal
names and types, then keys sequents by lists of term IDs. A small
[cache hint](scripts/export-slot.c) selects a bucket for an OCaml
object. A hit requires physical equality against a retained reference.
Movement by the garbage collector can cost a hit. Neither this producer
nor the cache is part of the checker image.

This version took 143.20 CPU seconds through the same core stage.
It matched 104,432,905 bytes of the running stock export with `cmp`
(prefix SHA-256 `9e5af6c51f487b973bfe23fff7ca5f0b7a420b7158c2716d25fb87ffd96493b5`)
and 101,854,592 bytes of the buffered variant. We stopped the two slower
runs there. At a claim boundary at byte 104,278,019, C accepted all
3,841,740 claims. The verified image consumed the same number of
claims and rejected the unfinished proof at the goal check.

The task requires the exact framer statement and standard three
axioms. Its declaration pin list is empty. Success gives
derivability in the trace’s checked theory. Identifying all the x86
definitions with the original development would require further
work. A self-check by itself cannot establish consistency.

### Deep abstractions and proof export

The [depth scan](benchmark/depth.cpp) counts nodes along a longest
application or abstraction path, including the final leaf. In a
154,021,154-byte prefix of the framer export, 38 abstractions had
bodies deeper than 1,024. The deepest body had 2,113 nodes. The
released checker reached `t` for claim 4,874,342 and rejected it.
A GDB breakpoint at `ht_inference+0x1e8d` showed `R8=0` and
18,247,514,370 remaining projection visits. This is the frame limit,
independent of the substitution visit limits. Mask tests can skip
some deep trees.

[The alternate stack configuration](scripts/deep.py) scales the work
area from 48 to 384 KiB, covering 8,192 recursive frames, or 49,152
pending words in an iterative walk. It changes the stack displacements
and comparisons, the byte assertions and the caller footprint. It
keeps the existing visit budgets. `CPU=18 make test-deep` exercises the
boundary in both binaries and checks the prime.50 entry layout. The
[depth tests](tests/depth.py) add a proof under a lambda with the
bound variable at the bottom of an application chain, then repeat
the original goal. The smaller build accepts depth 1,024 and rejects
1,025. The larger one accepts 1,025, 2,113 and 8,192 and rejects 8,193.
C accepts all five. At a later prefix boundary (255,012,218 bytes),
the experimental larger build consumed 8,091,468 claims and rejected
the unfinished proof at EOF. The entry audit checked 33 disjoint
regions and 1,938 manifest rows.

The indexed producer's first attempt stopped at `DECODE_LEN_THM`.
That s2n-bignum conversion tests the physical identity of the list
suffix. Replacing HOL objects by structurally equal earlier ones can
break this test. `CPU=12 IDENTITY=1 make export-frame` now records the
same numeric IDs while returning the original objects to HOL. It
keeps counters in place of three archives of old OCaml objects.
The producer is untrusted. A failed export is never published as
`frame-identity.50`.

### Rechecking the scalar framer proof

The [complete export](benchmark/framer.json) of `HT_FRAME_SUBROUTINE`
starts at the HOL Light bootstrap. No theorem is imported. The
identity-preserving producer finished with `FRAME_EXPORTED`. The
SHA-256 of `build/frame-identity.50` is
`54ec713fc1b97a26ba9a442e521e65786f89c4fbbae71076be4d5fa7352966f8`.
It has three axiom records, 2,050 constant definitions, 47 type
definitions and one final name. Counts below are cumulative.

| Through | Bytes | Claims | Export CPU s |
|---|---:|---:|---:|
| HOL Light core | 44,838,272 | 1,708,712 | 140.98 |
| x86 base | 277,283,874 | 8,725,704 | 947.14 |
| Record reader | 315,388,341 | 9,972,373 | 1,851.07 |
| Scalar framer | 317,550,498 | 10,040,854 | 1,938.09 |
| Final name | 317,550,520 | 10,040,854 | |

The framer module adds 68,481 exported claims for 20 non-padding
instructions, about 3,424 claims per instruction. The earlier
primitive-call count includes repeatedly produced facts that the
exporter reuses by ID. The dependency cost dominates this small
component. Neither ratio estimates the full checker accurately.

The complete file contains 130 abstraction bodies deeper than
1,024 nodes, with a maximum of 2,115. The larger-stack build and C
accepted it in single runs of 6.02 and 10.03 s respectively on CPU 18.
The entry audit checked 2,144 manifest rows and 33 disjoint regions.
This [task](proof/frame_task.ml) uses the original operator numbering.
A clean `make prove-deep link-deep-task` at `46522f2` reached
`HT_START_FRAMER_MACHINE` and `TYPED_CHECKED`. The two linked executables,
their images, the core and the framer vector all matched the measured
builds byte for byte. The larger-stack image has SHA-256
`f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99`.
The `check-framer-deep` ELF has SHA-256
`c0f4e09c7a741fcd1716fad11f79149f38d2cc3784752fcb11831c64e6d7b50f`.

#### Candle cross-check

[Candle](benchmark/candle/framer.json) also replayed all 10,040,854
claims on CPU 18 with an 11 GiB heap. Replay took 214.99 s and
the process took 244.32 s including startup and printing. There
were 15,027 hypothesis order differences and no other mismatches.
[The separate comparison](benchmark/candle/check_export.py) matched
the printed closed goal against the independently reflected assertion
and checked all three axiom statements. Two runs produced the same
[printed export](benchmark/candle/framer.sexp). This uses the patched
FFI and an unverified reader. After `make candle-setup` and
`make framer-identity`, run `CPU=18 make candle-framer`.

#### Pruning the exported proof

Selecting only `HT_FRAME_SUBROUTINE` with the upstream pruner yields
51,011,754 bytes and 1,720,127 claims. C accepts. The x86 checker
requires both subset laws and rejected the first missing claim, for
`sum` after claim 101,251. The [producer](benchmark/prune-framer.py)
now performs two passes. It discovers the required type operators
and then temporarily names both laws of each of these 39 operators
as additional roots. It removes the temporary names after pruning.
The resulting proof has 27 additional claims and costs 1,342 extra
bytes. It reaches a maximum abstraction body depth of 545.

The [pruned task](proof/pruned_frame_task.ml) reflects the same
`ht_frame_spec` with the new indices of `tybit0`, `word`,
`component`, `address_uarch_event` and `x86state`. HOL Light derives
the 64,387 words of the target from this statement. Their serialized
text has SHA-256
`b9a16f7a51aba60e3f53b50e101de367543c7acaf79f7b861306508d8d7e7829`.
The checker with the original vector reads all 1,720,154 claims
and rejects at the goal comparison. The checker with the new vector
accepts. [Five alternating pairs](benchmark/pruned-frame.json) on
CPU 11 gave medians of 1.367 s for the released image and 1.926 s
for unmodified C, on the same host under load. The entry audit checked
1,500 manifest rows and 33 disjoint regions.

| Artifact | SHA-256 |
|---|---|
| `build/frame-laws.50` | `d67d1a94725e86cd4f128b382833d7b5fe01af34026bb313ad775ef60ceecc33` |
| `build/check-pruned-frame` ELF | `ba33313521f7c76b65b83b984b03c1813480e50abadc21abe089bcb414f67d6e` |
| `.ht_start` shared with `build/verified-holtrace` | `a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f` |

A clean archive of `7e3d8f7` passed `make prove-framer-task
link-framer-task link-pruned-frame` on CPU 9 with the pinned local
dependencies and no HOL checkpoint. It reached `TYPED_CHECKED` after
`HT_START_FRAMER_MACHINE` and `HT_START_PRUNED_FRAMER_MACHINE`. Both
token files, the three linked executables and their complete checker
images matched the measured copies byte for byte.

After setup and reference preparation, use the following commands
sequentially to export, prove the tasks and run the measurements.

```sh
CPU=12 IDENTITY=1 make export-frame
make prove-framer-task
CPU=11 make replay-pruned-frame
make prove-deep
CPU=18 make replay-framer
```

Both tasks require the exact closed assertion in the checked trace
theory. Their lists of additional declaration pins are empty.
The tests therefore do not identify the trace definitions of x86,
`ensures` or `ht_frame_mc` with those in the source files. In
particular, the framer is a scalar component, and the released driver
uses the four-byte reader. This experiment provides an independent
replay of a component proof. It does not check `HT_START_TASK_MACHINE`
or prove consistency of the system carrying out the experiment.

### Rechecking the complete machine proofs

We used [two separate tasks](SELF_CHECK.md) for `HT_START_TASK_MACHINE`.
The 48 KiB and 384 KiB columns refer to the traversal space in the checker
**described by the theorem**. The executing x86 checker in both columns
is the [384 KiB build](benchmark/self/deep/image.txt). It checked its own
complete proof as well as the [release proof](benchmark/self/image.txt).
The two typed goals coincide. [Swapping the proofs](benchmark/machine-cross.json)
makes both checks fail at `ht_target_mc`, the first of 38 definitions
that distinguish the builds.

| Operation | Release proof (48 KiB) | Larger-stack proof (384 KiB) |
|---|---:|---:|
| Record the statement and definitions in HOL Light | [2,563.29 s, 1.52 GiB](benchmark/machine-export.json) | [2,606.98 s, 1.54 GiB](benchmark/machine-deep-export.json) |
| Export the proof in a second HOL Light process | [5,677.00 s, 4.09 GiB](benchmark/machine-export.json) | [5,764.00 s, 4.09 GiB](benchmark/machine-deep-export.json) |
| Raw file | [30,932,702 claims, 1,001,720,335 bytes](benchmark/machine-export.json) | [30,932,892 claims, 1,001,729,774 bytes](benchmark/machine-deep-export.json) |
| Check the raw file in C | [32.32 s, 5.88 GiB](benchmark/machine-export.json) | [32.17 s, 5.88 GiB](benchmark/machine-deep-export.json) |
| Prune the proof | [35.39 s, 2.25 GiB](benchmark/machine-export.json) | [35.09 s, 2.25 GiB](benchmark/machine-deep-export.json) |
| Pruned file | [14,081,016 claims, 482,293,734 bytes](benchmark/machine.json) | [14,081,173 claims, 482,301,213 bytes](benchmark/machine-deep.json) |
| Check the pruned file in C | [16.42 s, 2.94 GiB](benchmark/machine.json) | [16.44 s, 2.94 GiB](benchmark/machine-deep.json) |
| Check it with the 384 KiB x86 checker | [18.27 s, 2.90 GiB](benchmark/machine.json) | [17.78 s, 2.90 GiB](benchmark/machine-deep.json) |
| Replay it in native HOL Light | [92.04 s, 4.05 GiB](benchmark/machine-hol.json) | [91.63 s, 4.05 GiB](benchmark/machine-deep-hol.json) |
| Replay it in Candle with temporary abbreviations | [427.05 s, 24.02 GiB](benchmark/candle/machine.json) | [410.54 s, 24.02 GiB](benchmark/candle/machine-deep.json) |

These are single observations of wall time and maximum resident memory
on one Xeon Platinum 8173M core per process, with other jobs running.
The two producer rows time the fresh HOL Light processes, excluding
preparation, compilation and the conversion to task vectors.
The last four rows start with identical pruned input within each column.
They include process startup. The native HOL Light reader uses a
[sharing-aware comparison](SELF_CHECK.md#how-do-the-independent-replays-work).
Candle includes writing out the typed kernel results. The
[abbreviation plan](benchmark/candle/plan.cpp), post-run task audits,
GDB entry checks, rejection tests and compression are separate.
These runs measure different work and are not a paired speed comparison.

C checks the inference file. The x86 checker also enforces the goal,
three permitted axioms and 1,814 required declarations. The HOL Light
replay checks the exact closed goal and introduces no new axioms.
Candle reconstructs the middle of one proof block using temporary
assumptions that its kernel discharges. From the returned equations
we reconstructed the [release](benchmark/candle/machine-context.json)
and [larger-stack](benchmark/candle/machine-deep-context.json) tasks
word for word. The [GDB control](benchmark/machine-limit.json)
records why the 48 KiB image fails on its own proof.
[Reproduction commands and scope](SELF_CHECK.md) ·
[Certificate hashes](benchmark/self/SHA256SUMS)

### One executable for both proofs

[One executable](benchmark/deep-fermat.json), `build/self-deep/check-machine`,
checked its own proof and the [published Fermat certificate](#published-fermat-certificate).
The launcher contains both tasks. The executable’s hash and the proved
`.ht_start` section stayed the same throughout. In each fresh process the task
selected either 1,814 declarations for the machine theorem or 26 for Fermat.

| Task | Work list | Page advice | Wall time | Range | Peak RSS KiB |
|---|---:|---|---:|---:|---:|
| Own proof | 384 KiB | None | 16.44 s, one run | — | 3,036,652 |
| Fermat | 384 KiB | Huge | 30.65 s median | 30.19–32.24 s | 12,171,532 |
| Fermat, release control | 48 KiB | Huge | 30.59 s median | 30.17–30.70 s | 12,171,516 |

The [driver](benchmark/deep_fermat.py) checks the input and section hashes,
warms the files and verifies every verdict. After the self-check it ran
four alternating Fermat pairs on CPU 17. Both launchers used the
[sparse mapping change](https://github.com/JUrban/verified-holtrace/commit/e9738ab6beac404e90be0a1f1e7bee4fe026b180).
Huge pages covered over 99.99% of anonymous RSS at 24 seconds in all
eight Fermat processes. The larger build was faster in two pairs and
slower in two. The median within-pair time ratio was 1.010. Other cores
were active, including the [small-memory tests](benchmark/self/small-memory.txt)
during part of the series. These measurements give no clear speed
advantage to either build. The 17.78 s self-check above and the
29.89 s Fermat median against C come from separate experiments.

With `build/fermat-sparse.50` from the [quickstart](README.md#try-it-yourself),
run the following on an available CPU. On faster machines choose an
earlier page sample, for example `SAMPLE_AT=8` instead of the default 24.

```sh
make checker build/measure self-check-deep
CPU=17 python3 benchmark/deep_fermat.py >build/deep-fermat.json
```

### Fusing the application handler

`CPU=16 make bench-fused` rotates the control and [three probes](benchmark/fused.S)
over the closed 128 MiB anchor prefix. For the larger runs prepare
`python3 benchmark/prefix.py 512 build/anchor-512.50` and run
`CPU=16 python3 benchmark/local-run.py --fused --long >build/fused-long.json`.
The [link check](benchmark/fused.py) holds the initializer, record reader,
embedded operand decoder, application type checker bytes, interner and
launcher constant across the experiment. Only the first 273 bytes of
the application handler can differ. The control image is the full
released image. Each passed prime.50 and the declaration tests.

| Application path | [128 MiB](benchmark/fused.json), median s | [512 MiB](benchmark/fused-long.json), median s |
|---|---:|---:|
| Original | 1.99771 | 8.36955 |
| Read context fields directly | 1.99344 | 8.18394 |
| Also inline the type check | 1.96793 | 8.16917 |
| Also call the three operand reads directly | 1.95693 | 8.13905 |

The last variant took 2.75% less time by ratio of medians on the
larger prefix. Its range (8.026–8.221 s) overlaps the control
(8.204–8.465 s). These are four rotations under load. The first two
probes remain prefix experiments.

`make fused-checker` builds the third variant with the standard
launcher. Its image matches the third probe byte for byte. The
[application proof](proof/fused.ml) uses the wrapper contract
`ht_wrap_term_goal ht_wrape_mc 101`. The incremental session
covered the three decoder calls, inlined type test, interning and
publication. The session used the earlier padding after the operand
reader. `make prove-fused` replays the full composition with the
four-byte reader occupying that space. The [instruction inventory](tests/forms-fused.md)
covers the resulting linked image. `CPU=16 make test-fused-checker`
compares against the released checker at the actual entry, including
the forced allocation failure and a prime.50 entry audit. The
[six-pair experiment](benchmark/matched.py), `CPU=17 make bench-fused-full`,
uses the original pruned file with the same page advice.
The full-file entry audit checked 3,915,837,298 bytes, 3,608 manifest
rows and 60 disjoint regions, including startup with deliberately
corrupted seeds. Repeat with `python3 tests/entry.py --compact --startup
--huge-pages build/checker-fused build/fermat-pruned.50`.

| File | SHA-256 |
|---|---|
| `build/checker-fused` | `f8fa03c9d54c3eda3eb34833565526e33e46f4d58924e0bc38b0f7efc5eed025` |
| `build/checker-fused.image` | `9694458574115110f84344dc471459ce122374d9fe0c488f3e79721b0bf3b11f` |
| `build/checker-fused.bin` | `0da7dec2498b598b297153001f479c08677e30f4bbfd2e64e3443fa06f33680b` |

On the [full original pruned file](benchmark/fused-full.json), all
twelve processes returned success with all 26 anchors on CPU 17. Both
used `--huge-pages`. Other cores were running a second series, proof
jobs and validation of rewritten files.

| Six alternating pairs | Wall median s | Range s | User median s | System median s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Released | 64.352 | 57.862–78.899 | 55.512 | 9.068 | 21,958,388 |
| Fused | 57.802 | 56.987–63.676 | 53.821 | 3.827 | 21,958,392 |

The fused version finished first in all six pairs. The median
within-pair ratio was 0.944 for wall time and 0.973 for user CPU time.
All 30 s samples showed at least 99.997% coverage. System time varied
from 3.79 to 22.57 s in the control, with up to 896,614 minor faults.
This makes the size of the elapsed-time gain uncertain. In the first
three pairs, with system time below 5.1 s for both programs, the
ratios were 0.960, 0.963 and 0.985. The [audit](benchmark/matched.py)
keeps all pairs. Run `python3 benchmark/matched.py --summary
benchmark/fused-full.json` to check order, proof identity, verdicts,
image digests, page samples and ratios against the recorded data.

#### Comparing the two x86 images without page advice

[Six alternating pairs](benchmark/fused-no-hints.json) used CPU 11
and the original warm pruned proof. Both programs returned success
with all 26 anchors, and all 30 s samples showed zero huge-page
coverage. Other cores were running a paired series, the reproduction
test and profiles during parts of the experiment.

| Program | Median s | Range s | User median s | System median s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| `verified-holtrace` | 71.406 | 69.646–76.916 | 57.884 | 13.192 | 21,136,696 |
| `checker-fused` | 71.534 | 70.286–73.216 | 57.593 | 13.516 | 21,136,696 |

The median fused-to-released ratio was 1.0109 for wall time and
1.0004 for user time. The fused image finished first in two of six
pairs. The earlier advantage with huge pages did not persist across
memory policies. Keep the released checker as the default. These
results also show why timings against C in different series cannot
establish which x86 build is faster.
Run `CPU=11 make bench-fused-no-hints` for a new comparison and
`make test-matched` to audit the recorded ones.

#### Fused application without page advice

[Five alternating pairs](benchmark/paired-fused-base.json) used the
original warm 3,915,837,298-byte pruned proof on CPU 11. Each fresh
process checked all 109,639,392 claims. The verified checker also
checked the FLT task and all 26 anchors. Neither program requested
huge pages. All [45 s samples](benchmark/PAGES.md#fused-application-against-unmodified-c)
had zero coverage.

| Program | Median s | Range s | User median s | System median s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C | 134.043 | 133.189–134.290 | 117.235 | 16.658 | 23,052,332 |
| `checker-fused` | 70.602 | 69.500–72.268 | 56.994 | 13.231 | 21,136,696 |

The median within-pair wall-time ratio was 0.5297 (0.5188–0.5391),
or 47.03% less elapsed time. Other cores were running separate
full-file comparisons. This series compares the fused image with
upstream C. The released checker ran on a different CPU in its
[own comparison](#combined-checker-without-page-advice).
Use `CPU=11 make bench-fused-base` and `make test-pages` to rerun
the experiment and check the archived report, respectively.

#### Clean fused proof

A fresh `git archive` of `9a538fd52154185d95a736da1f4479124d1873e5`
passed `make prove-fused` on CPU 10 in 44 min 40 s. This used the
pinned local dependencies and a new HOL Light process without DMTCP.
The log reported `HT_FUSED_ARGUMENTS`, `HT_TASK_MACHINE`,
`HT_TYPED_MACHINE`, `HT_START_TASK_MACHINE`, `HT_START_MACHINE`,
both library corollaries and `HT_START_MODEL_MACHINE` and
`HT_START_ARITH_MACHINE`. The driver completed the closure and axiom
checks and printed `TYPED_CHECKED`. The three artifacts in the
[application table](#fusing-the-application-handler) matched the
timed executable, checker image and core byte for byte. The linked
proof covers the same startup and interface as the released image,
with the same [caller obligations](SOUNDNESS.md#fermat-trust-boundary).

#### Clean regression run

A fresh `git archive` of `9d7d612` passed the following targets
with the pinned local dependencies. Both linked executables and
their corresponding `.image` and `.bin` files matched the benchmark
copies byte for byte. This run checks builds and behavior. The machine
proof is a separate HOL Light process.

```sh
CPU=16 make -j2 test test-pages test-checker test-checker-forms test-ingest \
  test-reduce test-align test-implicit test-shortening test-subsume \
  test-instances test-poly test-fused-checker
```

A second run from an anonymous public clone at
`f0887571bd9e794218918ef52993e683691a5386` reused the same pinned
local dependencies and inputs. It passed these targets and `make audit`.
This includes the compound-substitution controls and the test for an
altered restart file. The two linked checkers agreed on 2,083 cases,
including 53 acceptances, and both failed closed under injected
allocation failure. The two ELF files, their checker images and their
cores again matched the measured copies. This was a build and test
on the same host, separate from the clean HOL Light replays.

### Proof shortening and sharing

[Source attribution and producer experiments](benchmark/PRODUCER.md)
cover the surviving slots in all seven reductions. The
[file and rule counts](benchmark/fermat-files.tsv) identify one
large calculation in `FLT/cyclotomic_class.ml`. The separate
[regenerated prime proofs](benchmark/producer-prime.json) compare
two derived rules and reuse of a quantifier specialization, with
and without subsequent trace shortening.

This experiment uses three untrusted producers. Run `CPU=18 make test-shortening`
on the public fixtures after setup, or `CPU=17 make shorten-fermat` after
preparing pruned FLT. [The harness](benchmark/shortening.py) applies
the original pruner after each change and requires fresh acceptance
by the unmodified C verifier and the combined checker. Every Fermat
candidate has the original task data and all 26 anchors.

The [four-color report](https://github.com/JUrban/Micromath/blob/four-color/prover/four-color/paper/four-color-compression.tex#L371-L390)
motivates redirecting uses to an earlier proof before tracing dependencies
from the desired result. Its case generation and release of temporary
slots are separate optimizations. We also tested a generalization of
[Blanqui’s reflexivity simplification](https://easychair.org/publications/paper/mtFT/open#page=6).
For an ordinary inference whose claim has empty hypotheses and identical
wire slots on both sides of equality, [emit `R`](benchmark/shorten.cpp)
immediately before the claim. Any term declarations in between are
then available. This changed 670,680 instructions in pruned FLT,
623,135 of them applications of congruence.

A [diagnostic launcher](benchmark/archive.h) dumps type, named term
and projection IDs only after success, with `cmp` on the entire
linked image. [The analysis](benchmark/sequents.cpp) compares full
cells after hash lookup. It counts later occurrences after the first,
including repeats of a sequent with the same conclusion and the same set
of hypotheses. The projection cache supplies equality modulo alpha
conversion. All claim hypotheses are already distinct modulo alpha.
The original term and type names remain in the trace.

| [Original pruned FLT](benchmark/fermat-sequents.json) | Total | Distinct | Repeats |
|---|---:|---:|---:|
| Wire type declarations | 568,791 | 568,791 | 0 |
| Named term declarations | 212,606,319 | 212,606,319 | 0 |
| Terms modulo alpha | 212,606,319 | 209,593,468 | 3,012,851 |
| Sequents with ordered named hypotheses | 109,639,392 | 101,481,899 | 8,157,493 |
| Sequents with named hypothesis sets | 109,639,392 | 101,481,899 | 8,157,493 |
| Sequents modulo alpha with hypothesis sets | 109,639,392 | 100,813,983 | 8,825,409 |

The [redirector](benchmark/redirect.cpp) retains original proof slots
until pruning. It changes a reference only if the resulting operation
can preserve the exact named output. In particular, EQ_MP consumes
its second conclusion modulo alpha, and TRANS retains only the two
outer sides. A naive redirect of every alpha-equivalent sequent fails
the C claim check on prime.50. The x86 abstraction matcher also
[requires the exact named bodies](src/absmatch.S). No checker
condition was weakened for this test.

| [prime.50](benchmark/shortening-prime.json) | Claims | Terms | Bytes |
|---|---:|---:|---:|
| Original | 91,068 | 176,338 | 2,398,513 |
| Reflexivity | 90,323 | 175,316 | 2,383,536 |
| Sharing | 90,508 | 175,333 | 2,386,569 |
| Both | 89,763 | 174,311 | 2,371,588 |

### Rechecking shortened Fermat proofs

Each row went through the original pruner with `FERMAT_LAST_THEOREM`
as the root, then through Bernstein’s unmodified C verifier and the
[combined checker](#combined-checker). Both accepted every file.
All x86 runs used the original goal, three allowed axioms and 26
declaration requirements. The checker reads the whole proof from
the beginning. The annotations, shared representatives and optimization
code have no authority over the verdict.

| [Fermat proof](benchmark/shortening-fermat.json) | Claims | Terms | Bytes |
|---|---:|---:|---:|
| Original pruned | 109,639,392 | 212,606,319 | 3,915,837,298 |
| Reflexivity | 108,786,959 | 211,336,998 | 3,893,204,411 |
| Sharing | 99,836,283 | 209,803,143 | 3,638,637,062 |
| Both | 99,098,991 | 208,563,556 | 3,619,267,048 |

Redirecting 42,577,278 premise references allowed the pruner to drop
9,803,109 claims. Several uses can refer to the same claim. Pruning
can also discard premises used only in discarded proofs. After the
reflexivity pass 41,988,788 references changed. Together the passes
removed 10,540,401 claims (9.61%), 4,042,763 terms (1.90%) and
296,570,250 bytes (7.57%). The named term graph still accounts for
208.6 million slots, so a speedup cannot be read off the claim count.

The [archived measurements](benchmark/shortening-fermat.json) include
each hash and both verdicts. The combined result has SHA-256
`1bc2eeeb0c72dbbd1c7be11d0c24356da3a42ae89384b3d9b8376411e4ba26d5`.
To retain it for timing, start with `build/fermat-pruned.50` and no
`build/fermat-shortened.50`. Allow 25 GB of extra disk space.

```sh
CPU=17 KEEP=1 make shorten-fermat
cmp build/shortening-fermat.json benchmark/shortening-fermat.json
CPU=17 make bench-shortened
```

The [timing harness](benchmark/shortened-pairs.py) crosses both
programs with both inputs on one core, without explicit page hints.
Six orders put each treatment before each other treatment three times.
The timer covers a fresh checker process on a warm file, with production
and pruning outside the timed interval. The initial acceptance tests
overlapped other large jobs and used different memory policies. They
are excluded from the timing comparison.

### Reusing proofs with fewer assumptions

The [subsumption pass](benchmark/subsume.hpp) looks for an earlier
proof of the same named conclusion from a subset of a premise’s
assumptions. First it works backwards, marking assumptions required by
the goal, exports, instantiations and merges that wire equality alone
cannot explain. Then it looks at up to 24 earlier candidates per
premise, updates references and removes hypotheses no longer needed
by `E F V P Z`. Deduction can discharge a hypothesis even if an earlier
change has already removed it. The producer preserves the original
hypothesis order and makes no changes to declarations. A second
pruning pass follows the resulting dependency graph.

`CPU=18 make test-subsume` tests the [edge cases](tests/subsume.py)
and compares [prime.50](benchmark/subsume-prime.json) with saved
results. Pruning alone retains its 91,068 claims. The rewrite removed
1,049 hypothesis occurrences from 841 claims and redirected 557
references. Re-pruning reduced the proof to 89,029 claims, 173,790
terms and 2,348,594 bytes. Both C and the verified checker accepted
the rewritten file before and after pruning. The optimization is
untrusted and the checker uses ordinary HOLTrace 1.

On the [shortened FLT file](#rechecking-shortened-fermat-proofs) the
pass changed 750,890 claims, removing 1,445,418 hypothesis occurrences.
It redirected 451,860 references. Of those, 249,085 reused the same
assumption set and 202,775 used a strict subset. After re-pruning, C
and the released image both accepted the [new proof](benchmark/subsume-fermat.json).
The x86 check used the original goal, three allowed axioms and 26
declaration pins. This experiment measured reductions in the proof.
It did not isolate the effect of the strict subset cases on elapsed time.

| FLT, native format | Claims | Terms | File bytes |
|---|---:|---:|---:|
| Pruned input | 109,639,392 | 212,606,319 | 3,915,837,298 |
| Sharing and reflexivity | 99,098,991 | 208,563,556 | 3,619,267,048 |
| Then subsumption | 96,113,704 | 203,663,095 | 3,521,572,579 |
| Reduction from input | 12.34% | 4.21% | 10.07% |

The last step alone removed 2,985,287 claims and 4,900,461 term
declarations. To reproduce it from `build/fermat-shortened.50`,
run `CPU=13 KEEP=1 make subsume-fermat`. This writes
`build/subsume-fermat.json` and keeps the accepted file at
`build/fermat-subsumed.50` (must not already exist). Its SHA-256 is
`18006c80b39d100e4c84885c53d125fd4f59e577cb559a9d2acdc573a78b92b5`.
The producer and pruner run before checking. Neither supplies information
to the checker beyond the new proof bytes.

### Reusing instances of earlier theorems

The [instance search](benchmark/instances.hpp) replaces a proof of
a sequent by a single ordinary `S` when an earlier proof already
gives a suitable generalization. For example, an equality theorem
about a variable `x` can be specialized by simultaneously replacing
every occurrence of `x` with a term of the same type. The producer
tries only claims with at least one private premise. The upstream
pruner removes premises that cease to be needed.

A discrimination tree indexes earlier sequents in prefix order,
visiting the conclusion first. Variables stand for any subtree of
the corresponding type. A separate match checks repeated occurrences
across the entire sequent, including variables left unchanged.
The source pattern has no abstractions, so capture is impossible.
The replacement terms may contain abstractions. The search uses exact
wire IDs for names and types, preserves hypothesis order, and limits
the pattern to two hypotheses, 35 nodes and eight different variables.
The bounded index and search can miss opportunities. None of those
limits or heuristics enter the checker.

`CPU=18 make test-instances` runs [small controls](tests/instances.py)
and compares the [prime.50 result](benchmark/instances-prime.json)
with a fresh run. The new pass replaced 2,210 derivations on the
89,029-claim output of subsumption. Both independent checkers accepted
the rewritten proof before pruning and again after pruning to
82,818 claims, 163,645 terms and 2,211,449 bytes.

On the [FLT output of subsumption](benchmark/instances-fermat.json),
the pass indexed 485,360 patterns before reaching the limit of
4,194,304 nodes. Of 51,739,448 queries, 6,634,030 exhausted the search
budget and 2,275,922 produced replacements, with a total of 4,427,697
variable assignments. The unpruned rewrite grew by 35,453,250 bytes.
Pruning then cut 6,280,439 claims and 9,680,319 terms from the input
of this pass. The unmodified C checker and the released x86 checker
both accepted the resulting file. The x86 task still required the
exact FLT goal, the same axiom policy and all 26 anchors.

| Native proof | Claims | Terms | Bytes |
|---|---:|---:|---:|
| Original pruned FLT | 109,639,392 | 212,606,319 | 3,915,837,298 |
| Through subsumption | 96,113,704 | 203,663,095 | 3,521,572,579 |
| Then specialization | 89,833,265 | 193,982,776 | 3,374,586,528 |
| Total reduction | 18.06% | 8.76% | 13.82% |

Starting with `build/fermat-subsumed.50`, run
`CPU=14 KEEP=1 make instances-fermat`. This [producer](benchmark/instances.py)
retains `build/fermat-instances.50` only after rechecking. The destination
must be new. The SHA-256 is
`887e0c23a790ef68a2d9e660aa12a76323d9f52b88a1cc84f45f9faebd41353b`.
Production is a separate offline cost. In this run the matcher took
199.86 s and the upstream pruner took 211.21 s on core 14. Checking
requires only the new native file. `CPU=13 make bench-instances` runs
the balanced comparison against the original file on both checkers.
`CPU=17 make bench-instances-snapshot` runs five alternating pairs on
the new proof with huge-page advice for both programs.

### Matching closed subterms as literals

The optional `--closed` pass tracks an empty set, a singleton or an
unknown set of free variables for each term. It can therefore match
some closed applications and lambdas as literal wire IDs. A free
variable outside the lambda can change while a variable bound inside
stays fixed. The [controls](tests/instances.py) distinguish this case
from an abstraction whose body contains a free occurrence of the same
source variable. This pass also raises the index limit to 16,777,216
nodes and the search budget from 128 to 256 nodes per query. Counts
therefore measure the combined changes.

On [prime.50](benchmark/closed-prime.json) it changed 435 steps.
Re-pruning reduced the previous 82,818 claims to 82,147. Both checkers
accepted the file before and after pruning. `CPU=18 make test-instances`
repeats both searches and all controls.

On [FLT](benchmark/closed-fermat.json), this pass found 1,206,091
replacements with 2,238,939 variable assignments. After pruning it
removed another 2,992,886 claims and 5,511,630 term declarations.
Unmodified C and the released checker both accepted the new native
proof. The latter checked all 26 anchors and the same closed FLT goal.

| Compared with original pruned FLT | Claims | Terms | Bytes |
|---|---:|---:|---:|
| Original | 109,639,392 | 212,606,319 | 3,915,837,298 |
| After the closed pass and pruning | 86,840,379 | 188,471,146 | 3,282,827,695 |
| Reduction | 20.79% | 11.35% | 16.17% |

Starting with `build/fermat-instances.50`, run
`CPU=14 KEEP=1 make closed-fermat` to produce `build/fermat-closed.50`.
Its SHA-256 is
`7368b255f8b0975009ca8ae33d538de696281ab30536ac90ead1c9f0b8c961d7`.
This measurement concerns proof size. In particular, a substitution
can be more expensive to check than the inferences it replaces.

### Matching free occurrences under binders

`--lambda` extends the [untrusted matcher](benchmark/instances.hpp)
with an exact binder token. The free variables in its body can act
as typed wildcards. Bound occurrences must match literally. For
each occurrence, including a repeated one, the matcher checks that
none of the surrounding binders can capture a replacement. It skips
replacements with an unknown free-variable set under a binder.
The search also grows to 51 pattern tokens, 384 visits per query and
at most 33,554,432 index nodes.

On [prime.50](benchmark/lambda-prime.json), 437 of 810 replacements
traversed an open abstraction. C and the released checker accepted
both the rewritten file and its pruned version. The latter has
79,988 claims and 158,374 term slots. `CPU=18 make test-instances`
repeats all three specialization passes and [tests](tests/instances.py)
replacement under a binder, capture and disagreement between free
occurrences inside and outside the binder.

On [FLT](benchmark/lambda-fermat.json), the matcher replaced 629,406
inferences. Of these, 207,770 traversed open abstractions. As the
budgets also increased, the overall saving cannot be attributed
solely to matching under binders. The index filled and 4,073,268
queries exhausted their search budget. Both checkers accepted the
result after pruning, including all 26 anchors in the x86 run.

| Compared with original pruned FLT | Claims | Terms | Bytes |
|---|---:|---:|---:|
| Original | 109,639,392 | 212,606,319 | 3,915,837,298 |
| After the lambda pass and pruning | 85,265,785 | 185,181,071 | 3,226,691,876 |
| Reduction | 22.23% | 12.90% | 17.60% |

From `build/fermat-closed.50`, run `CPU=14 KEEP=1 make lambda-fermat`.
The SHA-256 of `build/fermat-lambda.50` is
`7fe1dc650a163b351f27d9143103d0c508f32e3800984cba2fe6660445f48c5d`.
The offline matcher and pruner took 515 s and 202 s on this run.
The size reduction gives no direct measure of checking time.

### Reusing type instances

A [separate pass](benchmark/poly.hpp) looks for earlier sequents
with the same names and tree structure. A fingerprint ignoring types
selects candidates. The pass then compares every constructor and
matches all the type annotations with one simultaneous substitution.
It checks whether each variable remains under the same binders.
Renaming needed to avoid capture costs a match opportunity. A
successful match can replace a derivation by an ordinary `T`
instruction. An incorrect suggestion would still need to pass the
normal checks.

`CPU=18 make test-poly` exercises [name and capture tests](tests/poly.py)
and [prime.50](benchmark/poly-prime.json). Of 66 candidates that
passed the initial filter, 56 matches gave replacements, including
seven with binders. Pruning reduced 91,068 claims to 90,970. Both
checkers accepted the rewritten and pruned files. This is a separate
experiment on the original prime file.

Starting from the 86,840,379-claim proof, the [FLT run](benchmark/poly-fermat.json)
made 330,928 replacements with 424,241 type assignments. Of those
replacements, 244,730 involved binders. After pruning, 86,107,231
claims, 187,066,328 terms and 517,785 types remain. The unmodified C
checker and the released x86 checker accepted, including all 26 anchors
on the latter. The C process was briefly suspended under memory
pressure. This was a correctness run. This variant and the lambda
pass start with the same input, so their savings cannot be added.
`CPU=12 KEEP=1 make poly-fermat` retains `build/fermat-poly.50`,
SHA-256 `8e18bc392978c4a9fe35dae2a64b79f0dc9aeffd895a32bfc5f334d455121027`.

### Matching atomic terms by type

`--atoms` uses the [same producer](benchmark/poly.hpp) with a different
index. A fingerprint retains the types of variables and constants,
but omits their names. The candidate check compares every constructor
and constant exactly. It can substitute a variable or a constant of
the same type for a free variable, keeping the binders themselves
literal. A single `S` must reproduce the complete sequent. The search
allows six terms per sequent, twelve bindings and 1,536 node visits
per candidate. It can reach large patterns that exceeded the 51-token
limit of the lambda search.

On [prime.50](benchmark/atoms-prime.json), this replaced 3,404 steps
including 1,320 with binders and 59 with at least one substitution
by a constant. Pruning reduced 91,068 claims to 84,806. Unmodified
C and the released checker accepted both the rewritten and pruned
files. `CPU=18 make test-poly test-instances` rechecks this experiment
and the identity, capture and conflicting-binding controls.

Applied to the [85,265,785-claim proof](benchmark/atoms-fermat.json),
the producer found 2,361,542 replacements with 4,699,400 assignments.
Of the replacements, 1,220,624 involved binders. Only 9,525
substituted any constant. The remaining replacements renamed free
variables or identified two or more of them. The producer took
75.04 s and pruning took about 197 s on CPU 12. C and the released
checker both accepted the new standalone proof, with the original
Fermat goal, axiom policy and 26 anchors in the x86 run.

| Compared with original pruned FLT | Claims | Terms | Bytes |
|---|---:|---:|---:|
| Original | 109,639,392 | 212,606,319 | 3,915,837,298 |
| After atomic substitution and pruning | 81,168,680 | 177,879,099 | 3,104,763,596 |
| Reduction | 25.97% | 16.33% | 20.71% |

Use `CPU=12 KEEP=1 make atoms-fermat` after `lambda-fermat`,
or `CPU=12 make reduce-fermat` to [run the chain](benchmark/REDUCTIONS.md)
from pruned FLT. The output `build/fermat-atoms.50` has SHA-256
`c0205c354584281ce77b70b2f1f6de724509e935bbcb2666cc0f2c9441d87afa`.

### Matching compound data terms

The optional `--data` variant gives all expressions of a given
non-Boolean, non-function type the same fingerprint. This permits
a free variable of that type to match a compound expression. An
explicit recursive check rejects proposed replacements containing
an enclosing binder. The [controls](tests/poly.py) include a variable
that would become captured inside a proposed application. The
filter is conservative even about occurrences shadowed by a nested
abstraction. The emitted proof still uses ordinary `S` instructions.

On the [original prime file](benchmark/data-prime.json), this changed
3,075 steps, including 452 with a compound substitution. Both checkers
accepted the result before and after pruning. The 84,994 claims left
are slightly more than the 84,806 from the atomic pass. The reason to
try this pass after the atomic one is that different matches can
survive the bound of twelve candidate proofs per bucket.

On [FLT](benchmark/data-fermat.json), the pass tried 260,634,477
candidates after the atomic pass. It replaced 457,750 inferences,
374,419 of which used at least one compound expression. Another
pruning pass eliminated 1,031,700 claims and 2,222,607 term slots.
Both programs accepted the resulting 80,136,980 claims from the
beginning. The released checker checked all 26 anchors and the same
closed goal. The new file is 3,072,656,638 bytes, 21.53% smaller
than the original pruned input. Claims fell by 26.91% and named term
declarations by 17.38%. These are size measurements. The additional
substitution work could offset the saved checks.

`CPU=12 THROUGH=data make reduce-fermat` reproduces all stages.
After `atoms-fermat` the last step can also be run separately as
`CPU=12 KEEP=1 make data-fermat`. The SHA-256 of `build/fermat-data.50` is
`80341f87762b645433a72ce0a623808f1060f3fe96fd008a42a1d4e262ce431b`.

### Reproving the 62 cyclotomic norm identities

[Reducing powers between multiplications](CHALLENGE.md#reproving-the-cyclotomic-norms)
saves 16,550,260 claims after compound substitution, counting the
new proofs and their dependencies. Both checkers accepted the
2,331,882,523-byte, **63,586,720-claim** file from the beginning.
The FLT statement, axiom policy, 26 required declarations and released
checker are unchanged. The [paired measurements](CHALLENGE.md#measurements)
include the original pruned proof as a control. In the first pair on
the new proof the release used 45.27 s and 13.23 GiB peak RSS against
87.29 s and 14.27 GiB for unmodified C, on CPU 17 without page advice.
Run `CPU=17 make challenge` after `make prune-fermat` to reproduce.

### Matched runs on shorter native proofs

Each [six-order comparison](benchmark/shortened-pairs.py) crosses
two inputs and two programs in 24 fresh processes on one core. Each
condition precedes each other condition three times. Each series has
its own control on the original pruned file. The times are medians
in seconds. The ratio is the median of the six within-group quotients
of rewritten time over original time. The 45 s samples show no
anonymous huge pages. Other series, proof jobs and producer experiments
ran on other cores, with partial overlap between these series.

| Rewrite and CPU | Program | Original | Rewritten | Ratio | Range of ratios |
|---|---|---:|---:|---:|---:|
| [Sharing plus reflexivity](benchmark/shortened-pairs.json), 17 | C | 136.419 | 128.420 | 0.950 | 0.930–0.993 |
| 99,098,991 claims | x86 | 73.564 | 73.677 | 1.014 | 0.988–1.027 |
| [Through subsumption](benchmark/subsumed-pairs.json), 13 | C | 137.421 | 125.686 | 0.914 | 0.902–0.924 |
| 96,113,704 claims | x86 | 73.567 | 67.390 | 0.925 | 0.879–0.952 |
| [First specialization](benchmark/instances-pairs.json), 13 | C | 137.560 | 121.897 | 0.882 | 0.831–0.903 |
| 89,833,265 claims | x86 | 73.289 | 65.774 | 0.900 | 0.880–0.912 |
| [Closed subterms](benchmark/closed-pairs.json), 13 | C | 135.918 | 116.831 | 0.858 | 0.790–0.895 |
| 86,840,379 claims | x86 | 72.423 | 63.185 | 0.868 | 0.860–0.892 |

The first rewrite saved 9.61% of the claims. It showed no clear
speedup in the x86 checker. The next three rewrites reduced
time in all six groups on both checkers. With 89,833,265 claims, the
x86 time fell about 10.0% and C time about 11.8% using within-group
ratios. The median x86/C ratio was 0.533 for the original file and
0.539 for the shorter one. With 86,840,379 claims, the x86 time fell
13.16% and C time fell 14.20%. The corresponding x86/C ratios
were 0.535 on the original proof and 0.536 on the rewrite.
To reproduce, retain the native files from
the earlier steps, then run `CPU=17 make bench-shortened` and
`CPU=13 make bench-subsumed bench-instances bench-closed`. All use unmodified C and
`build/verified-holtrace` without explicit page hints.

#### Projection cost after reordering

Two separate graph audits, `CPU=17 make profile-checker` and
`CPU=17 PROFILE_SHORT=1 make profile-checker`, show an effect of
term numbering. On the [original](benchmark/typed-combined-profile.json),
114,425,587 direct allocations skipped the projection table. On the
[first rewrite](benchmark/typed-combined-profile-shortened.json)
only 55,392,955 did so. The graph had 4,597,980 fewer projected
nodes, yet its projection dictionary grew by 54,434,652 entries to
214,955,900. The precache routine took 24.0% and 27.7% of the
instruction pointer samples respectively. The audit runs include
extra work and are excluded from the timing series.

The [marker bit](#which-mask-bit-to-reserve) is shared with any
variable whose one-based named node ID is 15 modulo 32. The shorter
trace changes which variables have those IDs. A hit can force a
dictionary probe even for a term with no binders. This mechanism
accounts for the entry count exactly. Its contribution to elapsed
time requires a separate controlled run.

#### Moving variable declarations off the marker

The [optional producer](benchmark/align.cpp) inserts one unused
variable declaration when a variable would have a one-based ID of
15 modulo 32. It rewrites term references, including type definition
witness predicates, and leaves theorem numbering unchanged. Its
prediction of ID placement assumes distinct named terms. The checker
still resolves every reference normally. `CPU=18 make test-align`
checks that the repacking control reproduces prime.50 byte for byte
and that pruning after either insertion policy recovers precisely
the same pruned certificate as pruning the input.

On the [86,840,379-claim file](benchmark/closed-fermat.json), repacking
alone reproduced the input SHA-256. [Inserting 8,720 unused variables](benchmark/align-fermat.json)
cost 117,266 bytes. C and the released checker both accepted it.
The [original profile](benchmark/typed-combined-profile-closed.json) and
[aligned profile](benchmark/typed-combined-profile-aligned.json) show
competing effects. The projection dictionary shrank from 142,781,408
entries to 138,171,243. Close visits rose from 331,355,304 to
339,907,869. The [opaque representation](proof/opaque_term.ml) also
treats nonprimitive constants as variables. Moving just the `d`
records does not prevent these constants from sharing the marker.

Run `CPU=11 KEEP=1 make align-fermat` after `closed-fermat`.
The profile commands are `CPU=11 PROFILE_PROOF=closed make profile-checker`
and `CPU=11 PROFILE_PROOF=aligned make profile-checker`.
These graph audits are separate from timing.

[Including all `c` records](benchmark/separate-fermat.json) as well
as `d` records inserts 18,400 unused declarations. The field
`variables` in this mode counts all 588,800 original `c` and `d`
records. It includes the two primitive forms even though those
need no variable bit. C and the released checker again accepted
all 86,840,379 claims. Reproduce this control with
`CPU=11 KEEP=1 make separate-fermat` after `closed-fermat`.
The [profile](benchmark/typed-combined-profile-separated.json) from
`CPU=11 PROFILE_PROOF=separated make profile-checker` recovers
all 113,781,486 original binder-free nodes on the direct path. Only
the new 18,400 variables miss that path among eligible nodes.
However, compacting other variables onto fewer bits also increased
the close workload. Relative to the pre-insertion proof, the
dictionary holds 11,191,701 fewer entries and close makes
25,328,524 more visits.

| Placement | Projection dictionary | Direct allocations | Close visits |
|---|---:|---:|---:|
| Original | 142,781,408 | 102,571,385 | 331,355,304 |
| Move `d` | 138,171,243 | 107,190,270 | 339,907,869 |
| Move `c` and `d` | 131,589,707 | 113,781,486 | 356,683,828 |

[Six alternating pairs](benchmark/separated-pairs.json) compared the
last row against the first on CPU 17. Both ran the released checker
with huge-page advice. The medians were 52.582 s after the change
and 50.159 s before it. The median within-pair wall-time ratio was
1.043, with system time as high as 18.72 s after the change. The
median user-time ratio was 1.010. Five of six pairs were slower
on both measures. The smaller projection dictionary alone gives
no evidence of a speedup. Run `CPU=17 make bench-separated` and
`python3 benchmark/matched.py --summary benchmark/separated-pairs.json`.
Other correctness tests and paired timings ran on other cores.

#### Separating constant and variable masks

The `--partition` variant assigns all `c` records to one-based IDs
divisible by four. This reserves eight bits for constants. The
original `d` records avoid those eight bits and the lambda marker.
Padding costs up to three unused variables at any site. Once 32
types are available, up to 32 padding variables share a name with
distinct types. On [prime.50](benchmark/partition-prime.json)
this policy inserts 1,085 variables. `CPU=18 make test-align`
checks that both programs accept the proof and that pruning it
recovers the same bytes as pruning the original.

On the [86,840,379-claim proof](benchmark/partition-fermat.json), this
inserted 549,841 unused variables at 302,624 sites and increased
the size by 7,665,240 bytes. Both programs accepted. Reproduce with
`CPU=11 KEEP=1 make partition-fermat` after `closed-fermat`.

The [partitioned profile](benchmark/typed-combined-profile-partitioned.json)
from `CPU=11 PROFILE_PROOF=partitioned make profile-checker` recorded
258,430,130 close visits, down 72,925,174 (22.01%) from the original.
The projection dictionary also held 11,172,134 fewer entries. All
113,781,486 original binder-free terms still avoided it. Of 549,841
padding variables, 511,874 went through direct allocation. The time
effect depends on whether the savings cover the extra declarations
and address changes.

| Same theorem sequence | Projection dictionary | Direct allocations | Close visits |
|---|---:|---:|---:|
| Original | 142,781,408 | 102,571,385 | 331,355,304 |
| Marker reserved | 131,589,707 | 113,781,486 | 356,683,828 |
| Eight bits for constants | 131,609,274 | 114,293,360 | 258,430,130 |

[Six alternating pairs](benchmark/partitioned-pairs.json) compared the
last row with the first on CPU 17. All runs used the released checker
with huge-page advice. Other cores were running a second series,
a proof job and validation of new certificates.

| Same checker | Wall median s | Range s | User median s | System median s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Original | 52.285 | 48.759–64.318 | 47.342 | 4.743 | 19,458,040 |
| Partitioned | 48.513 | 48.063–49.872 | 45.088 | 3.367 | 19,517,304 |

The partitioned proof was faster in every pair on both measures.
The median ratios were 0.925 for elapsed and 0.963 for user CPU time.
Only the control showed long system times (up to 16.92 s) and uneven
30 s coverage (95.44%–99.997%). The layout therefore looks promising,
but the elapsed-time gain includes an allocation effect. Use
`CPU=17 make bench-partitioned` and `python3 benchmark/matched.py
--summary benchmark/partitioned-pairs.json`. The file is larger and
must be used as produced. Pruning can remove the padding.

The [same placement after atomic substitution](benchmark/partition-atoms-fermat.json)
uses 548,504 padding variables at 301,444 sites. The control repacked
`fermat-atoms.50` byte for byte. Both programs checked the resulting
81,168,680 claims, including all 26 anchors in the x86 run. Run
`CPU=14 KEEP=1 make partition-atoms-fermat` after `make reduce-fermat`.
The SHA-256 of `build/fermat-atoms-partitioned.50` is
`82b282e87619c144e6bfd48575be44f1a65fd8e2059298a02983d75f10e0301d`.

#### Partitioned atomic proof

[Six alternating pairs](benchmark/partition-atoms-pairs.json) used
`build/checker-fused --huge-pages` on CPU 17. The two proofs contain
the same 81,168,680 claims. The partitioned version adds unused declarations and changes term
references, increasing file size by 8,586,137 bytes. All twelve runs
accepted the exact FLT task and 26 anchors.

| Proof | Median s | Range s | User median s | System median s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Atomic | 48.757 | 46.090–52.905 | 45.394 | 3.189 | 18,634,996 |
| Partitioned atomic | 44.681 | 44.517–46.529 | 41.415 | 3.174 | 18,555,900 |

The partitioned proof won every pair on both elapsed and user CPU
time. Median paired savings were 6.88% and 7.42% respectively. All
30 s samples showed at least 99.997% huge-page coverage. One control
took 7.29 s in the kernel. Other cores were running separate
comparisons. The times include startup, input and exit and exclude
offline proof production. This comparison varies only the input to
the verified checker.

Run `CPU=17 make bench-partition-atoms` and use
`python3 benchmark/matched.py --summary benchmark/partition-atoms-pairs.json`
to audit the published pairs.

The [resumable producer](benchmark/reduce.py) also supports
`CPU=14 THROUGH=atoms-partitioned make reduce-fermat`. It checks
the digest of the starting file and repacks the unchanged control
byte for byte. It checks both the term-placement counts and the
resulting file. In the [small control](benchmark/partition-atoms-prime.json)
the ordinary pruner recovers exactly the same pruned file from the
original and padded versions after atomic substitution.

An anonymous GitHub clone at `9812c6b` with the pinned local tools
and a copy of `fermat-atoms.50` passed the regression targets from
the [clean run](#clean-regression-run) plus `make test-matched`.
Both ELFs, cores and startup images matched their timed copies.
Producing the partitioned file with the command above gave the same
C counts, the expected x86 verdict and a byte-for-byte match with
the timed file. Running the command again exercised the restart
path, including both independent checks. The output again matched
byte for byte. The clone's fused checker also accepted the file.

#### Why term placement helps

Two diagnostic runs used a [sampling launcher](benchmark/typed-sample.h)
and compared all 26,621 bytes of its checker section with the
proved fused image. Both checked the full FLT task. The first
three columns below are counts from the stores after success.
The last column is the percentage of recorded instruction samples
inside either version of the interner. Timing these runs would
include sampling and a scan of all buckets after return.

| Proof | Direct allocations | Projection dictionary entries | Close visits | Interner samples |
|---|---:|---:|---:|---:|
| [Atomic](benchmark/typed-fused-profile-atoms.json) | 40,587,139 | 192,043,121 | 327,441,828 | 29.09% |
| [Partitioned](benchmark/typed-fused-profile-atoms-partitioned.json) | 108,154,401 | 125,024,363 | 231,536,780 | 22.53% |

The partition frees bit 15 from conflicts with real variable and
constant IDs. This lets the checker allocate more projections directly
for terms without binders. It also removes false matches between
variables and constants when closing a binder. Although the file grew
slightly, the dictionary held 67,018,758 fewer entries (34.90%) and
the checker made 95,905,048 fewer close visits (29.29%). The
[paired timings](#partitioned-atomic-proof) measure the combined
effect. The profiles cannot attribute a separate speedup to each
change.

```sh
CPU=12 PROFILE_PROOF=atoms make profile-fused
CPU=12 PROFILE_PROOF=atoms-partitioned make profile-fused
python3 benchmark/matched.py --profiles build
```

#### Same partitioned proof against C

[Five alternating pairs](benchmark/paired-fused-partition.json)
on CPU 17 used the same warm 3,113,349,733-byte file for both
programs. The C control used the [modified allocation policy](benchmark/reference-thp.py)
and both programs requested transparent huge pages. The timings
include startup, input and exit and exclude offline production.

| Program | Median s | Range s | User median s | System median s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Modified C, reserved snapshot | 100.349 | 97.252–115.894 | 95.072 | 4.324 | 19,766,096 |
| `checker-fused --huge-pages` | 45.917 | 45.151–59.004 | 42.674 | 3.167 | 18,555,896 |

All ten processes accepted the 81,168,680 claims. The verified checker
enforced all 26 anchors and the intended FLT goal. The five wall-time
ratios ranged from 0.401 to 0.588 with median 0.462. At 30 s
[anonymous huge-page coverage](benchmark/PAGES.md#fused-application-with-term-placement-against-the-reserved-c-snapshot)
was 99.601%–99.619% for C and 99.620%–99.997% for x86. Coverage
at one instant does not determine the cost of faults over the full
run. The slowest C and x86 samples spent 19.23 s and 15.80 s in
the kernel respectively. We retained both runs. Other cores were
checking proofs, regenerating the input and profiling the control
layout during parts of the series. Use `CPU=17 make bench-fused-partition`
after the [placement step](REPRODUCE.md#reproduce-a-shorter-native-proof).
Compare with the [original proof and unmodified C](#fused-application-without-page-advice)
only within that separate series.

#### Specialization with huge-page advice

[Five alternating pairs](benchmark/paired-instances-snapshot.json)
on the 89,833,265-claim proof gave 51.332 s median for the released
checker and 105.908 s for the modified, preallocated C control.
The median within-pair ratio was 0.485. All runs used CPU 17 and
requested huge pages. Other measurements, including a second full-file
series, were running on other cores. The fifth checker run took
97.956 s wall time versus 55.338 s of process CPU time. Its 30 s
sample saw only 228 KiB of anonymous memory. That run remains in
the results. The first four checker samples showed over 99.99%
coverage, and all C samples showed at least 99.59%. Use
`python3 benchmark/page_report.py benchmark/paired-instances-snapshot.json`
to audit the page samples and timing summary.

On the [86,840,379-claim proof](benchmark/paired-closed-snapshot.json)
the same two programs took 50.667 s and 103.647 s median, respectively.
The five within-pair ratios ranged from 0.446 to 0.502 with median
0.487. Peak RSS was 19,458,040 KiB for x86 and 20,107,540 KiB for C.
Each 30 s sample showed at least 99.99% and 99.56% coverage respectively.
These comparisons time checking an existing file, excluding offline
production. The two shorter files and the original were timed in
separate series, so a comparison across files is unpaired. Reproduce
with `CPU=17 make bench-instances-snapshot bench-closed-snapshot`,
then `make test-pages` to audit the [archived samples](benchmark/PAGES.md).

#### Fused application on the atomic proof

[Five alternating pairs](benchmark/paired-fused-atoms.json) on CPU 17
used the [cleanly proved fused image](#clean-fused-proof) and the
preallocated C control, both with huge-page advice. Each process
started from the beginning of the same warm 3,104,763,596-byte
certificate. All runs accepted the 81,168,680 claims. The verified
checker also enforced the task and all 26 anchors.

| Program | Median s | Range s | User median s | System median s | Peak KiB |
|---|---:|---:|---:|---:|---:|
| Modified C, reserved snapshot | 100.875 | 97.386–115.109 | 93.422 | 7.447 | 19,759,620 |
| `checker-fused --huge-pages` | 49.070 | 49.028–49.456 | 45.839 | 3.214 | 18,634,992 |

The within-pair wall-time ratio had median 0.486 and range
0.428–0.507. [Coverage at 30 s](benchmark/PAGES.md) was 99.997%
in every x86 run. C reached 91.35% in its first run and 99.57%
in the other four. Other cores ran full-file comparisons and
correctness tests. Offline proof production is excluded.
Run `CPU=17 make bench-fused-atoms` after `make reduce-fermat`.
The smaller [compound proof](#matching-compound-data-terms)
is a different input.

### Congruence and beta chains

An internal edge connects two instructions in the selected family if
the earlier theorem has exactly one use in the file. Witness and
export uses count too. The resulting components can branch towards
their premises. The chain column counts all nodes in components of
at least two steps. The edge count is how many intermediate claims
could be private if each whole component could use one final claim.
A checker would still have to justify each component. Rows overlap.

| Family on pruned FLT | All claims | In chains | Internal edges | Largest component |
|---|---:|---:|---:|---:|
| `E` application congruence | 26,163,906 | 18,206,946 | 11,544,403 | 7,688 |
| `EF` including abstraction | 29,022,070 | 21,542,272 | 14,879,566 | 7,688 |
| `V` transitivity | 10,881,737 | 2,492,206 | 1,373,638 | 460 |
| `Bs` beta and its direct term instances | 3,582,842 | 1,111,782 | 555,891 | 2 |
| `EFVBs` | 43,486,649 | 39,833,790 | 36,032,248 | 227,594 |
| `EFVBsP` including EQ_MP | 67,994,786 | 63,773,279 | 57,449,015 | 428,774 |

Here `s` denotes just those `S` steps that instantiate a `B` directly.
The largest components make an unbounded recursive decoder a poor fit.
This is a measurement of proof structure. No time extrapolation or
new machine rule follows from the edge counts.

### What is private to intermediate claims

The [reachability pass](benchmark/footprint.hpp) keeps every explicit
inference operand and every sequent outside the selected internal
edges. It walks the term graph in reverse declaration order, propagating
the requirement to keep a term to both of its children. The table
counts terms reachable only from the omitted sequents. Neither input
had unused term declarations. The largest family is a measurement
only, including substitutions for which the new reader requires claims.

| Family | [Pruned claims](benchmark/fermat-pruned-footprint.json) | Private terms | [Shortened claims](benchmark/fermat-shortened-footprint.json) | Private terms |
|---|---:|---:|---:|---:|
| `EF` | 14,879,566 | 25,211,709 | 13,350,263 | 24,212,082 |
| `Bs` | 555,891 | 992,939 | 488,416 | 976,139 |
| `EFVBs` | 36,032,248 | 55,377,260 | 33,154,937 | 54,065,944 |
| `EFVBPZUR` | 70,052,013 | 75,766,008 | 63,674,763 | 73,844,420 |
| All ten ordinary rules | 98,654,214 | 155,975,697 | 89,397,352 | 152,380,727 |

Run `build/sequents build/fermat-pruned.50 --footprint` and repeat for
`build/fermat-shortened.50`. The [small regression](tests/footprint.py)
checks exported and multiply referenced premises, explicit inputs,
sharing with the final goal and unreferenced terms.

### Implicit claims experiment

The separate [reference reader](proof/implicit.ml) uses the header
`HOLTrace 1 implicit-1`. Prefixing any of `EFVBPZUR` with `I` evaluates
the rule immediately and stores the computed sequent. The next theorem
index advances exactly once. Substitutions, definitions, subset updates
and postulates still require the usual checks. An implicit line cannot
overwrite a pending ordinary inference. The use-count test belongs to
the producer. The checker must validate arbitrary placements of `I`.

`HT_IMPLICIT_CHECK_SOUND` proved
derivability in the checked theory, `HT_IMPLICIT_FERMAT` fixed the
original goal, axioms and 26 declarations, and `HT_IMPLICIT_ARITH`
carried the same universe premise as the standard arithmetic result.
[Kernel reductions](proof/implicit_examples.ml) checked a two-rule
example and twelve rejections. A clean `make semantic` replay at
`80c33b3` reached `SEMANTIC_CHECKED`. This reader has no machine proof.
`build/verified-holtrace` continues to require the native header.

`make test-implicit` builds a [modified C experiment](benchmark/implicit-c.py)
in a separate directory and tests both encodings on prime.50. It
keeps constructed terms and types after each implicit inference. Like
the original C program, it does not enforce the independent FLT task.
The [untrusted producer](benchmark/implicit.hpp) leaves all theorem
slots in order and renumbers retained terms. Running

```sh
build/sequents build/fermat-shortened.50 --implicit EFVBPZUR build/implicit-shortened.50
```

produced 2,396,474,654 bytes (269,797,146 lines), SHA-256
`b8ddb25cd7514c71f66f9927cb378facf707bf7ea10b49cb5353502b738ff090`.
This size alone establishes neither acceptance nor a speedup.

### Releasing private proof blocks

The [scheduler](benchmark/blocks.cpp) emits each tree of private
inferences just before the rule consuming it. It rewrites theorem
indices and postpones fixed-arity consumers until their term
declarations are available. The [second C reader](benchmark/implicit-block.h)
restores the term, type, string and hypothesis arenas after checking
the explicit result. It rejects retired theorem references and refuses
interleaved declarations in a block. Both programs are experiments.
`make test-implicit` tests the two readers, including stale references
after another allocation, against small examples.

```sh
# Start from the implicit file above.
make build/blocks reference-implicit
taskset -c 11 build/blocks build/implicit-shortened.50 >build/blocks-shortened.50
sha256sum build/blocks-shortened.50
taskset -c 11 /usr/bin/time -v build/reference-blocks/holtrace-verify <build/blocks-shortened.50
```

The scheduled version has 2,449,385,249 bytes and digest
`2a5a5384c9d4c6f7eae77accd9ab01623792c9d639a24e9eedb970896c008510`.
The modified C reader completed 269,797,146 lines, 554,788 types,
134,719,136 explicit terms, 99,098,992 inferences, 99,098,991 theorems
and 25 subset types. It reconstructed 63,674,763 claims. The largest
group had 432,840 internal steps. This experiment checked rule
applications on a file derived from the accepted native proof. The
modified C program does not enforce the independent statement and
is outside the x86 theorem.

| Single runs under load | CPU | Wall s | User s | System s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C on shortened native proof | 17 | 127.56 | 111.20 | 16.35 | 22,399,148 |
| Modified C on grouped implicit proof | 11 | 128.95 | 118.14 | 10.79 | 14,475,820 |

These are different files on different cores, unsuitable for a speed
comparison. On the [128 MiB anchor prefix](#bucket-locality-experiment),
the unmodified reader peaked at 931,884 KiB. Keeping all reconstructed
terms raised that to 1,514,284 KiB. Releasing blocks brought it down
to 611,116 KiB. The smaller input alone did not save memory.

### Logical retirement of theorems

[HT_SPARSE_REFINES](proof/retire.ml) quantifies over all input bytes,
a retention decision for every slot after every record and arbitrary
replacement contents. On success the [implicit reader](proof/implicit.ml)
that retains the full archive returns exactly the same history, hypotheses
and conclusion. Retired slots count towards distances and can never
become live again. The reader checks availability when it actually
uses an operand, including a pending rule at `t`, a witness at `A`
and the final goal. A bad hint can cost acceptance. An export label
does not read a theorem in this single-file semantics.

`HT_SPARSE_SOUND` gives derivability. `HT_SPARSE_FERMAT` and
`HT_SPARSE_ARITH` retain the usual statement and arithmetic assumptions.
[Kernel reductions](proof/retire_examples.ml) exercise stale references
even when the replacement theorem matches, alongside accepted controls.
A fresh `make semantic` at `b47cdd0` passed all reductions,
interface closure and axiom checks with `SEMANTIC_CHECKED`.
This is a proof about logical theorem slots. The physical storage,
term and type lifetimes and C rollback above still require refinement.
The shipped checker uses the original header and stores all claims.

### Reusing theorem storage

[HT_BANK_REFINES](proof/reuse.ml) proves the same refinement for an
archive with a fixed number of reusable slots. The placement function
is arbitrary. It maps each absolute theorem number to a slot. The
reader rejects an out-of-range placement and writes the new theorem
and its absolute number there. A reference at distance `i` after
`n` claims must have `i < n`. The slot for `n − 1 − i` must still
name that exact owner, even if a different owner proved the same
sequent. A slot can be reused as soon as its last needed read
finishes, including for the result of that very instruction.

The list `ht_bank` describes the view presented to the previous
reader. Several entries can refer to the same physical payload.
`HT_OWNER_NEXT` proves that no overwrite can restore a stale
reference. `HT_BANK_PUSH` proves agreement at all surviving indices.
`HT_BANK_FOLD` applies the checks at the point of use, including
the witness for a type definition. The refinement quantifies over
every input, capacity, placement and initial store. `HT_BANK_SOUND`,
`HT_BANK_FERMAT` and `HT_BANK_ARITH` give the usual consequences.

[Kernel tests](proof/reuse_examples.ml) include a two-slot wrap,
a one-slot read followed by overwrite, a zero capacity, out-of-range
placement, stale ordinary and implicit operands, both substitutions
and a stale subset witness. A fresh `make semantic` at `c47d4b9`
passed the proof, reductions, closure and axiom checks with
`SEMANTIC_CHECKED`. This is a functional store model using
unbounded logical numbers. Implementing its indices, payloads and
bounds in x86 and reclaiming term nodes are separate work.

### Experimental filtered interner

`make typed-filter` builds `build/typed-filter` in the wide configuration.
[The generator](scripts/filter.py) retains the hash and bucket address
calculation at all 18 sites and replaces their remaining 55 bytes with
a jump and padding. It checks every displacement, the unchanged bytes
and the 76-byte shared [routine](src/filter.S). The bucket packs a
32-bit chain head and a bitmap of the low five bits of all keys in its
chain. The launcher seeds both bits for Bool and the private Ind leaf.
A clear bit skips the chain on insertion. A set bit still requires exact
64-bit comparisons. The launcher keeps the capacity below 2^31.

`make test-filter` exercises full tables, deep chains, false positives
and repeated keys. The isolated build also runs the typed regression
suite, including prime.50 and the 26-declaration prefix when their files
are available. A fresh build reproduced the binary with SHA-256
`fcc16090c57b1596cdea73d8483eed38cfa9fb5da73ae914a80c9341263d1ac7`
and the 26,057-byte checker section
`cdd2a459c34aa40c7da5885d7f7fda8dcbbe108c20c754647976424179793f0e`.
This experiment has no machine proof. Run `CPU=17 make bench-filter`
to alternate it with C on the same core for five pairs.

### Paired runs of the original wide checker

[Five pairs](benchmark/paired-wide.json) on CPU 17 compare the original
25,981-byte section with C. We suspended the long HOL Light jobs during
the experiment. Short interactive proof steps and edits continued on
other cores. The file was warm. C ran first in pairs 1, 3 and 5. Each
timing includes launch, input and teardown. Only the x86 run checks the
supplied goal, axiom policy and required declarations.

| Program | Median | Range | Peak RSS |
|---|---:|---:|---:|
| C reference | 127.341 s | 126.609–128.728 s | 23,052,332 KiB |
| Original wide x86 | 137.329 s | 136.364–138.078 s | 22,097,236 KiB |

C finished first in all five pairs. The wide checker took 7.84%
longer by ratio of medians. Use this estimate in place of the earlier
15.3% comparison across separate runs. Use each build's own paired C
baseline when comparing with the filter experiment below. To reproduce,
run `CPU=17 make bench-paired-wide` after preparing the pruned file and
the reference checker.

### Paired runs with the absence filter

[Five pairs](benchmark/paired-filter.json) ran on CPU 17. Each process
started from scratch with the same warm file. C went first in pairs 1,
3 and 5. The other cores were running HOL proofs. C read from stdin
and the x86 launcher mapped the input. Both times include launch, input
access and teardown. Only the x86 run checks the supplied axiom policy,
26 required declarations and final goal.

| Program | Median | Range | Peak RSS |
|---|---:|---:|---:|
| C reference | 137.416 s | 136.619–137.739 s | 23,052,332 KiB |
| Experimental filtered x86 | 125.299 s | 125.169–127.092 s | 22,097,236 KiB |

The filtered binary accepted every run and finished first in all five
pairs. Its median elapsed time was 8.82% lower. This is the first
full-file comparison in which the experimental checker beats C.
The [machine theorem](proof/typed_assembly.ml) covers the original wide
section under its concrete layout and initialization requirements.

### All six orders on one core

[The three-way run](benchmark/triples.json) compares C, the original
wide checker and the filtered checker on the same warm 3,915,837,298-byte
pruned FLT file. On CPU 17 each ran once per group in a fresh process.
The [six orders](benchmark/triples.py) put each program first, second and
third twice each. Long HOL Light jobs were paused for the entire series.
Short interactive proof steps and edits continued on other cores.
Wall time includes starting the checker, reading or mapping the input,
checking and exiting. C reads stdin. Both x86 builds additionally check
the axiom policy, 26 declarations and exact goal. All 18 processes
accepted. The raw data include the input and binary hashes and verdicts.

| Program | Median | Range | Peak RSS |
|---|---:|---:|---:|
| C reference | 127.227 s | 126.277–129.222 s | 23,052,332 KiB |
| Original wide x86 | 136.700 s | 136.172–140.015 s | 22,097,236 KiB |
| Experimental filtered x86 | 110.457 s | 109.731–110.832 s | 22,097,236 KiB |

Compute the wall-time ratio within each group, then take the median
of those six ratios. This avoids combining C baselines from sessions
with different host loads.

| Time ratio | Median | Range |
|---|---:|---:|
| Wide / C | 1.0759 | 1.0538–1.1068 |
| Filtered / C | 0.8682 | 0.8555–0.8761 |
| Filtered / wide | 0.8069 | 0.7916–0.8119 |

Filtered finished first in all six groups, using 13.18% less time than
C and 19.31% less than wide by these ratios. Wide took 7.59% longer
than C. These measurements apply to the pinned builds and warm-file
conditions here. The call theorem covers every handler of the original
wide section. The 26,057-byte filtered version still needs verification.

After preparing the pruned file and reference checker, use
`CPU=17 make bench-triples` on a similarly quiet host. The target writes
`build/triples.json` and takes no action on other processes.

### Compact and wide checkers with page advice

[All six orders](benchmark/thp-triples.json) used the same warm file and
CPU 17. Only the two x86 launchers requested transparent huge pages.
The 18 fresh processes all accepted. A clean HOL Light replay and
other proof work ran on separate cores. Each row gives the median of
six times, their range, median user and system times, maximum RSS and
the observed range of `AnonHugePages / Anonymous` at about 65 seconds.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| Unmodified C | 132.765 | 131.972–134.900 | 116.980 | 15.621 | 23,052,332 | 0% |
| `typed-wide-thp` | 107.644 | 107.018–108.509 | 103.704 | 3.808 | 22,120,220 | 99.9976–99.9977% |
| `typed-compact-thp` | 91.851 | 90.793–92.325 | 87.973 | 3.818 | 22,064,924 | 99.9978–99.9979% |

The compact checker took **14.93% less time than wide** by the median
of six within-group ratios (0.8507). Both checker sections passed
[clean call proofs](#generalized-call-replay). The compact and wide
ratios to C were 0.6888 and 0.8093. Those latter comparisons combine
checker and allocation differences. This compact build starts at
`ht_inference`. The linked starter has its own measurements below.

Run `CPU=17 make bench-thp` and then
`python3 benchmark/page_report.py build/thp-triples.json`. The
[report script](benchmark/page_report.py) checks order coverage, ratios,
medians and sample bounds before printing every process's two page
counts and the summary. It also reads the committed raw JSON.

### Measuring actual page coverage

`CPU=17 make bench-all-hints` compares the linked starter with the C
build using page advice and a [second allocation control](benchmark/reserve.h).
It runs each of the six orders once. The second C build keeps the
upstream access checks, growth schedule and clearing of each newly
allocated range. At 16 MiB it moves a vector once into a 32 GiB sparse
anonymous reservation with `MADV_HUGEPAGE`. Subsequent growth within
the reservation keeps that mapping, with a hard abort beyond it.
The control needs a large virtual address space. It uses no proof
contents or precomputed allocation sizes. The unmodified upstream
sources and executable are kept separately.

[All 18 runs](benchmark/all-hints.json) on CPU 17 accepted. Each group
used a different order. The [per-process table](benchmark/PAGES.md#c-vector-allocation-controls)
gives the two page counts and elapsed sample time for each run.
The main batch of proof replays was held until this test finished.
One earlier replay overlapped the start and short incremental proof
jobs ran on other cores.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| C, advice on large vector allocations | 119.223 | 118.480–121.215 | 110.811 | 8.469 | 23,052,616 | 20.03–27.66% |
| C, vectors reserved | 115.540 | 114.967–117.485 | 108.503 | 6.924 | 23,076,176 | 72.04% |
| `typed-start` | 86.963 | 86.331–87.400 | 83.007 | 3.796 | 22,064,916 | 99.9979% |

Reserving C vectors reduced wall time by 3.13% using the median
of the six within-group ratios. The corresponding ratios for
`typed-start` were 0.7260 against C with advice and 0.7517 against C
with reserved vectors. Allocation policy and actual coverage still
differed. All six reserved-vector samples had 4,333,932 KiB of ordinary
anonymous memory, close to the size of C’s private input snapshot.

For new page-advice series the [timing wrapper](benchmark/run.py)
samples `Anonymous` and `AnonHugePages` from the checker child's
`smaps_rollup` around 65 seconds after launch. The parent and child
share the same CPU. The measurement includes the read. The snapshot
is neither a peak nor an average over the run.

Upstream C includes debug paths. To allow for different checkout
locations the harness compares `objcopy -O binary --remove-section=.note.gnu.build-id`
images against the four expected C builds. It records both this
fingerprint and the SHA-256 of the entire ELF used for timing.

The C checker separately takes a private snapshot of the input in
`in.c`. On this file, allocating the initial length and then leaving
space for a final read grows the snapshot to 4,405,316,961 bytes.
C clears all the spare bytes at EOF. Vector-only changes leave this
allocation untouched. The [snapshot control](benchmark/reference-thp.py)
adds the same reservation to the snapshot itself. It preserves the
file-size check, read loop, growth arithmetic and zero fill. Use
`CPU=17 make bench-snapshot` for five alternating pairs with the
linked starter. The [no-advice comparison](Makefile) uses
`CPU=17 make bench-base` for unmodified C and `typed-start-base`.
The measured build reused the entire `.ht_start` image with a `calloc` launcher.
Use `python3 benchmark/page_report.py` with the respective JSON
paths to inspect all sampled coverage fractions.

### No page advice in either program

[Five alternating pairs](benchmark/paired-base.json) on CPU 17 used
the upstream `holtrace-20261122/holtrace-verify` and `typed-start-base`.
The latter used the same `calloc` launcher path as the ordinary
compact build with the startup routine linked in. `cmp` verified that
the entire 26,621-byte `.ht_start` image is identical to `typed-start`.
Its SHA-256 is `c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc`.
The launcher changes the ELF hash to
`26fec9258f16c191d28955426cb3d2c8dac567b39958c61cfc435685c7ce06b4`.

[All ten samples](benchmark/PAGES.md#neither-program-requests-huge-pages)
at 65 s had zero anonymous huge pages. Every run accepted the full
pruned FLT file. The x86 checker finished first in all five pairs.
The median within-pair wall-time ratio was 0.9302 (range 0.8961–0.9360),
or 6.98% less time. Proof jobs on other cores overlapped this series.

| Program | Median s | Range s | User s | System s | Peak RSS KiB |
|---|---:|---:|---:|---:|---:|
| Unmodified C | 139.241 | 136.334–144.334 | 123.090 | 16.061 | 23,052,332 |
| `typed-start-base` | 129.222 | 127.612–129.728 | 114.720 | 14.227 | 22,041,684 |

The [0.7174 result](#page-advice-for-both-programs) used modified C,
a different launcher and unequal sampled coverage. The older 0.8682
ratio in the [six-order study](#all-six-orders-on-one-core) used the
experimental 26,057-byte version. Neither ratio estimates the effect
of changing only the checker code in the two runs above.

### Nearly full huge-page coverage in both programs

[Five alternating pairs](benchmark/paired-snapshot.json) compared the
linked `typed-start` with the C [allocation control](benchmark/reference-thp.py)
that reserves both the vectors and the input snapshot. The upstream
C binary remains the [no-advice baseline](#no-page-advice-in-either-program).
All ten processes accepted the identical pruned FLT file on CPU 17.
The [samples](benchmark/PAGES.md#c-vectors-and-input-snapshot-reserved)
at 65 s showed just under 32 MiB of ordinary anonymous memory for C
and under 0.4 MiB for `typed-start`. This brings both above 99.79%
huge-page coverage at the sample point.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage |
|---|---:|---:|---:|---:|---:|---:|
| C, vectors and input snapshot reserved | 115.279 | 114.556–121.342 | 107.514 | 7.439 | 23,073,356 | 99.7944–99.7952% |
| `typed-start` | 86.544 | 86.334–87.218 | 82.656 | 3.817 | 22,064,920 | 99.9979% |

The x86 checker finished first in all five pairs. The median of the
within-pair ratios was 0.7550 (range 0.7132–0.7577), or 24.50% less
time. The first C trial had 504,880 minor faults and 13.29 s of system
time. The last had 165,513 and 7.23 s. All samples are included.
The long proof jobs were suspended during this series. Short interactive
proof and build tests ran on other cores. Background load differed
between this series and the no-advice series. Compare ratios within
a series. The difference between the series also reflects different
allocation and input handling.

The C control ELF had SHA-256
`3dc32d45ca09e32095c443ddfd8775d270bcbf37d2c7e271681158ca1525ed50`.
The `typed-start` ELF had SHA-256
`26212ad3d218c3e765f10617eaf27cd3d2093133f69bf5a6dda1966f0287db98`,
matching the [clean replay](#generalized-call-replay). For both
sets of measurements use `CPU=17 make bench-base bench-snapshot`
without parallel make. `make test-pages` checks the archived results.

### Generalized call replay

A clean `make prove-typed` at
[bf59fda](https://github.com/JUrban/verified-holtrace/tree/bf59fda680c13c6af3c3e473ba95bfccc3d8497d)
checked HT_TASK_MACHINE and its HT_TYPED_MACHINE corollary with 28-bit
tables. The proof ended with `TYPED_CHECKED` and no errors. The wide ELF,
checker section and character table matched the previous wide artifacts
byte for byte. A separate fresh run of `make -j2 prove-outer test` passed
the outer proof audit and regression suite. The [generalized entry
contract](SOUNDNESS.md#parameterizing-the-typed-call) quantifies over
the supplied statement, list of required declarations and three
permitted axiom statements.

Two more fresh archives at
[da4f124](https://github.com/JUrban/verified-holtrace/tree/da4f12433e8dd2839a8a1c67113d0d7f0f61e53d)
passed `make prove-typed` and `make prove-compact`. Each replay ran
without checkpoints, with the corresponding 28-bit interner. Both logs
contain HT_TASK_MACHINE, HT_TYPED_MACHINE, HT_PRIME_MACHINE,
HT_JORDAN_MACHINE and `TYPED_CHECKED`. The audit checks for unexpected
axioms, open hypotheses and free term variables. For each variant
`cmp` confirmed that the ELF, checker and character table matched the
local builds recorded below. This includes the 25,981-byte compact
checker inside the linked starter. These two replays start at
`ht_inference`.

### Semantic proof replay

A fresh `make semantic` at
[9ddcbee](https://github.com/JUrban/verified-holtrace/tree/9ddcbeeb5a1344dc61e7ab9c726f3915b24a5542)
reported `SEMANTIC_CHECKED`. It includes [HT_PLAIN_SOUND](proof/entails.ml),
[HT_MODEL_WITNESS and HT_MODEL_SOUND](proof/subset_model.ml) and
[HT_FLT_CHECK_VALID](proof/fermat_model.ml). Validity quantifies over
models interpreting the checked history and the permitted axioms.
These theorems do not assert that a model exists.

Further clean `make semantic` runs at `df54493` and `65215aa` passed
the [single-update proof](proof/interpret_entry.ml) and
[history induction](proof/interpret_history.ml), respectively.
At `90baa45` a fresh `make semantic` reported `SEMANTIC_CHECKED`
through [HT_FLT_CHECK_MODEL](proof/fermat_existence.ml), including
existence for the checked history under the explicit universe conditions.
Clean `make prove-typed` and `make prove-compact` runs at
[the same revision](https://github.com/JUrban/verified-holtrace/tree/90baa453012ed0896bc380315bd820f58ea7201c)
both reported `TYPED_CHECKED`. Each loaded the pinned dependencies
from a separate build directory, without a checkpoint. Both checked
[HT_TYPED_MODEL_MACHINE](proof/typed_model.ml) in addition to the task
and three instance theorems. The compact replay also checked
[HT_START_MODEL_MACHINE](proof/startup_model.ml), including the exact
axioms, the nonempty model construction and validity. The full image
audit and `check_axioms()` passed. The machine statements and model
corollaries had no free variables or outstanding hypotheses. The
[universe conditions](SOUNDNESS.md#semantic-corollaries) are quantified
within the result.

The clean wide and compact executables, extracted checker sections
and character tables matched the corresponding local builds with
`cmp`. The clean `typed-start` ELF, full image and checker tail also
matched the [timed build](#linked-startup-trial) byte for byte.
A further clean compact run at
[the report revision](https://github.com/JUrban/verified-holtrace/tree/d5b90f801de73a832db62dccb51110aee1be8ddd)
also reported `TYPED_CHECKED`. That revision includes both page
comparison targets. The same six compact and starter artifacts
matched by `cmp`. All these replays used the same host.

At `d93b6b0`, `make semantic` passed from scratch through
[HT_FLT_CHECK_ARITH](proof/host_fermat.ml), the host statement under
the same universe conditions. The [arithmetic postconditions](SOUNDNESS.md#fermat-in-host-arithmetic)
passed four fresh machine replays at
[`f8785d8`](https://github.com/JUrban/verified-holtrace/tree/f8785d8998d42caa4d069bc65210356218123455).
Each used a separate archive with the pinned local dependencies and
no checkpoints. Each reported `TYPED_CHECKED` after the audit for
unexpected axioms, hypotheses and free term variables.

| Command | Arithmetic corollary at entry | Byte comparisons |
|---|---|---|
| `make prove-typed` | HT_TYPED_ARITH_MACHINE | `typed-wide` ELF, section and class vector |
| `make prove-compact` | HT_START_ARITH_MACHINE | `typed-start` ELF, image and section |
| `make prove-mask` | HT_START_ARITH_MACHINE | `typed-mask-start` ELF, image and section |
| `make prove-near` | HT_START_ARITH_MACHINE | `typed-near-start` ELF, image and section |

All comparisons against the measured builds passed. The three
startup proofs also contain HT_TYPED_ARITH_MACHINE and the linked
prime and Jordan corollaries. The universe assumption belongs to
the semantic and host arithmetic results. The task derivation and
its FLT instance remain independent of it.

### Universe construction replays

Two fresh `make semantic` runs from Git archives, without checkpoints,
exited successfully with `SEMANTIC_CHECKED`.

| Revision | Additional results |
|---|---|
| `cd7d46381126dd4445dcf79d04dc4147a966c9b6` | [HT_FINITE_UNIVERSE and HT_FINITE_DOMAIN](proof/universe_codes.ml) give a witness on natural-number codes. |
| `c0687f257908a6a6797418a295d0c0277efec01b` | Repeated the finite construction and added [HT_HARRISON_UNIVERSE and HT_HARRISON_ARITH](proof/universe_infinite.ml). |

The second run checked that all four results have no open hypotheses
or free term variables and ran `check_axioms()`. The [infinite-domain
bound](SOUNDNESS.md#what-can-be-constructed-inside-hol-light) occurs
inside the implications of the latter two theorems. Neither run
activated the extra axiom proposed in HOL Light’s `Model/modelset.ml`.
These proofs extend the functional arithmetic result. They do not
alter the linked image.

### Segmented reference replay

A clean `make semantic` at
[`7afaf16`](https://github.com/JUrban/verified-holtrace/tree/7afaf166ce0489a2411cf8e41b852378a0fedea0)
passed `SEMANTIC_CHECKED`. The first archives had used an x86 tactic
in the standalone proof. Replacing it with three applications of
`GEN_TAC` let the replay run from HOL Light alone. The closure audit
includes [HT_CUT_CHECK_SOUND, HT_CUT_FERMAT and HT_CUT_ARITH](proof/cut_link.ml).
The [kernel reductions](proof/cut_examples.ml) check two files under
an empty axiom policy, ten rejections, identical and conflicting
definitions, and two files that independently introduce the same
polymorphic subset type. The [machine check](#combined-checker)
continues to use a self-contained file.

### Compact machine proof replay

A clean `make prove-compact` at
[0e218d4](https://github.com/JUrban/verified-holtrace/tree/0e218d43e431675b73c83ab97531bbbd59cf9c23)
completed in about 39 minutes on this host. It used the local pinned
dependencies and an isolated source tree without checkpoints. The log
contains `val HT_TYPED_MACHINE : thm` and `TYPED_CHECKED`. The audit
included the compact probe, chain walk, full-table return path,
interner contract, filter lemma and two-record seed. This proof targets
the FLT-specific call before the general task and new starter changes.

| Artifact | SHA-256 |
|---|---|
| `build/typed-compact` | `267312df19b4b88cc80c1386b5afe8691d04e8314a0f75f0f66a16300f7f7236` |
| `build/typed-compact-thp` | `35585996810c95d1cd888234d3b2418f849cbdef2792c69fd4251bab86181011` |
| Both checker sections, 25,981 bytes | `00ffe3237e45d4c4f0cea8aede452fbc802f2d8cce07b6a82cbc3dd5c63d0fed` |
| Both character tables, 512 bytes | `201f78132d1c709950194015c2cd47a0a29baa065579700f5a030cb8937b02b6` |

All three ordinary artifacts matched the clean build by `cmp`. The
instructions and character table also matched the [93.771 s run](#transparent-huge-pages-and-hardware-counters).
The external launchers differ. The [compact proof](proof/compact.ml)
applies to the shorter interner in both of these builds. The earlier
26,057-byte version in the six-order table above remains experimental.

### Linked startup trial

Fresh `make prove-compact` runs at `8ecac1b` and `7dbcb77` passed
`TYPED_CHECKED` with the corrected audit import. The second includes
HT_START_PRIME_MACHINE and HT_START_JORDAN_MACHINE alongside
HT_START_TASK_MACHINE, HT_START_MACHINE and HT_START_MODEL_MACHINE.
Both sessions used separate build trees without process checkpoints.
For each replay the entire `typed-start` ELF, 26,621-byte image and
25,981-byte checker matched the compact timing artifacts byte for byte.

`CPU=17 make test-start` checks a 26,621-byte image with 515 bytes
of constants, 125 bytes of initialization and the compact checker.
The test writes `0xa5` into all 104 bytes initialized by the starter,
steps through the prefix and audits all 60 regions at `ht_inference`.
Both pruned FLT and prime.50 passed the startup test (33 regions for
prime). The whole process also accepted prime.50 and rejected the four
coherent alterations to the pinned prefix.

The first `taskset -c 17 build/measure build/typed-start --latency fermat build/fermat-pruned.50`
accepted with 26 declarations in 90.997 s (87.137 s user, 3.838 s
system, 70,901 minor faults and 22,064,912 KiB peak RSS). Proof builds
were running on other cores. The image has SHA-256
`c42697cd477d2c333d21cf851c3d968b0dcbffe0c048b8f4d9b4362c19192edc`
and the ELF has SHA-256
`26212ad3d218c3e765f10617eaf27cd3d2093133f69bf5a6dda1966f0287db98`.
The [new entry point](proof/startup_machine.ml) passed the combined
HT_START_TASK_MACHINE and HT_START_MACHINE proofs in a checkpointed
session. The subsequent image auditor initially failed to parse a
loop variable in Camlp5. [This fix](https://github.com/JUrban/verified-holtrace/commit/2e19d10)
changed the variable name. The full image comparison, `check_axioms()`
and closure checks passed incrementally.

A clean `make prove-compact` at
[2e19d10](https://github.com/JUrban/verified-holtrace/tree/2e19d103ad0a403810d17c8686f0749ae1ebf18b)
then passed from scratch with `TYPED_CHECKED`. This includes
HT_START_TASK_MACHINE, HT_START_MACHINE, the body theorems, all three
specializations, the complete image comparison and the checks for
axioms, open hypotheses and free variables. `cmp` matched the timed ELF,
its extracted image and its 25,981-byte tail against the clean build.
The standalone compact ELF, code and character tables also matched.
This run predates the additional semantic corollaries.

### Clean machine proof replay

A fresh archive of [d23084b](https://github.com/JUrban/verified-holtrace/commit/d23084b84fef7b55a9dde2750d0f0bd238da9cfa)
passed `make prove-typed` with 28-bit tables. It used the existing pinned
dependencies and a new HOL Light process with no checkpoint. The log
contains `val HT_TYPED_MACHINE : thm` and `TYPED_CHECKED`. The proof
compares the entire extracted checker with its HOL byte list and checks
the allowed HOL Light axioms. Re-extracting `.ht_inference` from the
resulting ELF with GNU objcopy gave the identical 25,981 bytes.

| Artifact | SHA-256 |
|---|---|
| `build/typed-wide.bin` | `7ea120b8a9addc1c5ee13081eeecec077ba4452849c371617237c17ccf86639a` |
| `build/typed-wide.classes` | `201f78132d1c709950194015c2cd47a0a29baa065579700f5a030cb8937b02b6` |
| `build/typed-wide` | `e35ad007df1b40aa66ea23068e595521696d37fa50605e9bbb4f920cb440bfd5` |

A separate [fresh public clone at d36fbde](https://github.com/JUrban/verified-holtrace/tree/d36fbdea4fd734fb7b7f836330fcadb82345d958)
also passed `make setup` and `make prove-typed` without checkpoints.
It rebuilt the pinned proof dependencies. Only the compressed public
multi input was prefilled and its hash was checked. The proof target
took 39 min 28.29 s wall, 2,360.00 s user and 8.98 s system, with
1,560,216 KiB peak RSS. The new log contains `HT_TYPED_MACHINE` and
`TYPED_CHECKED`. All three artifacts matched by `cmp`. Both clean
replays ran on the same host. These results cover the FLT-specific
development before the generalization over tasks.

The executable hash matches the [six-order run](benchmark/triples.json).
The section matches the [measured checker](#checking-the-fixed-flt-history).
This build accepted the full pruned proof again on CPU 17 in 164.255 s
(145.965 s user, 15.794 s system, 22,097,236 KiB peak RSS). Proof jobs
were active during that reproduction. See the [trust boundary](SOUNDNESS.md#fermat-trust-boundary)
for what the proof and separate launcher test establish.

### Two library tasks with the linked starter

`CPU=17 make bench-library` alternates the compact starter with unmodified
C. Both use a warm input on one core without explicit page advice. Other
cores ran proof jobs. The launcher includes both goal vectors. The whole
checker image is identical to the compact FLT starter. The [entry audit](tests/entry.py)
confirmed 33 disjoint regions in each case, 94 proposed names for prime
and 889 for multi. The [corollaries](SOUNDNESS.md#library-instances)
establish derivability in the respective checked histories, without
separate pins for the conventional meanings of the library definitions.

| Input | Pairs | Claims | x86 median | C median | Median paired ratio | Peak RSS KiB, x86 / C |
|---|---:|---:|---:|---:|---:|---:|
| [prime.50](benchmark/paired-library-prime.json) | 25 | 91,068 | 59.89 ms | 78.11 ms | 0.765 | 23,396 / 18,860 |
| [multi.50](benchmark/paired-library-multi.json) | 5 | 28,085,600 | 31.613 s | 29.236 s | 1.079 | 8,850,748 / 5,938,732 |

All calls accepted. The compact checker finished first in every prime
pair and second in every multi pair. On multi, user-time medians were
25.00 s for the checker and 25.09 s for C. System time was 6.64 s and
4.13 s respectively, with 3,105,461 and 1,484,595 median minor faults.
This is a reason to compare the locality hash and memory policy on
this workload too.

### Choosing the active bucket count from file size

`CPU=17 make test-adapt` links the locality checker with all three
target vectors and the SSE2 name scan, without page advice. It passed
the entry checks on prime, multi and pruned FLT, the declaration
regressions and a complete prime check. All three use the exact
[locality image](#inline-locality-build). The size heuristic is external
and only affects the capacities supplied to the checker.

The launcher still reserves 2^28 heads per table. The two large term
stores choose the low bits of the capacity for one bucket per 16 bytes
of input, rounded up to a power of two between 2^12 and 2^28. On the
878,049,841-byte multi file this selects 2^26 buckets. The previous
launcher forced the full 2^28 buckets above 512 MiB. On pruned FLT
both launchers select 2^28. `CPU=17 make bench-adapt` reruns the two
library comparisons against unmodified C.

The executable SHA-256 was
`22b0bc413118f2e1288dab706d6c668aa5ea3ac4230899ca8cccc94ba48b0f11`.
Both programs accepted in every pair. The CPU 17 series used warm
input, fresh processes, alternating order and no page advice.
Each ratio below is the median of the individual pair ratios.

| Input | Pairs | C median s (range) | Adaptive median s (range) | Ratio | Peak RSS KiB, C / adaptive |
|---|---:|---|---|---:|---:|
| [prime.50](benchmark/paired-adapt-prime.json) | 25 | 0.07856 (0.07781–0.07943) | 0.04659 (0.04607–0.04705) | 0.5926 | 18,860 / 18,916 |
| [multi.50](benchmark/paired-adapt-multi.json) | 5 | 29.118 (29.084–29.340) | 17.680 (17.572–18.057) | 0.6071 | 5,938,732 / 5,661,884 |

On multi.50 the earlier linked starter took 31.61 s median. This
comparison changes the hash function, the active bucket count, the
projection path and the manifest scanner together. It does not isolate
their individual effects.

### A second library under the T visit limit

`CPU=17 make test-typed-multi` uses the public `multi.50` installed
by `make setup`. An adapter with an [independently written target](scripts/multi-goal.py)
compares the final theorem with JORDAN_SCHOENFLIES_S2 from the pinned
HOL Light `Multivariate/cauchy.ml`. The type indices match this trace's
introduction order. This run checks the formula in the trace's own
context and uses the same three axiom vectors as the FLT adapter. It
does not pin a separate dependency history for that formula.

All 878,049,841 bytes, 28,085,600 claims and 26 type introductions
passed with the same 25,981-byte checker section as the timed wide
Fermat run (`7ea120b8a9addc1c5ee13081eeecec077ba4452849c371617237c17ccf86639a`).
The multi launcher SHA-256 was
`b256ad275c562584f78aa0e358efdbbef710e609c1f3346d9ee500f0fd5c3426`.
One run on CPU 17 took 34.297165 seconds wall, 27.335589 user,
6.959895 system and 9,065,792 KiB peak RSS with 3,213,038 minor
faults. The 2^26 visit budget sufficed here. It still bounds
completeness on arbitrary inputs. This timing was a coverage test with
other cores busy. The [generalized replay](#generalized-call-replay)
subsequently checked HT_JORDAN_MACHINE for the statement in the
trace's own theory.
