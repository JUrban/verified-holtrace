# Candle replay experiment

This is an unverified HOLTrace reader for a timing experiment. It calls the Candle kernel on each inference and validates the claimed sequent. It runs on pinned inputs, including the [machine proof experiment](../../SELF_CHECK.md). The x86 checker and its proof build do not depend on Candle.

The [machine proof replay](../../SELF_CHECK.md#why-did-candle-need-extra-proof-steps)
uses the same reader with two additional operations. It introduces and
discharges temporary hypotheses on a shared Boolean expression and records
the actual kernel results with a compact printer. The original measurements
below use neither operation.

## Measurements

The [raw results](results.json) are five fresh processes per condition on an Intel Xeon Platinum 8173M. Each input used the same logical CPU for C and Candle, CPU 17 for prime and CPU 18 for both segment variants. The host also ran proof and trace-generation jobs. The C segment runs were collected earlier. Times in seconds are medians, with the full replay range in parentheses.

| Input | Claims | C wall | Candle startup | Candle replay (range) | Candle wall | Replay / C wall |
|---|---:|---:|---:|---:|---:|---:|
| prime.50 | 91,068 | 0.079 | 7.55 | 0.265 (0.265–0.267) | 7.97 | 3.37× |
| Fermat segment 1 | 11,161,282 | 10.13 | 10.89 | 58.50 (58.45–64.09) | 71.08 | 5.78× |
| Segment 1 pruned | 6,739,925 | 6.36 | 11.00 | 36.62 (36.49–36.84) | 48.84 | 5.76× |

The replay comparison leaves out the cost of starting the interactive environment and exporting the result. Comparing whole processes gives 7.02× and 7.68× C on the two segment inputs. A standalone checker could avoid the interactive startup. These data do not predict the speed of a future verified CakeML reader or full FLT.

| Input | Candle heap setting (MiB) | Max RSS (KiB) | Different hypothesis order |
|---|---:|---:|---:|
| prime.50 | 1,536 | 1,595,104 | 140 |
| Fermat segment 1 | 16,384 | 16,799,276 | 52,693 |
| Segment 1 pruned | 10,240 | 10,507,620 | 44,491 |

In [one additional run](pruned-5120.json) with half the pruned heap, all 6,739,925 claims still passed. Peak RSS fell to 5,265,080 KiB and replay took 45.23 seconds. Reproduce with `CPU=18 CANDLE_HEAP_MIB=5120 make candle-pruned`. This is a sensitivity check only. The minimum feasible heap and the size of the live set are unknown.

Requiring literal hypothesis order first failed on line 1045 of prime.50. Checking both inclusions resolved the mismatches on all three inputs. All conclusions matched structurally. These counts compare actual Candle kernel results with wire claims. The [Model comparison](../../RESULTS.md#comparing-hypothesis-lists) uses a different hypothesis union operation.

## Paired rerun

The [raw pairs](pairs.json) use the same two input hashes and five fresh
processes per implementation per input. The first pair runs C first, then
the order alternates. Both programs run sequentially pinned to CPU 18.
Other cores ran HOL jobs during the comparison. This controls for timing
drift but leaves shared CPU and memory effects possible.

| Segment 1 | C wall | Candle replay | Candle wall | Replay / C | Wall / C |
|---|---:|---:|---:|---:|---:|
| Original | 10.232 s | 59.369 s | 72.163 s | 5.80× | 7.05× |
| Pruned | 6.433 s | 36.807 s | 49.218 s | 5.72× | 7.65× |

Times are medians, and the ratios divide those medians. After the setup
and input preparation below, reproduce both runs with

```sh
make build/measure
CPU=18 python3 benchmark/candle/pairs.py >build/pairs.json
```

## Reproduce

Run from the repository root on x86-64 Linux. Dependencies include Bash, Python 3.10 or later, Git, curl, patch, GCC, tar and Make. Keep the CPU argument within the host's available set. Use one job at a time for the measurements.

```sh
make reference
make candle-setup
CPU=17 make candle-prime
# With the first unpruned cut and benchmark/segment.sh output available
CPU=18 make candle-segment
CPU=18 make candle-pruned
```

[Setup](../../scripts/candle.sh) pins [Candle 1ce3c40](https://github.com/CakeML/candle/tree/1ce3c4022c41517228c66d61cee6a4ee4918d174) and the x64 compiler archive from CakeML regression build 3755. It checks the archive digest before applying the upstream build recipe, including its FFI changes. On the measurement host, a second checkout built an identical cake executable with SHA-256 `ab010d4e78b14a8915e9764ea8098a7c36f9dc2755e6018caeb77b1861acb934`.

[probe.py](probe.py) checks each input digest, launches a fresh process pinned to one logical CPU and records time from the host. Startup includes preparing the heap, booting the interactive compiler, loading the kernel interface and compiling the reader. Replay includes array allocation, file I/O, decoding, kernel calls, statement checks and counts. The prime run also checks its exact typed target. Total wall time includes startup, replay, kernel export and process exit. The input digest pass happens before timing and warms the page cache. The intervals are based on observing output markers, so there is some pipe and scheduling noise. Peak RSS includes the runtime heap. It is not a measurement of live terms.

For five fresh samples per input, use

```sh
set -e
for target in prime segment pruned; do
    : >"build/candle-$target.jsonl"
done
for i in 1 2 3 4 5; do
    CPU=17 python3 benchmark/candle/probe.py prime >>build/candle-prime.jsonl
done
for i in 1 2 3 4 5; do
    CPU=18 python3 benchmark/candle/probe.py segment >>build/candle-segment.jsonl
    CPU=18 python3 benchmark/candle/probe.py pruned >>build/candle-pruned.jsonl
done
python3 benchmark/candle/report.py >build/candle-results.json
```

The report pairs the runs with the archived [prime](prime-c.json) and [segment](../segment.json) C results by SHA-256, logical CPU, line count and theorem count. For a fresh C comparison, build `build/measure` with `make build/measure`, then use `CPU=17 python3 benchmark/run.py build/holtrace-20261122/holtrace-verify build/prime.50` and [benchmark/segment.sh](../segment.sh). The C timing script uses Python 3.11 or later. Compare times on the same host.

## Interpretation

The [reader](reader.ml) starts with the bare kernel, adds the ind type and choice constant, and calls the ten pure rules plus the definition and type definition primitives. It permits X only for the typed syntax of ETA_AX, SELECT_AX and INFINITY_AX. It checks the number of registered axioms. The [expected encodings](expected.ml) are statements only. The independent [HOL Light replay](../../scripts/replay.sh) checks them against the named HOL Light theorems with the same [typed serializer](identity.ml). No proof is loaded from that run.

Candle's hypothesis order can differ from the input. The reader first tries exact comparison, then checks both inclusions by structural equality, then by alpha conversion. It retains the kernel's actual theorem. For prime.50 the last theorem must have empty hypotheses, the exact typed ONE_OR_PRIME conclusion and the expected name. The segment runs export the last checked theorem in each file. Neither segment is an FLT proof.

[Candle's guarantee](https://cakeml.org/candle/) concerns the kernel-controlled output of Kernel.print_thm together with its logical context. The harness calls that function and saves the combined output in `build/candle-*.log`. The process also writes ordinary text to stdout. Timing markers and string checks on a combined log are not proof certificates. We did not reproduce the upstream HOL4 machine-code proof or establish its applicability to this exact build.

The reader is restricted to fixed, independently checked inputs with known allocation bounds. It does not enforce every grammar, pending-rule, typedef metadata, name or import constraint. For instance, an incoming rule can replace an unclaimed rule. It has no proof connecting acceptance on arbitrary bytes to the requested target and permitted context. Such a proof and a verified executable would be required to use this route for the project.

## Linked prefix in one session

[The linked run](linked-9.json) checked **93,959,623 claims** across the first nine closed segments. It took 887.77 seconds from process launch through the final export, with 870.82 seconds inside the nine replay intervals. This was a single run on CPU 17 with a 20 GiB heap and a peak RSS of 20,993,400 KiB. Other cores were running proof and trace jobs.

| Segment | Imports resolved | Closed exports | Candle replay, s | C segment check, s |
|---|---:|---:|---:|---:|
| 1 | 0 | 18,413 | 58.49 | 10.28 |
| 2 | 2,973 | 12,283 | 65.20 | 10.36 |
| 3 | 6,379 | 12,282 | 56.97 | 10.29 |
| 4 | 3,793 | 6,356 | 65.89 | 11.06 |
| 5 | 6,088 | 6,468 | 76.74 | 11.09 |
| 6 | 8,776 | 4,097 | 61.72 | 10.67 |
| 7 | 7,673 | 4,457 | 89.39 | 11.23 |
| 8 | 7,016 | 6,363 | 321.49 | 11.44 |
| 9 | 7,323 | 5,704 | 74.94 | 10.66 |
| Total | 50,021 | 76,423 | 870.82 | 97.08 |

The last column comes from the [upstream logs](../segments-9.json), one earlier invocation per segment. C checks each file in isolation and accepts its axiom lines as given. Candle checks the links. The aggregate ratio of 8.97 and the segment-eight ratio of 28.1 describe these particular workloads. A single first-cut ratio is a poor predictor of later costs.

[link.ml](link.ml) retains closed HTL_ theorems across cuts. An X line must match an existing axiom or a previously exported theorem with the exact typed conclusion and no hypotheses. Only the first segment can introduce one of the three allowed axioms. The hash selects a bucket and full term equality decides the match. The current cut's exports are added after replay. Repeated definitions must agree with the recorded input, and repeated type definitions must match the predicate, representation type, names and parameter list. In each case the kernel theorem from the earlier definition is reused. Each cut checks its witness before a type definition. The cumulative context after cut nine had three axioms, 2,408 definitions and 30 type definitions.

Candle observed 220,966 reordered hypothesis lists. All conclusions matched structurally. Import resolutions, export counts and cumulative context counts agree with the separate HOL Light logs on every cut. This checks a prefix only. The reader accepts the HTL_ naming pattern in these cuts and has no check of the final FLT statement yet.

Use the same pinned inputs and setup as above, then run

```sh
CPU=17 python3 benchmark/candle/linked.py benchmark/segments-9.json >build/linked.json
```

[linked.py](linked.py) verifies the trace hashes and checks the counts returned by the reader. It passes filenames and allocation and export counts to Candle. No theorem, import mapping or mathematical result comes from the manifest. The run that produced the recorded data started before the ninth HOL Light replay finished. Its ninth row was compared to the completed HOL Light log afterwards. The harness now checks all nine automatically with the published snapshot. The ordinary interactive probes use the same reader with the original single-file behavior. The five-run results above predate the addition of the reader hooks, at commit 6d0829c.

## Following new segments

The [follower](follow.py) keeps the import table, definition checks and kernel in one Candle session. It reads completed manifest records once the C check is present, checks hashes and counts, and submits one file at a time. The C check is a readiness signal and source of counts. Candle builds the theorems itself. Run after setup with a local upstream trace in progress or already complete.

```sh
make replay
CPU=17 CANDLE_HEAP_MIB=24576 python3 benchmark/candle/follow.py >build/follow.json
```

For a finite test add `--limit 2`. The unbounded form waits for new C records until the manifest marks the last cut. If upstream stops without a last cut, stop the follower too. Check `build/candle-progress.json`, `build/candle-follow.log` and stderr while running. Only the completed JSON includes the final export check. When HOL Light trails Candle, run the following check once the corresponding HOL replay has completed.

```sh
PYTHONPATH=benchmark python3 - <<'PY'
import json
from candle.follow import run, snapshot, validate
rows = json.load(open("build/follow.json"))["segments"]
refs = snapshot(run, None)["segments"]
assert all("replay" in r for r in refs[:len(rows)])
validate(rows, refs)
PY
```

The standard upstream FLT driver requests exactly one final name. On the last cut, the follower requires a unique `FERMAT_LAST_THEOREM` with no hypotheses and the [expected typed syntax](flt.ml). It exports this named theorem even if it is not the last stored theorem. HOL Light checks that serialization against an independently parsed statement during `make replay`. The statement is the target to be checked. It supplies no proof.

`python3 benchmark/candle/check_link.py` tests the selection logic by labeling a copy of the prime proof with the final name. Candle rejects the prime theorem when asked for FLT. It accepts when asked for the prime statement, rejects missing and duplicate labels, and rejects input after the final cut. This regression does not exercise a real final FLT cut. All reader, FFI and reporting caveats above still apply.

### Ten closed segments

The [in-progress follower snapshot](follow-10.json) records the first
ten cuts of the same single-core session with a 20 GiB heap. All input
hashes match the [manifest snapshot](../segments-10.json). At capture,
HOL Light had finished the first nine cuts. Its counts agreed through
that prefix. Candle reported 103,445,072 claims, 80,242 exports, 55,610
resolved imports, 2,609 definitions and 31 type definitions across ten
cuts. In 225,181 cases only the hypothesis order differed.

The sum of the ten measured replay intervals was 1,340.59 s. Individual
C checks took 111.03 s in total. Cut 10 alone took 477.89 s in Candle
and 13.95 s in C. The C checks take imports as given. Candle checks the
links against its live export table. The timing excludes waiting for
the next cut, kernel startup and the final export. This snapshot records
an unfinished run. It gives no result for the final theorem.

That 20 GiB session ended after cut 10. The upstream tracer closed cut
11 at 900,601,949 bytes within a phrase and added the marker `inside`.
The original Python manifest parser stopped before submitting that cut.
The parser now recognizes this marker, which uses ordinary HTL exports,
and reserves the target check for `last`. The rerun starts at cut 1
with `CPU=17 CANDLE_HEAP_MIB=24576`. It rederives the entire prefix.

### First hard cut

[The 24 GiB rerun](follow-11.json) has replayed [11 closed cuts](../segments-11.json)
in one kernel session, including 23,304,509 claims on the first cut
within a phrase. In total, Candle checked 126,749,581 claims, resolved
61,158 imports, and retained 83,157 named exports. It registered 2,765
definitions and 33 type definitions. All conclusions matched. In
227,779 cases only the hypothesis order differed. Counts and hashes
agree with the upstream records available at snapshot time, including
HOL Light replay through cut 10. On cut 10, both Candle sessions and
HOL Light counted 3,819 exports, 5,589 imports, 2,609 cumulative
definitions and 31 cumulative type definitions. The upstream HOL Light
process reported 11,907.1 CPU seconds for that cut alone.

Cut 11 took 997.13 seconds in Candle and 28.72 seconds in C, a ratio of
34.72. The sum of the replay intervals was 2,276.90 seconds, against
139.75 seconds for C. C treats inter-segment imports as given. The
ratios include that difference in work. This is a prefix measurement
without a final export or a result for FLT.

### Twelve segments

The [same Candle process](follow-12.json) has now checked 136,307,509
claims in [4,270,392,535 input bytes](../segments-12.json), with 87,023
exports, 68,700 imports resolved, three axioms, 2,910 definitions and 33
type definitions. It recorded 238,357 changes of hypothesis order. All
conclusions matched. HOL Light had restored ten segments at capture.
Cut 12 alone took 330.02 s of Candle replay and 9.93 s in the separate
C check. The totals are 2,606.92 s for Candle and 149.68 s for C. These
are single runs with different import checks, excluding the time spent
waiting for traces. The final target has yet to be checked.

### Thirteen segments

[Cut 13](../segments-13.json) adds 9,387,612 claims. The C check took
10.59 s and [the same Candle session](follow-13.json) took 83.06 s.
Candle resolved 7,420 theorem imports in that cut and retained 3,687
exports. It has checked 145,695,121 claims across 4,571,981,381 bytes,
resolved 76,120 imports and retained 90,710 exports. It recorded
251,488 changes of hypothesis order and no other hypothesis or
conclusion differences. The context has three axioms, 3,011
definitions and 33 type definitions. The cumulative times are
2,689.98 s and 160.27 s respectively for Candle and C, with different
import checks. HOL Light had restored ten segments at capture.
Neither the closing segment nor the final goal is in this snapshot.

### Fourteen segments

[Cut 14](../segments-14.json) adds 9,490,249 claims, with C taking
10.92 s and [the same Candle session](follow-14.json) taking 89.72 s.
Across 4,872,767,862 bytes, Candle has checked 155,185,370 claims,
resolved 82,410 imports and retained 95,056 exports. All 266,300
differences were changes in hypothesis order. Its context contains
3,198 definitions, 33 type definitions and the three permitted axioms.
Cumulative times are 2,779.71 s for Candle and 171.19 s for C, which
accepts imports separately. HOL Light has restored eleven segments.
Cut 11 took 13,139.2 CPU seconds in that replay. These are intermediate
runs. They do not establish the final goal.

### Fifteen segments

The [fifteenth cut](../segments-15.json) added 9,997,161 claims in
301,403,430 bytes. [Candle](follow-15.json) took 79.28 s and resolved
8,427 imports. C took 11.39 s with imports assumed. Across the first
5,174,171,292 bytes the totals are 165,182,531 claims, 90,837 resolved
imports, 101,627 exports, 3,295 definitions, 33 type definitions and
three axioms. The 281,803 claim differences all involve hypothesis
ordering. Cumulative replay time is 2,858.98 s for Candle. C took
182.58 s across the individually checked files.

The independent HOL Light replay restored the first fifteen closed cuts.
Cuts 13, 14 and 15 took 1,124.9, 940.5 and 1,048.7 CPU seconds.
All fifteen agree with Candle's per-cut import, export, definition
and type definition counts. Both replays have three axioms.

### Sixteen segments

The [sixteenth cut](../segments-16.json) added 9,753,193 claims in
301,217,103 bytes. [Candle](follow-16.json) resolved 7,398 imports,
recorded 6,154 exports and took 470.71 s. The separate C check assumed
imports and took 14.92 s. Comparing with the similar-sized fifteenth cut
shows why byte count alone is a poor predictor of replay time.

Across 5,475,388,395 bytes the totals are 174,935,724 claims, 98,235
resolved imports, 107,781 exports, 3,445 definitions, 33 type definitions
and three axioms. The 313,062 claim differences all involve hypothesis
ordering. Cumulative replay time is 3,329.70 s for Candle. C took 197.50 s
across the individually checked files. The snapshot includes HOL Light
replay data through cut 15. Cut 17 is open and the final link and FLT
verdict remain outstanding.

### Seventeen segments

[Segment 17](../segments-17.json) added 10,373,477 claims in
301,364,370 bytes. [Candle](follow-17.json) resolved 7,849 imports,
recorded 5,669 exports and took 75.39 s. The separate C check took
10.86 s with imports assumed. HOL Light replay completed segments 16 and 17 in
6,292.4 and 1,388.3 CPU seconds respectively. All 17 cuts agree on the export
count. The final statement and link remain outstanding.

Across 5,776,752,765 bytes Candle checked 185,309,201 claims, resolved
106,084 imports and recorded 113,450 exports, 3,873 definitions, 33 type
definitions and three axioms. All 330,109 observed changes to claim
representatives were hypothesis reordering. Total Candle replay time was
3,405.09 s. C took 208.36 s across the individual files.

### Eighteen segments

[Segment 18](../segments-18.json) adds 301,835,462 bytes and 10,354,551
claims. [Candle](follow-18.json) took 103.44 s to replay it, resolving
6,617 imports and recording 7,776 exports. C took 17.06 s with imports
assumed. HOL Light used 2,178.9 CPU seconds for this cut and matched
the 6,617 imports, 7,776 exports and cumulative context counts.

The linked run through 18 covers 6,078,588,227 bytes and 195,663,752
claims, with 112,701 imports resolved and 121,226 exports recorded.
The context now has 3,989 definitions, 34 type definitions and three
axioms. There were 349,812 changes of hypothesis order and no other
observed differences. Candle replay took 3,508.52 s in total. The C
checks of the 18 individual files took 225.42 s. Generation continues.

### Nineteen segments

[Segment 19](../segments-19.json) adds 300,866,402 bytes and 10,362,186
claims. [Candle](follow-19.json) took 79.77 s, resolved 7,393 imports and
recorded 7,824 exports. C took 11.35 s with imports assumed. At this
snapshot the independent HOL Light replay had completed segment 18.

The linked Candle run covers 6,379,454,629 bytes and 206,025,938 claims,
with 120,094 imports resolved and 129,050 exports recorded. The context
has 4,046 definitions, 34 type definitions and three axioms. All 363,800
observed differences involved the order of hypotheses. Total replay time
was 3,588.29 s. C checked the individual files in 236.77 s. The FLT run
is incomplete.

### Fermat's Last Theorem

The [complete Candle run](follow-20.json) reached the closed, typed
`FERMAT_LAST_THEOREM` in a single kernel session. The last cut contains
1,502,214 claims and resolved 2,106 imports from earlier cuts. Its replay
took 8.82 s. The [20 files](../segments-20.json) together contain
6,423,149,474 bytes and 207,528,152 claims. The reader saved 129,050
closed exports, answered 122,200 imports and checked 4,078 distinct
definitions and 34 type definitions. All 365,878 observed differences
were in hypothesis order.

The sum of active replay intervals was 3,597.11 s on CPU 17. This omits
startup, time waiting for trace generation and the final printing of
the theorem and context. Peak RSS was 25,187,560 KiB with a 24 GiB heap.
Other cores were busy. Bernstein's C checker took 238.35 s summed across
the 20 separate invocations. It accepts imports locally. Candle also
checks them against earlier exports. The elapsed times measure different
workloads.

[fermat.sexp](fermat.sexp) contains the printed sequent and the three
printed axiom declarations extracted from the session log. An independent
[output check](check_export.py) reads their types, names, binders and
application structure and compares them with the independently supplied
HOL Light encodings. It also checks the empty hypothesis list. This
additional check was run on the original log after the replay and is now
part of the follower. To repeat the comparison after a full run, use

```sh
python3 benchmark/candle/check_export.py build/candle-follow.log --extract build/fermat.sexp
cmp build/fermat.sexp benchmark/candle/fermat.sexp
```

The recorded forms omit the definition history. Checking those forms
alone cannot establish the result. The reader, FFI changes, link logic,
target comparison and output check remain outside the machine proof.
