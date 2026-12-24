# Binder and hypothesis experiment

The experiment asks how much work the [locally nameless representation](../../proof/local.ml) creates on shared terms, and whether sorted projection IDs suffice for the eight [fixed rules](../../proof/direct.ml) on real claims. It is an unverified C experiment on decoded, accepted data. None of its output is a proof input.

## Measurements

The [samples](results.json) are medians in seconds over five fresh single-core processes per condition, rotating the order on CPU 18 of the Xeon Platinum 8173M. Other CPUs were running proofs, trace generation and replay. Each projection column includes building a separate intern table from scratch. The named column builds only a named table. The last column times hypothesis operations after the filter-only pass.

| Input | Named | Naive close | Memo only | Filter only | Both | Hypothesis pass |
|---|---:|---:|---:|---:|---:|---:|
| prime.50 | 0.0056 | 0.0087 | 0.0085 | 0.0079 | 0.0079 | 0.0014 |
| Fermat segment 1 | 1.733 | 2.859 | 3.157 | 2.489 | 2.622 | 0.288 |
| Segment 1 pruned | 1.106 | 1.946 | 2.059 | 1.714 | 1.774 | 0.194 |

| Input | Abstractions | Naive visits | Memo only | Filter only | Both | Projection nodes |
|---|---:|---:|---:|---:|---:|---:|
| prime.50 | 7,203 | 279,312 | 131,300 | 117,876 | 69,182 | 198,228 |
| Fermat segment 1 | 1,023,448 | 83,521,002 | 27,067,676 | 20,489,835 | 10,213,209 | 23,525,484 |
| Segment 1 pruned | 610,083 | 53,478,804 | 17,538,210 | 15,371,438 | 7,577,882 | 15,604,589 |

For segment 1 the filter alone took 2.483–2.540 seconds. Adding the cache cut visits in half but took 2.603–2.671 seconds. The extra memory traffic is a possible explanation. The pruned timing ranges overlap. Cache size and policy were fixed. A heavily shared adversarial DAG can still require excessive work, even with a direct-mapped cache. The fastest measured configuration is a starting point for refinement. A bounded stack and a way to control repeated traversal remain necessary.

## What was measured

[Extraction](extract.py) instruments a local copy of the pinned verifier. It uses full type and atom equality when assigning IDs, keeps distinct wire slots, and records the operand indices, conclusions and hypothesis lists of accepted claims. The timing starts after loading those records and counting the sizes of expanded bodies. The pinned inputs fit the bounds in this experiment. Use the generated files only with the matching program.

[Projection](project.c) walks each wire declaration once in order. Application nodes contain two children. Abstractions store the binder type and the result of closing the already projected body. Closing replaces only occurrences of the free variable being bound and increments the depth under other abstractions. Interning checks both words of each key. The filter uses the union of 32-bit signatures of remaining free variables. A clear bit proves absence by construction, while a set bit requires descent. The memo table checks the complete triple of node, variable and depth. Its collisions replace entries. The reference mode visits every occurrence, even in shared subtrees. The driver checks the naive count against an independent expanded-size calculation and compares rolling ID checksums across modes. Checksums are diagnostic only.

The hypothesis pass sorts the projection IDs of every claim, rejects duplicates, then checks the assumptions for R, B, U, V, E, P, F and Z. It checks F's free-variable condition. Merging two sorted lists skips the opposite conclusion for each side of Z before taking their union. On segment 1 it matched 8,435,605 sets, performed 1,897,757 deletions and tested 128,646 hypotheses for F. On the pruned segment it matched 5,007,879 sets. There is no independent check here of the inferred conclusion, substitutions, type correctness, or extensions. The projection and hypothesis passes omit input parsing, decoding, type and atom interning, scratch management and target checking. These times cannot be substituted for an end-to-end checker benchmark.

[Hashing Modulo Alpha-Equivalence](https://www.microsoft.com/en-us/research/publication/hashing-modulo-alpha-equivalence-2/) offers an alternative for finding candidates on large trees. Its asymptotic result is for expression size. On this shared representation exact projected nodes already support equality, free-variable tests and substitution. A probabilistic hash alone cannot certify equality. An alternative would need exact collision resolution and a measured advantage over this baseline.

## Reproduce

After `make reference`, use `make projection-test` to check the fixtures and prime.50. It also checks synthetic alpha renaming, shadowing, binder type differences, capture, shared bodies and intentionally unequal singleton sets. With the recorded first segment and the output of [the pruning benchmark](../segment.sh) available, run `CPU=18 make projection-benchmark`. The output is `build/projection.json`. This requires GCC, Python 3.11 or later, and Linux x86-64.

## Machine-code comparison on the same lists

`CPU=19 make projection-merge` reruns extraction and checks the four binary operations with the [71-byte x86 routine](../../src/merge.S). The executable's extracted bytes must equal the object loaded by HOL Light, SHA-256 `9cb8f0f434b7290aca917a5ee0faca86e2ba7d46ac65b2c19a835e06a463fe16`. Each parent's hypotheses and the proposed set are sorted projection IDs terminated by UINT32_MAX. The harness also replaces the first word of each proposed list with zero and requires rejection. Zero never represents a term. The ordinary C merge runs on the original data as a cross-check.

| Input | E | P | V | Z | Accepted | Mutations rejected |
|---|---:|---:|---:|---:|---:|---:|
| prime.50 | 20,238 | 23,535 | 4,943 | 7,879 | 56,595 | 56,595 |
| Fermat segment 1 | 2,129,839 | 2,367,300 | 449,925 | 1,537,398 | 6,484,462 | 6,484,462 |
| Segment 1 pruned | 1,388,806 | 1,704,086 | 385,850 | 691,911 | 4,170,653 | 4,170,653 |

[HT_MERGE_SUBROUTINE](../../proof/merge_set.ml) covers the assembly comparison. Extraction, projection and sorting in this harness are unverified. These counts measure hypothesis checks, with no machine verification of conclusions. The timings above precede the extra assembly pass.

## Differential check of the assembly

`CPU=18 make projection-diff` prepares the same three extracts and compares
the 744-byte assembly implementation in `src/project.S` with C in skip
mode. It checks all named slots, all intermediate projected keys and the
free-variable masks. The harness compares the linked sections byte for
byte with the build objects. It uses opaque exact IDs for all extracted
constants, including defined constants beyond the current proof fragment.
The assembly uses the low five bits of the named variable ID as its mask
index. This can change the number of visits without changing a key.

One single-core run gave the following results. The clock covers the
assembly call after the named dictionary is built, including demand
paging of the projection tables. The C differential check and the input
decoder are outside the clock.

| Extract | Matched slots | Matched nodes | Work units spent | Seconds |
|---|---:|---:|---:|---:|
| prime.50 | 176,338 | 198,228 | 68,323 | 0.140 |
| first Fermat segment | 20,114,456 | 23,525,484 | 12,472,379 | 2.957 |
| pruned first segment | 12,852,049 | 15,604,589 | 9,172,369 | 1.718 |

A work unit is one visit to a node whose mask bit is set. The caller
supplies a work budget and a projected-node capacity, and the assembly
allows 1,024 nested compound calls. Exceeding any limit can cause a
rejection. The caller must bound the requested named ID, supply a
valid named dictionary and size the one-based cache and mask
arrays to include the last ID. The loop checks that neither child is a forward reference. The [machine proof](../../proof/project_return.ml) covers this routine
for valid named entries in the pure fragment. The cached U/R/B checker uses the same routine. These timings do not cover proof replay.

## Walking the original hypothesis lists

`make projection-order` tries a read-only walk over the three sequences
before the sorting pass. The pinned verifier checks strict alpha ordering
in `tag_t` before extraction. It records the original wire order. Drop each
opposite conclusion on Z, consume all parent heads matching the next
claimed key, and require at least one match and simultaneous exhaustion.
F uses the same parent twice for this experiment. Distinctness and Boolean
types require their own checks. Success witnesses equality as sets without
assuming any ordering on the input. This can reject reordered sets that
the reference relation accepts.

| Extract | E | P | V | Z | F | Walk failures |
|---|---:|---:|---:|---:|---:|---:|
| prime.50 | 20,238 | 23,535 | 4,943 | 7,879 | 3,308 | 0 |
| first Fermat segment | 2,129,839 | 2,367,300 | 449,925 | 1,537,398 | 451,569 | 0 |
| pruned first segment | 1,388,806 | 1,704,086 | 385,850 | 691,911 | 292,444 | 0 |

[Widths](widths.json) show 3,267,986 empty and 1,984,907 singleton
results among the first segment's 6,484,462 binary inferences. The largest
claim had 74 hypotheses. The comparison bound counts a simpler alternative
with nested membership scans in both directions plus pairwise distinctness.
No width bound follows for other traces.

[The 136-byte x86 loop](../../src/weave.S) implements the binary walk on
archived slot numbers. [HT_WEAVE_SUBROUTINE](../../proof/weave_set.ml)
proves termination and set equality on success, given the three finite
intervals. Each back edge consumes at least one parent element. The
private calling convention uses RBP, R14 and R15 as additional registers.
`make test` checks the linked section byte for byte and tests all triples
of sequences of length at most three over four keys with 25 pairs of
deletion choices. Among 15,353,125 calls all 130,633 successes agreed
with the set oracle. On strictly ordered inputs both verdicts agreed.
The test includes different slots projecting to the same key and places
a guard page at each endpoint. The loop alone need not reject duplicates.

## Checking the complete hypothesis path

`CPU=18 make projection-sets` exercises the [381-byte assembly
path](../../proof/sets.ml) with the actual hypothesis order and projected
IDs. It uses synthetic typed slots and a Boolean type record, since the
extract contains terms and claims without the type dictionary. For every
nonempty result the test also changes the first hypothesis type ID to
a non-Boolean one. For every result of length at least two it separately
repeats the first hypothesis in place of the second. It restores each
mutation before processing the next claim.

| Extract | Accepted binary cases | Wrong types rejected | Duplicates rejected |
|---|---:|---:|---:|
| prime.50 | 56,595 | 22,021 | 5,939 |
| first Fermat segment | 6,484,462 | 3,216,476 | 1,231,569 |
| pruned first segment | 4,170,653 | 1,970,965 | 964,702 |

`HT_RANGE` connects the verifier's own archive invariant to the three
intervals. `HT_SETS_RUN` covers the load of the candidate interval,
Boolean type and pairwise distinctness loop, setup of both parent
intervals and deletion keys, and the forward walk through return.
Successful return implies `ht_emit_claim` given an already checked
conclusion. These runs do not check rule-specific conclusions. A
reordering can cause rejection. The distinctness check is quadratic
in the claimed width and uses no temporary arrays.

## Abstraction side conditions

`CPU=18 make projection-visit` replays the free-variable side condition
of every F instruction. It runs the [140-byte x86 scan](../../src/visit.S)
on each parent list. The [harness](visit.h) uses C-interned named keys
and treats constants as opaque leaves. It adds the operand variable
as a final hypothesis in a second pass. Every original scan passed
and every perturbed scan rejected.

| Input | F instructions | Parent hypotheses | Rejected perturbations |
|---|---:|---:|---:|
| prime.50 | 3,308 | 726 | 3,308 |
| Fermat segment one | 451,569 | 128,646 | 451,569 |
| Pruned segment one | 292,444 | 108,787 | 292,444 |

The [instruction tests](../../tests/visit.c) include both directions of
shadowing and the two resource limits. A scan rejects if it needs
more than 6,144 pending siblings or 16,777,216 visits across the list.
The [tree proof](../../proof/visit_tree.ml) covers descent and return
from one root, including the preservation of pending siblings.
This experiment measures the side condition independently of the
equation and hypothesis comparisons.

## Substitution on projections

`CPU=18 make projection-inst` runs the [C comparison](inst.h) on
accepted inputs. The [extractor](operands.c) takes S and T operands
before duplicate elimination, interns exact symbol names independently
of types, and exports type constructors and their children. The checker
compares each source directly to the claimed projection. Bound indices
stay fixed. An S replacement is a single projection ID lookup, including
under binders. T compares the type images of free variables, constants
and binders. Neither walk constructs a substituted term.

The hypothesis comparison searches for an image for each source and
marks each destination reached. It requires full coverage and allows
several sources to match one destination. The separate projection test
checks destination uniqueness. On the first cut S had 71 repeated
sources in its operand lists, 11,095 claims with reordered hypotheses
at equal width, and 53 with a smaller result set. It needed at most
30 pairs, 11 source hypotheses and 15 pending application siblings.
The first occurrence of a source determines the image.

| Input | S | T | Comparison (s) | With extra type filter (s) |
|---|---:|---:|---:|---:|
| prime.50 | 22,932 | 373 | 0.00258 | 0.00331 |
| Fermat segment one | 2,650,301 | 74,713 | 0.50767 | 0.64633 |
| Pruned segment one | 1,685,456 | 45,928 | 0.33512 | 0.42825 |

[Five alternating samples per configuration](inst.json), one core,
other cores active. Both versions use the existing S filter. The
additional T filter costs a word per projected node and includes a
separate pass to initialize it. A separate untimed run per configuration
also substitutes a different ID for every expected conclusion. All
originals matched and every mutation failed. The S and T totals are
checked independently against the raw line tags. Timings cover scanning
claims, resolving operands, matching conclusions and hypothesis sets,
including any filter construction. They exclude parsing, checking that
operand types are legal, projection, destination uniqueness and other
rules. These are component timings for an unverified experiment.

### Assembly comparison for S

`CPU=18 make projection-smatch` compares the [254-byte routine](../../src/smatch.S)
to the C result for each S conclusion and each attempted hypothesis
match. The assembly uses the low five bits of a variable's named ID in
its filter. The C prototype uses a hash of the projection ID. Both
versions agreed, including on the extra incorrect conclusion per S.

| Input | Equal | Unequal |
|---|---:|---:|
| prime.50 | 33,823 | 24,017 |
| Fermat segment one | 3,874,210 | 2,718,998 |
| Pruned segment one | 2,535,195 | 1,751,121 |

This checks one pair of projected terms at a time. The harness supplies
projected nodes, masks, validated bindings and control over hypothesis
matching. `make test` also exercises collisions, binding, repeated
sources, simultaneous substitution, and exhaustion of fuel or scratch.

### Checking both inclusions after S

`CPU=18 make projection-sclaim` runs the [451-byte x86 comparison](../../src/sclaim.S).
It checks the conclusion and uses the same [search](../../src/scover.S)
in both directions. Each pass looks for an image witness for every
hypothesis in one list. The work is quadratic in the worst case.
The [harness](sclaim.h) supplies the original hypothesis order, decoded
pairs, two cell ranges, synthetic named slots and projected records.
It repeats comparisons with one omitted hypothesis whenever possible
and with one extra, distinct projected hypothesis. The conclusion
remains unchanged during these mutations.

| Input | Matched claims | Rejected omissions | Rejected additions |
|---|---:|---:|---:|
| prime.50 | 22,932 | 10,161 | 22,932 |
| Fermat segment one | 2,650,301 | 1,174,910 | 2,650,301 |
| Pruned segment one | 1,685,456 | 802,962 | 1,685,456 |

The [small tests](../../tests/sclaim.c) include a reversed list of 84
hypotheses and many-to-one substitution. Repeating an existing hypothesis
preserves the set and is accepted by this component. The separate
uniqueness and Boolean checks are necessary before publishing a claim.

## Transparent huge pages on segment one

This [experiment](pages.py) uses the complete unpruned first segment's
[extracted](extract.py) graph, including 20,114,456 term slots and
23,525,484 projected nodes. It runs two timed phases of the differential
test on one CPU. The first builds the named dictionary using the
77-byte interner. The second runs the 744-byte projection. Both sections
occur byte for byte in the adaptive checker. The harness checks every
projected slot, key and mask. Both dictionaries here use 24-bit indexing.

Only the backing policy on the 128 MiB array of chain heads changes.
[The harness](pages.h) gives each array its own aligned, anonymous
mapping. It reads AnonHugePages from the mapping's entry in
`/proc/self/smaps` after timing. Faults cover all allocations touched
during that phase. Mapping setup, extraction and the reference traversal
are outside both timers. These measurements do not check a complete
proof or isolate the cost of TLB misses.

| Advice | Huge backing per array | Named s | Named minor faults | Projection s | Projection minor faults |
| --- | ---: | ---: | ---: | ---: | ---: |
| NOHUGEPAGE | 0 | 1.670 | 174,202 | 2.744 | 200,049 |
| NORMAL | 0 | 1.666 | 174,202 | 2.758 | 200,049 |
| HUGEPAGE | 128 MiB | 1.471 | 108,794 | 2.472 | 134,641 |

[Raw samples, counts and hashes](pages.json) give five fresh processes
per policy after one warm-up each. Policy order rotates. CPU 18 was
pinned and other cores were busy. Relative to NORMAL, medians fell by
11.7% and 10.4%. Both fault counts fell by 65,408. Large mappings might
waste resident memory for small inputs. This experiment leaves the
default adapter unchanged.

With the first segment available and the reference tools installed, run

```sh
make build/project-diff
python3 benchmark/projection/extract.py build/flt/run/seg.0001.50
CPU=18 python3 benchmark/projection/pages.py >build/pages.json
```
