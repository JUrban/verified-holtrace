# Which HOL Light proofs are worth regenerating?

One top-level theorem, `CYCLOTOMIC_FIELD_PID_13`, accounts for about
**22.7% of the surviving claims** in the [81,168,680-claim FLT proof](REDUCTIONS.md).
[Reproving its 62 norm identities](../CHALLENGE.md#reproving-the-cyclotomic-norms)
subsequently brought FLT down to **63,586,720 claims**. The
[updated counts](fermat-norm-files.tsv) place the theorem at about
3% of the new file, including the entire replacement library.

A separate controlled test on `ONE_OR_PRIME` saved **5.75% of claims**
even after applying the seven existing reductions to both producers.
All experiments use the released checker unchanged.

## Where the FLT slots come from

[All files, stages and rule counts](fermat-files.tsv) ·
[Attribution code](attribution.py) · [Pruner instrumentation](retained.c)

| Source in the export | Joined | Pruned | Atomic substitution | Compound substitution |
|---|---:|---:|---:|---:|
| FLT/cyclotomic_class.ml | 20,585,412 | 20,519,483 | 18,892,787 | 18,892,020 |
| Elliptic/ecthreefive.ml | 1,282,391 | 1,229,521 | 1,145,847 | 1,143,556 |
| Library/ringtheory.ml | 3,148,869 | 1,363,143 | 1,034,675 | 1,027,307 |
| All files and final copy | 207,386,250 | 109,639,392 | 81,168,680 | 80,136,980 |

The [joiner](join-fermat.cpp) records the cumulative byte offset of
every retained `t` in the twenty cuts. Resolved imports and repeated
declarations leave no new slot. One synthetic final `INST` gets its own
row. The exporter's nested file markers give the innermost active
load when each slot was emitted. We preserve claim order through each
rewrite and follow the original pruner’s selection at each stage. The
diagnostic checks every selected output index against the pruner’s
renumbering. We reproduced the joined file and all eight pruning
outputs and compared each with the previously checked certificate
byte for byte.

When a rewrite changes the inference at a slot, its file stays the same
and its opcode can change. Columns such as `atoms_E` count the **current**
opcode in that certificate. A file can use earlier lemmas, call tactics
defined elsewhere and pay for cut handling. The counts measure work
emitted during that load, excluding nested loads. They do not charge
the full dependency graph to each theorem.

After atomic substitution, cyclotomic_class.ml alone accounts for
7,094,765 of 19,418,030 application congruences (36.5%), 5,418,920
term instantiations and 4,414,596 transitivity steps. These totals
suggest inspecting its generated calculations before trying to
optimize all congruence chains uniformly.

### Bounding a single named theorem

The [last two bindings in the source](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/FLT/cyclotomic_class.ml#L807-L873)
are the results for 11 and 13. In this run the
[export hook](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/holtrace/trace_fermat.ml#L67-L86)
logged consecutive phrase counts 61,885 and 61,886 immediately
after them. It divides offsets by 1,000,000 with integer truncation.
After the result for 11, the total was 3,235 MB and cut 11 was at
166 MB. The preceding cuts total 3,068,520,623 bytes. Intersecting
the two ranges puts the start of the final phrase in
[3,235,000,000, 3,235,520,623). The file ends at 4,042,960,416.
Count slots on both sides of the uncertain interval to get bounds.

| Certificate | Minimum | Maximum |
|---|---:|---:|
| Pruned | 20,006,089 | 20,018,530 |
| Atomic | 18,435,114 | 18,444,135 |
| Compound | 18,434,821 | 18,443,814 |

The [PID rule](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/FLT/cyclotomic_class.ml#L776-L797)
proves a Hermite bound, enumerates primes and checks 62 certificates
for the case of 13. The [certificate rule](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/FLT/cyclotomic_class.ml#L593-L644)
expands a norm and calls `RING_RULE`. The log alone cannot separate
these costs. The [dependency analysis](../CHALLENGE.md#accounting-for-shared-work)
identifies 17,594,179 claims used exclusively by the original ring
subproofs in the compound certificate.

### What remains after the norm replacement

[All files and primitive rules](fermat-norm-files.tsv) ·
[Original and final rules at surviving slots](fermat-norm-history.json)

The three most frequent rules now account for 73.47% of all
63,586,720 claims. The table counts a slot under the rule that
actually produces it in each file.

| HOL Light primitive | After compound substitution | After reproving norms | Of which in the new library |
|---|---:|---:|---:|
| `INST` (S) | 22,329,146 | 17,531,185 | 285,392 |
| `EQ_MP` (P) | 17,490,290 | 16,309,036 | 84,825 |
| `MK_COMB` (E) | 19,214,158 | 12,873,889 | 382,333 |
| `TRANS` (V) | 8,073,163 | 4,103,679 | 239,232 |

Follow the selection maps from the original pruned file to identify
each surviving claim’s earlier rule. The 17,531,185 substitutions
include 15,384,787 surviving S slots, 1,861,006 slots that used to
have another opcode and 285,392 new claims. A slot can retain its
opcode even if a rewrite changed its operands. Counting substitutions
alone would overstate what optimizing the original `INST` calls could
save. The diagnostic extracts opcodes directly from the final file and
checks the entire suffix against the selected compound proof.

Excluding the new library and the synthetic final copy, 2,978 source
files contributed 62,542,313 claims. The ten largest account for 12.70%.
It takes 219 files, in descending order, to reach half. This makes
common derived rules across files a promising target for the next
producer study. Direct caller attribution still covers only the
[initial segment](#linking-the-pilot-to-flt).

## Changing the producer

[Generator](../scripts/producer.py) · [Measurement](production.py) ·
[All counts, digests and verdicts](producer-prime.json)

These runs use the same cut exporter as the Fermat run, stopping after
`ONE_OR_PRIME`. The baseline before naming the result matches the first
19,347,727 bytes of cut 1 exactly. The public `prime.50` has 91,068
claims and is a different control. All counts below use this freshly
generated baseline.

| Producer | Raw claims | Pruned | After seven passes | Final terms | Final bytes |
|---|---:|---:|---:|---:|---:|
| Baseline | 750,264 | 91,134 | 79,056 | 152,431 | 2,087,144 |
| SYM | 734,470 | 87,254 | 76,494 | 148,966 | 2,055,596 |
| SPEC | 732,475 | 88,637 | 77,287 | 149,045 | 2,043,194 |
| Both | 716,681 | 84,757 | 74,663 | 145,456 | 2,009,751 |
| SPEC with binder reuse | 728,587 | 87,921 | 77,136 | 148,092 | 2,034,773 |
| Both with binder reuse | 712,793 | 84,045 | 74,512 | 144,503 | 2,001,316 |

* `SYM` proves the polymorphic equivalence between `x = y` and
  `y = x` once. Each use instantiates its type and terms and applies
  equality modus ponens.
* `SPEC` keeps the universal as a hypothesis of its template. After
  substitution, deduction antisymmetry and equality modus ponens
  supply that hypothesis directly. This avoids constructing an
  implication and applying the derived `MP` rule.
* Binder reuse specializes at the bound variable first. The exporter
  shares this intermediate sequent across uses. A single term
  instantiation then supplies the actual argument. If the variable
  occurs free in any hypothesis, instantiation could change the
  context, so this path falls back to the direct rule.

The combined saving is 7,089 claims after pruning and 4,544 after
all seven passes. Only 151 of the latter come from adding binder
reuse to the two simpler changes. The final file shrank 4.11%.
The numbers come from generating each combination and following
dependencies through the whole proof.

Each raw export names the third-last claim. For an additional replay
of **all** raw work the harness appends a checked empty substitution
of that theorem, putting the desired conclusion last. The table
excludes this extra claim. Pruning reads the original named file.
Both the reference verifier and the x86 checker accepted the complete
copies, the pruned proofs and all intermediate rewrites and reductions.
A second generation reproduced all six raw files byte for byte.

The checker's `prime` task compares the conclusion and checks derivability
in the trace context. As a separate diagnostic we compared the ordered
theory updates across producers in a shared exact term dictionary.
All raw runs agreed on the three axioms, 182 constants and 12 type
definitions. All 48 pruned and reduced outputs agreed on the three
axioms, 82 constants and six type definitions. Witness proof IDs can
differ. The diagnostic adds no premise to machine soundness.

### Linking the pilot to FLT

The [OCaml recorder](../scripts/origin.ml) tags each emitted claim
with the executing top-level phrase and the phrase that supplied
the primitive function. It tracks references passed as values
and restores the previous tag on exceptions. It counts claims after
exporter sharing. A tuple binding is one phrase. These are two views
of the same slots, with no reconstruction of a full tactic call stack.

[Prefix counts by binding and source line](fermat-prefix.tsv) match
all 750,264 baseline slots against their byte positions in the joined
proof. Of those, 378,858 survive pruning for FLT, 320,953 survive
atomic substitution and 319,800 survive compound substitution.
For the 320,953 slots the largest direct sites are `MP` (43,575),
`AP_TERM` (42,594) and `INSTANTIATE` (23,561). This initial segment
covers less than 0.4% of the 81 million claims. In particular it
does not cover the cyclotomic calculation. File counts cover the
entire proof.

## Reproduction

After [setup](../REPRODUCE.md#build-and-prove-the-checker) with OCaml 4.14.1, choose a
local CPU. The first two commands need no FLT export.

```sh
CPU=18 make test-attribution test-reduce
CPU=18 make study-producer
```

The study reuses completed source runs from `build/producer-study`.
It always rechecks proofs and rebuilds all reductions. To regenerate
independently, run `python3 benchmark/production.py --dir build/second-study`
and compare stdout with `benchmark/producer-prime.json`.

After [generating the twenty cuts and pruned file](../REPRODUCE.md#fermat),
let the first command create `build/attribution`. The full command
reruns the join, the pruner and all seven reductions. Allow about
60 GB of additional disk space. Only the diagnostic files persist.

```sh
CPU=17 make attribute-fermat
CPU=18 make link-producer
python3 benchmark/attribution.py --pid >build/attribution/files.tsv
cmp build/attribution/files.tsv benchmark/fermat-files.tsv
```

The last two commands reuse existing maps. The optional `--pid` needs
the two timed memory markers, which can differ between hosts. Omit
it for file-level results alone. All attribution data are untrusted
and can be discarded before checking.

For the [norm replacement](../CHALLENGE.md#reproduction), run
`CPU=17 make attribute-norms` once after `make challenge` and
`make attribute-fermat`. Then `CPU=17 make norm-rule-history` checks
the rule changes and source counts against the published JSON. To
repeat the file comparison without rebuilding the proof, run
`python3 benchmark/attribution.py --norms | cmp - benchmark/fermat-norm-files.tsv`.
