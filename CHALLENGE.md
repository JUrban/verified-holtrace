# Shorten the proof of Fermat’s Last Theorem

The score is the **number of theorem claims** in a complete HOLTrace 1
file accepted from the beginning by the [released checker](README.md#try-it-yourself).
Lower is better. The original [project specification](HANDOFF.md)
remains the reference for checker verification.

**Shortest proof in this repository** · [Download `fermat-sparse.50.zst`](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
or [check it without HOL Light](README.md#try-it-yourself). Its
[52,629,113 claims](benchmark/challenge-sparse.json) are 52.00% fewer
than in the original pruned proof. The [checker comparison](RESULTS.md#published-fermat-certificate)
times two programs on this file. The [shortening study](#the-30-second-run)
below times two proofs on the same program.

The rules follow the Micromath four-color work. Mirek Olšák's
[proof minimization contest](https://git.olsak.net/mirek/Micromath/src/branch/four-color/optimization-challenges)
runs the same kind of challenge for Micromath proofs of the
Cantor–Bernstein, Jordan curve and four-color theorems.

## Fixed task and checkers

* Use the `fermat` task, with the [independent closed statement](proof/plain_fermat.ml),
  eta, choice and infinity, and [26 required declarations](proof/typed_pins.ml).
  The checker validates the remaining definitions and type definitions
  in the trace. No imports, cached theorem tables or extra axioms.
* Use `build/verified-holtrace` from `make checker`. The proof covers
  its 26,621-byte `.ht_start` section, SHA-256
  `a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f`.
  Use the same executable for the candidate and control. The
  [scorer](benchmark/challenge.py) extracts this section from the ELF,
  checks it against the release and records both executable hashes.
* Bernstein’s unmodified `holtrace-verify` must also accept the same
  bytes. Count the `t` records, reported as `thms`. The inference count
  can differ because a constant declaration can lack a theorem record.
  The fixed x86 task checks which theorem the proof establishes.
* Producers are untrusted. Change derived rules, tactics, mathematical
  arguments, proof sharing, layout or postprocessing. Include a command
  to reproduce the whole file, starting from the documented inputs.
  Charge all new supporting lemmas to the final score. Standalone
  savings can overlap, so measure each combination after pruning.
* Report size in bytes, SHA-256, elapsed seconds and peak RSS for both
  programs. Time fresh processes serially on one CPU with warm input,
  including startup, allocation, input and exit. Generate the proof
  outside the timer. Keep the original pruned file as the control.
  Compare independently proved checker changes on a fixed file in a
  separate experiment.

## Reproduction

To run the checker on the published proof, follow the
[download instructions](README.md#try-it-yourself). We compressed the
file with `zstd -T4 -6 -c build/fermat-sparse.50` using zstd 1.5.5.
The score and timings refer to the uncompressed bytes.

To regenerate the proof, start with [setup](REPRODUCE.md#build-and-prove-the-checker) and the [single-file FLT
proof](REPRODUCE.md#single-file-conversion) through `make prune-fermat`.
Choose an available CPU in place of 17.

```sh
CPU=17 make challenge-sparse
taskset -c 17 build/verified-holtrace --huge-pages fermat build/fermat-sparse.50
```

The first command produces `build/fermat-sparse.50`. It builds missing stages in
order and checks each new certificate and the original control with
both programs. Each target can also be run separately. A matching
cached file skips generation. The checkers always start from scratch.
An existing file with the wrong digest stops the run. Use `FRESH=1`
to rerun the chosen stage even with a cached file. The second command
runs the same verifier on the same bytes with huge pages requested.

| Make target | Result under `build/` | Work before checking | Extra temporary space |
|---|---|---|---:|
| `challenge` | `fermat-norms.50` | [Seven reductions](benchmark/REDUCTIONS.md), HOL Light norm proofs, join and prune | 7 GB |
| `challenge-shared` | `fermat-shared.50` | Find substitutions and [share proofs](#sharing-derivations) | 5 GB |
| `challenge-lifted` | `fermat-lifted.50` | Two rounds of [lemma synthesis](#learning-lemmas-from-repeated-proofs) | 4.2 GB |
| `challenge-merged` | `fermat-merged.50` | [Merge repeated proofs and prune](#merging-the-learned-proofs) | 4.2 GB |
| `challenge-sparse` | `fermat-sparse.50` | [Place variable declarations](#variable-placement) | 2.1 GB |

Allow room for the reduction stages and retained certificates as well.
The substitution search and shared proofs take about 15 minutes on this
host. Proof generation is outside the checking times. The launcher
reserves much more virtual address space than its peak resident set.

To score another candidate, first run `make checker build/measure`.

```sh
CPU=17 python3 benchmark/challenge.py --control build/fermat-pruned.50
CPU=17 python3 benchmark/challenge.py --reverse path/to/candidate.50
```

Each command runs both checkers once. Inspect the reported program
hashes, host, CPU, input hash and verdicts together. A single pair
is a measurement of that run. Use repeated alternating pairs for
claims about small timing differences.

## Measurements

CPU 17, Intel Xeon Platinum 8173M, warm local input, no page advice.
Each row reports one pair. The control ran C first and the candidates
ran x86 first. Earlier runs shared the host with proof production.
We waited for those jobs to finish before the sparse pair. The
[five-pair release study](RESULTS.md#combined-checker-without-page-advice)
compares the two checkers on the original control. For the published
file, use the [four-pair studies](RESULTS.md#published-fermat-certificate)
with and without huge-page requests.

| Certificate | Claims | Bytes | x86 s | C s | x86 peak KiB | C peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| [Original pruned](benchmark/challenge-control.json) | 109,639,392 | 3,915,837,298 | 69.11 | 126.48 | 21,136,696 | 23,052,332 |
| [Seven reductions](benchmark/challenge-data.json) | 80,136,980 | 3,072,656,638 | 60.12 | 109.00 | 17,672,768 | 19,585,708 |
| [New norm proofs](benchmark/challenge-norms.json) | 63,586,720 | 2,331,882,523 | 45.27 | 87.29 | 13,871,916 | 14,965,036 |
| [Shared lemmas](benchmark/challenge-shared.json) | 57,093,297 | 2,137,835,746 | 40.37 | 81.62 | 12,432,944 | 13,383,596 |
| [Learned lemmas](benchmark/challenge-lifted.json) | 53,023,789 | 2,050,797,664 | 41.08 | 80.18 | 11,960,748 | 12,984,876 |
| [Merged](benchmark/challenge-merged.json) | **52,629,113** | 2,021,240,793 | 40.10 | 80.83 | 11,909,736 | 12,849,580 |
| [Same claims, sparse placement](benchmark/challenge-sparse.json) | **52,629,113** | 2,032,863,302 | 37.09 | 75.84 | 11,943,744 | 12,863,916 |

The [control recorded during the two lemma experiments](benchmark/challenge-share-control.json)
took 70.57 s on x86 and 135.66 s in C. Two layouts tie on claims. The merged file
is smaller, while sparse had the lower x86 time. Host load also changed.
Single pairs cannot establish their speed ranking.

A [repeat run](benchmark/challenge-repeat.json) of `CPU=17 make challenge`
reused the certificates and checked both again from the beginning.
The release and C took 69.39 s and 132.40 s on the control, then
42.58 s and 86.79 s on the norm proof. Peak RSS was unchanged.

The norm certificate’s SHA-256 is
`cd777eb24a19164b28c9461f4c633e845697fedf426f24d478046d33e8f64da7`.
An initial test with a 28 GiB virtual-address limit exited with status
111 during allocation. The table uses the normal launcher settings
for all three files. The checkers and measurement harness used no
precomputed mathematical results.

The [first seven reductions](benchmark/REDUCTIONS.md) use the existing
proof stream. [Source attribution](benchmark/PRODUCER.md) identifies
the cost of the cyclotomic class number proof within that stream.

## The 30-second run

The previous norm proof contains 63,586,720 claims. Sharing and
merging lemmas removed **10,957,607 claims** (17.23%). Sparse placement
changes the numbering of expressions and adds spacing declarations.
It leaves the 52,629,113 claims unchanged. The savings below combine
proof shortening and placement. To isolate the effect of placement
on binder visits, compare [merged and sparse](#variable-placement) at
the same claim count.

The released checker ran on CPU 17. Each process started from the
beginning of a warm file, with the original goal, axioms and pins.
We waited for proof production to finish before these series.
Each series alternated the order of the two files across four pairs.
The sparse proof won all eight pairs.

| Page policy and records | Norm proof median | Sparse proof median | Median time saved within pairs |
|---|---:|---:|---:|
| [No advice](benchmark/layout-baseline-plain.json) | 42.50 s | 37.30 s | 12.2% |
| [Huge pages requested](benchmark/layout-baseline-huge.json) | 34.23 s | **29.99 s** | 12.4% |

The 30-second result uses `--huge-pages`. The shorter proof ranged from
**29.86 to 30.04 seconds** in that series. At 24 seconds, more than
99.99% of anonymous resident memory was backed by huge pages in each
process in that series, versus zero in the series without page advice.
Huge-page availability varies by host and over time. Comparing the old
42–45 s runs directly to 29.99 s would include the change in page policy.

| Wall seconds on one core | Pair 1 | Pair 2 | Pair 3 | Pair 4 |
|---|---:|---:|---:|---:|
| Norm proof, no advice | 42.47 | 42.46 | 42.61 | 42.53 |
| Sparse proof, no advice | 37.29 | 37.26 | 37.31 | 37.38 |
| Norm proof, huge pages | 34.27 | 34.19 | 34.16 | 34.43 |
| Sparse proof, huge pages | 30.01 | 29.97 | 30.04 | 29.86 |

```sh
CPU=17 python3 benchmark/layout_time.py --baseline
CPU=17 python3 benchmark/layout_time.py --baseline --plain
```

## Variable placement

The checker keeps a 32-bit summary of the free variables that can
occur in each expression. When it sees a binder, it checks one bit
to skip irrelevant subexpressions. If two variables use the same bit,
the checker may have to visit a large expression to establish that
the bound variable is absent.

The [offline producer](benchmark/palette.hpp) estimates how often
variables compete for the same bit. For each expression it keeps at
most six variables with approximate occurrence counts. At a binder
it records a conflict between the bound variable and each of the
others in the body. It assigns slots for the busiest variables first
and avoids conflicts with those slots when numbering the rest.
The sparse variant reserves a specific bit only at a total conflict
weight of at least 2,048 or when a single bit remains available.

All three versions have 52,629,113 claims. The [profiling adapter](benchmark/typed-profile.py)
checks the machine-code image against the release. Its counts include
all declarations written for spacing. The timings below use the
ordinary released program.

| Layout and profile | Bytes | Padding declarations | Binder visits | Projection dictionary entries |
|---|---:|---:|---:|---:|
| [Merged](benchmark/typed-combined-profile-merged.json) | 2,021,240,793 | 546,529 | 225,589,321 | 111,989,349 |
| [Palette](benchmark/typed-combined-profile-palette.json) | 2,048,368,039 | 1,898,441 | 157,117,060 | 112,031,059 |
| [Sparse](benchmark/typed-combined-profile-sparse.json) | 2,032,863,302 | 776,409 | 159,312,892 | 111,996,179 |

Going from merged to sparse reduced binder visits by **29.4%** at
the cost of 229,880 extra padding declarations. A visit counts work
inside the binder routine. It measures neither elapsed time nor claims.

The [two alternating pairs](benchmark/layout-huge.json) on CPU 17
with `--huge-pages` gave **29.81 and 29.83 s** for sparse, **30.14
and 30.00 s** for palette. At 24 s, over 99.99% of anonymous resident
memory was backed by huge pages in all four processes. A few tenths
of a second in a short series is weak evidence of a speed difference.
Sparse keeps 96.8% of the reduction in binder visits with about one
sixth as many extra declarations. Both checkers accepted both layouts.
Regenerating the sparse file from the merged proof gave identical bytes.
Its SHA-256 is
`edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac`.

After `make challenge-merged` the [timing script](benchmark/layout_time.py)
generates missing layouts and checks their digests. It launches a new
process for every check, reads memory coverage once, and checks file
and executable hashes after the series. Use
`CPU=17 PROFILE_PROOF=sparse make profile-checker` to repeat the count audit. The other profile
names are `merged` and `palette`.

```sh
CPU=17 python3 benchmark/layout_time.py
```

## Merging the learned proofs

Generalizing different proofs separately can introduce repeated
sequents. Reapply [hypothesis reduction](benchmark/subsume.hpp), then
[merge proofs](benchmark/merge.hpp) with identical conclusions and
hypothesis lists. Compare the entire named sequent after hashing.
This found 289,788 repetitions. Applying local shortcuts and pruning
the combined proof saved 394,676 claims in total. The output was
regenerated byte for byte. Its SHA-256 is
`58cdae12d77c301bc219af6a37c81385f290f0b2a3ff925646022ae6daf1f42e`.

## Learning lemmas from repeated proofs

Suppose several derivations extract the second component of a conjunction
and then the first component of the result. The producer can prove
`p ∧ (q ∧ r) ⊢ q` once, then recover each concrete result by substituting
for `p`, `q` and `r`. The checks still use only primitive instructions.

The [lemma producer](benchmark/lift.hpp) examines small proofs with at
most one hypothesis per step. It marks the parts of each expression
that the inference rules inspect. It can replace an uninspected term
with a variable of the same type, using the same variable everywhere
that term occurs. It avoids descent under binders. It groups candidates
by the resulting sequent and estimates whether the saving across
multiple uses covers the lemma. Before reusing a lemma it compares
the entire generalized sequent. It writes the proof of the lemma
and each instantiation into the file and prunes again.

The first round produced **53,627,161** claims. Running the same pass
again with fresh names produced **53,023,789**, saving 4,069,508 claims
in all. Both programs checked both files. Regenerating each round also
gave identical bytes. The two SHA-256 digests in order are
`66766aefdf4ce63b0a5aa6e6f599e2e8897df66d837f0203a91116957fa0eb47`
and `83590c55a0e4680af4f9d010abd831ea2b5869c18a381b8b95363ed6e0b75743`.

## Sharing derivations

The [producer](benchmark/shared_proof.py) starts at the 63,586,720-claim
norm proof. It uses the original proof language throughout.

1. Look for polymorphic instances and [substitute types](benchmark/poly.hpp).
   Then use [local shortcuts](benchmark/shortcuts.hpp), including the
   deduction from proofs of `p` and `T` to a proof of `p = T`.
2. Index earlier conclusions in a [discrimination tree](benchmark/pattern.hpp).
   A pattern variable can match an entire term. Check the named binders
   and hypotheses before replacing a derivation by one substitution.
   Search has limits on depth and branching, so valid opportunities can
   be missed. After pruning there are 60,619,271 claims.
3. [Prove symmetry and implication lemmas](benchmark/schemes.hpp).
   For example, from a theorem `A ⇒ B` derive `A ⊢ B` once. Subsequent
   instances can substitute in that open theorem and discharge the
   instantiated assumption with ordinary primitive rules. Retain the
   old proof if a bound-variable rename makes a discharge uncertain.
   The final count includes every surviving lemma and its proof.
4. [Write only reachable derivations](benchmark/native.hpp), retaining
   the declarations, type witnesses and axioms. As in the
   [partitioned layout](RESULTS.md#partitioned-atomic-proof), insert
   unused variable declarations to separate variable and constant bits
   in the checker’s lookup masks. The 545,697 padding declarations count
   towards the bytes and time.

The shared proof’s SHA-256 is
`d91d3d6be4d6032cad6270b65a1077bae1fd45c47a4e41f39678c1cb580d5113`.
The checker reads no index, hint or prior state.

## Reproving the cyclotomic norms

Reproving the 62 identities saved 16,550,260 claims after the first seven
passes. Three runs on the same host started from the same seven-pass proof
and produced identical complete proof files. The third used the
instrumented pruner to reproduce the claim map as well.

The [original proof](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/FLT/cyclotomic_class.ml#L593-L644)
uses `RING_RULE` to prove a product of twelve conjugates has the
specified norm. We keep all 62 witnesses, the bound of 5,950, the prime
enumeration and the Galois argument. The change is confined to the
universal ring identities inside `RING_RULE`.

In the universal ring subproof the carrier is the whole type and the
antecedent is $1+x+\cdots+x^{12}=0$. Multiplying by $x-1$ gives
$x^{13}=1$. The [new HOL Light code](scripts/norms.ml) proves the
period and memoizes proofs of $x^n=x^{n\bmod 13}$. It reduces exponents
in each factor, multiplies two reduced polynomials, normalizes, reduces
powers once more and normalizes again. Each intermediate product thus
has degree at most 24 before reduction and at most 12 afterwards.
The original universal ring procedure proves the final, small identity.
The result has the original unreduced left side, including association,
coefficient zeros and variable names.

The [producer](scripts/norms.py) builds the needed prefix of HOL Light’s
ring library in a private copy and extracts the universal ring procedure
from the pinned source. Each of the 62 results has one hypothesis about
the carrier. The [joiner](benchmark/join-fermat.cpp) redirects uses only
when both the conclusion and that hypothesis match in a shared dictionary
of typed, named terms. The surrounding FLT proof handles the carrier
hypothesis as before. No open hypothesis is exported from the final
theorem. The auxiliary input to the join is itself a derivation.

To merge two load orders the [driver](benchmark/norm_proof.py) keeps
the defining theorem of `ARB` available and consistently renames the
fresh type variables inferred in `ring_sub` and `ring_pow`. This avoids
a spurious difference in declaration equations. The join can change
the order of declarations. The resulting standalone proof is subject
to the original checker, including the original 26 pins.

### Accounting for shared work

[Per-prime costs](benchmark/norm-cost.json) use zero-based theorem slots.
The [dependency pass](benchmark/sequents.cpp) walks backwards, tracking
one bit per selected root plus a bit for outside uses. Keep other
exports, axioms, definitions and type witnesses live. Count a claim used
only by one selected proof as private, a claim used by several of them
once as shared, and leave anything also used elsewhere out of the saving.

| Claims | Previous FLT proof | Standalone replacement proof |
|---|---:|---:|
| Private to individual norm identities | 16,583,192 | 854,191 |
| Shared by several identities only | 1,010,987 | 108,482 |
| Other claims | 62,542,801 | 81,733 |
| Total | 80,136,980 | 1,044,406 |

These columns have different scopes. The last row of the first column
is the full previous proof. The second column includes the supporting
library for the new lemmas. Redirecting the roots also lets pruning
remove other work, including repeated declarations. The score comes
from the final file alone.

### Where the remaining claims come from

The [updated file counts](benchmark/fermat-norm-files.tsv) track the
62,542,314 surviving slots from the previous proof. The new 1,044,406
slots get their own row. The original `FLT/cyclotomic_class.ml`
contribution fell from 18,892,020 to 1,302,053 claims. After it,
the largest original files are `Elliptic/ecthreefive.ml` (1,143,556)
and `Library/ringtheory.ml` (1,027,034). The [rule counts](benchmark/PRODUCER.md#what-remains-after-the-norm-replacement)
track which surviving substitutions were introduced by rewriting
other rules.

The [phrase boundaries](benchmark/PRODUCER.md#bounding-a-single-named-theorem)
put 845,101 to 854,094 of the surviving original slots inside
`CYCLOTOMIC_FIELD_PID_13`. Charging **all** the new claims to this
theorem, including the supporting library, gives 1,889,507 to
1,898,500 claims, or **2.97–2.99%** of the whole proof.

After `make challenge` and the [original attribution run](benchmark/PRODUCER.md#reproduction),
run `CPU=17 make attribute-norms` once to rebuild the norm proofs, join
them, check the pruned bytes and record `build/attribution/norms.map`.
The joiner identifies 115 coalesced claims so that each original slot
has an entry in the map. Rerun `python3 benchmark/attribution.py --norms`
to use the saved map. Add `--pid` for the phrase bounds if the export
has the two timed markers. The checker reads none of this profiling data.
