# Verification status

This page separates the theorems proved in HOL Light from tests of
particular executions and open work. For a first check of Fermat’s Last
Theorem (FLT), [start with the published proof](README.md#try-it-yourself).

**Use `build/verified-holtrace`**, built by `make checker` and proved with `make prove-checker`. The optional `--huge-pages` flag uses the [same 26,621 bytes](RESULTS.md#combined-checker) from initializer to return. [Reproduction instructions](REPRODUCE.md#build-and-prove-the-checker) include the proof and executable checks.

## Mission status

The released checker **exceeded the C performance target** on the
original pruned FLT certificate, one core and warm input. The median
paired wall-time ratio was [0.534 against unmodified C](RESULTS.md#combined-checker-without-page-advice)
without page advice and [0.460 against a preallocating C build](RESULTS.md#combined-checker-with-huge-pages)
when both requested huge pages. These results establish a lead over
those controls. They do not establish a world ranking.

The assurance is comparable to Candle’s in that both projects prove
results down to machine code. Their statements and trusted components
differ. Our [call theorem](proof/startup_machine.ml) proves derivability
of a specified goal on success, using HOL Light and OCaml, the
s2n-bignum x86 model and the [launcher contract](SOUNDNESS.md#fermat-trust-boundary).
Candle uses HOL4 and CakeML. Our [Candle replay](benchmark/candle/README.md)
uses an unverified reader and serves as an independent cross-check.

**Sub-second FLT remains open.** On the [published proof](RESULTS.md#published-fermat-certificate),
the verified checker took [29.89 s median with huge pages](benchmark/paired-sparse-snapshot.json)
and [37.47 s without page advice](benchmark/paired-sparse-base.json).
Each series used four alternating pairs against C. The
[proof-shortening challenge](CHALLENGE.md) holds the task and release
fixed and ranks complete proofs by claim count.

## Evidence

| Evidence | What it establishes | Boundary |
|---|---|---|
| [Clean machine proof](proof/startup_machine.ml) | `HT_START_TASK_MACHINE` covers parsing, ten rules, declarations, axiom checks and the exact closed goal. Success implies derivability. | The [caller](SOUNDNESS.md#fermat-trust-boundary) supplies layout, task data and stable input. I/O, allocation, OS, hardware and the x86 model remain trusted. |
| [FLT instance](proof/typed_pins.ml) | `HT_START_MACHINE` checks the independent statement, three permitted axioms and 26 pinned declarations. | No universe assumption or imported theorem. The observed return value is experimental evidence. |
| [Library instances](SOUNDNESS.md#library-instances) | The same code checks `ONE_OR_PRIME` and `JORDAN_SCHOENFLIES_S2`. | These tasks use the declarations checked in their own traces with no extra pins. |
| [Model and native arithmetic](SOUNDNESS.md#fermat-in-host-arithmetic) | The linked FLT corollaries give a model of the history and Fermat’s Last Theorem over HOL Light’s `num`. | Success and a universe with a small infinite domain are required. |
| [Universe constructions](SOUNDNESS.md#what-can-be-constructed-inside-hol-light) | A finite-domain instance is proved outright. Harrison’s proposed bounds suffice for the infinite case. | [Both fresh replays passed](RESULTS.md#universe-construction-replays). The infinite bound remains an explicit premise. |
| [Independent kernel replay](RESULTS.md#independent-kernel-replay-of-the-pruned-file) | Fresh HOL Light checked every pruned claim and the exact conclusion with unchanged axioms. | A separate run on this file. |
| [Hardware tests](SOUNDNESS.md#which-x86-instructions-are-used) | All 158 seeded instruction comparisons passed for the recommended image. | Representative cases on this host. |
| [Full pruned FLT](RESULTS.md#combined-checker-without-page-advice) | One core, 109,639,392 claims, five alternating pairs. Medians were 72.89 s and 136.87 s for unmodified C. | Warm input, no page advice. [With huge pages](RESULTS.md#combined-checker-with-huge-pages) the medians were 58.75 s and 127.92 s for a modified C control. |
| [Shortened FLT](benchmark/REDUCTIONS.md) | Seven passes reached 80,136,980 claims. [Reproving the norms](CHALLENGE.md) reached 63,586,720 and [sharing learned lemmas](CHALLENGE.md#merging-the-learned-proofs) reached 52,629,113. Both checkers accepted the complete files. | The generator is untrusted. [Fused timings](RESULTS.md#fused-application-on-the-atomic-proof) use the preceding 81,168,680-claim proof. |
| [Exported component](SELF_CHECK.md#what-passed-the-framer-pilot) | HOL Light, C, Candle and the released image checked the same pruned proof of `HT_FRAME_SUBROUTINE`. All 1,219 required declarations matched. | Scalar record reader. |
| [Complete release proof](SELF_CHECK.md) | C, the proved larger-stack checker, HOL Light and Candle checked the same 14,081,016 claims. The x86 and Candle checks matched 1,814 independent pins. | Candle used temporary abbreviations. The release runs out of stack on its own proof. |
| [Full self-check](benchmark/machine-deep.json) | The 384 KiB build checked a proof about its exact executing section with 1,814 required declarations. C, [HOL Light](benchmark/machine-deep-hol.json) and [Candle](benchmark/candle/machine-deep.json) checked the same file. Run `make self-check`. | [Swapping the proofs](benchmark/machine-cross.json) makes both tasks reject. |
| [Goals of your choice](GOALS.md) | `build/check` compares a proof with a separate file of zero or more goals, using the same image. [`HT_FULL_EVERY_CLAIM`](proof/goals.ml) covers every claim in an accepted file. The [recorded runs](benchmark/goals-names.json) include Fermat, with 26 pins. | The C++ program that reads the goals and builds the task is unverified. |
| [Both files in x86](REQUESTS.md) | [`HT_GOALS_MACHINE`](proof/rq_machine.ml) proves return and, on success, the exact count and derivability of every request from the original files with agreement on shared definitions. `HT_REQUESTS_MACHINE_HISTORY` also gives witnesses in ordered proofs and covers every proof claim. [Clean replay and 43 tests](benchmark/prove-requests-machine.txt). | `make test-requests`. Separate code and program table. The list implementation is for small traces. |
| [Both files at Fermat scale](STREAM.md) | [`HT_STREAM_GOALS_MACHINE`](proof/scale_machine.ml) gives the same logical success condition for a streaming call. `HT_SCALE_MACHINE` also gives a matching claim and derivability of all proof claims. [Clean replay](benchmark/prove-requests-large.txt). | [Three Fermat proofs](benchmark/requests-large-base.json), [full-size controls and live entry audit](benchmark/requests-large-cases.txt). One final theorem must discharge all requests. |
| [Different goals anywhere in one large proof](MANY.md) | [`HT_MANY_GOALS_MACHINE` and `HT_ECHO_MACHINE`](proof/echo_machine.ml) give the count, logical guarantee and original-file witnesses. [Clean replay](benchmark/prove-requests-many.txt) passed. | [Two requests on the public certificate](tests/requests-many-fermat.py). |
| [Streaming goals reader](MANY.md#why-did-the-int_neg_0-files-run-out-of-memory) | [`HT_READER_LOCAL`](proof/reader_local.ml) proves the same result for every goals file. The [clean replay](benchmark/prove-goals-local.txt) covers the new table through `HT_GOALS_FLAT_MACHINE`. | [Bernstein's INT_NEG_0 example](benchmark/goals-local.txt) passes without tuning, as do two unpruned library exports with matching proofs. The reader still has [resource limits](LIMITS.md). |
| [Goals v4](MANY.md#which-revision-should-i-audit) | [Clean replay](benchmark/prove-holtrace-goals-v4.txt) of the two-file theorem with 65,536 binder frames and [entry checklist](ENTRY.md). | [Both ATG Fermat prunings](benchmark/holtrace-goals-v4.txt) pass. [Other work limits](LIMITS.md) can be set in separate proof builds. The variable-only summary is experimental. Its [leaf routine](benchmark/work-orders.txt) now has a separate machine proof. |
| [Goals retry](LIMITS.md#can-i-retry-without-the-visit-limits) | [Two-file replay](benchmark/goals-structural.txt) with 2,097,152 frames and structural termination for all six walks. | [All seven ATG runs](benchmark/goals-retry-atg.txt) passed. No visit or projection cutoff in the streaming engine. The reader, stack and tables remain bounded. |
| [Goals v3](MANY.md#which-revision-should-i-audit) | [Clean replay](benchmark/prove-holtrace-goals-v3.txt) of the v2 machine contract with [exact source links](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v3/ENTRY.md). The launcher, search and Linux filter are outside the proof. | [Native checks](benchmark/holtrace-goals-v3.txt) cover the separate search process, seccomp, saved hints across versions, child failure and the same proved components as v2. |
| [Goals machine proof, v2](MANY.md#which-revision-should-i-audit) | [Clean replay](benchmark/prove-holtrace-goals-flat.txt) at `0c034e8` passed in 57 min 26 s. [`HT_GOALS_FLAT_MACHINE`](proof/goals_flat.ml) uses only the [initial layout](ENTRY.md). [`HT_GOALS_ENTRY_EXISTS`](proof/goals_example.ml) constructs a state for either mode. | [Entry tests](benchmark/holtrace-goals-flat.txt) inspect the initial bytes and zeros, then poison every output descriptor and the count. [With AVX and identical saved hints](MANY.md#what-does-the-declaration-scan-cost), the median time ratio to v1 on sparse Fermat was 0.919 within pairs. [Four hardware comparisons](tests/cosim-sheet-results.txt) passed. |
| [Earlier audit snapshot](MANY.md#which-revision-should-i-audit) | `holtrace-goals-v1` at `138acc6` uses the intro engine. The [clean replay of `HT_GOALS_CHECKER`](benchmark/prove-holtrace-goals-sheet.txt) passed in 1 h 00 min 22 s, including the [v1 scan](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v1/proof/sheet_code.ml) and [shared-definition comparison](proof/sheet_transfer.ml). | Both modes allow definitions unique to the goals file. [Entry audits](benchmark/holtrace-goals-sheet.txt) check the scan on Fermat and library files. [Tests](tests/goal-intro.py) include a conflict on just the operator name or one conversion. [Saved hints on sparse Fermat](MANY.md#how-did-v1-compare-with-intro) gave medians of 41.48 s here and 36.70 s on `-intro`. The earlier builds remain available as `-intro` and `-legacy`. |
| [One command for both modes](MANY.md) | [`HT_GOALS_CHECKER`](proof/goals_machine.ml) proves return and the same result from the raw files in either mode. [Operator renumbering](proof/operator_transfer.ml) and [binder renaming](proof/binder_entry.ml) preserve the goals file's definitions. [Clean replay at `6c202cb`](benchmark/prove-holtrace-goals-tree.txt) passed in 56 min 46 s. [Archive timings](benchmark/goals-archive.json) cover references to old and recent claims. | [Native tests and entry audits](benchmark/holtrace-goals-index.txt) cover Fermat, `htcoin`, rotated types and [four real requests](MANY.md#what-about-real-numbers) from two HOL Light versions against three libraries. [Paired medians](benchmark/goals-index.json) on the original real requests fell from 71.15 s to 8.56 s. |
| [Ordinary pruning in streaming mode](MANY.md#can-i-use-the-ordinary-pruner-on-the-proof) | `build/holtrace-goals-intro` checks constants at introduction and can check omitted subset laws after the answers. [Clean replay of `HT_GOALS_CHECKER`](benchmark/prove-holtrace-goals-intro.txt) passed in 55 min 13 s. | [Native tests and entry audits](benchmark/holtrace-goals-intro.txt) include pruned library proofs and both Fermat files. [Archive timings](benchmark/goals-archive-intro.json) cover both ends of an 80,000-claim archive. |
| [Both files in HOL Light](REQUESTS.md) | [`HT_CHECK_GOALS` and `HT_CHECK_REQUESTS`](proof/two_files.ml) give the functional result. Earlier checked files can supply imports. [Initial replay and 27 examples](benchmark/prove-requests.txt). | Total functional checker on raw bytes. |

## Development builds

[Direct dispatch](RESULTS.md#dispatch-experiment), the [shared operand decoder](RESULTS.md#shared-operand-decoder) and the [marker change](RESULTS.md#marker-bit-15-build) passed clean linked proofs at `71254a2`. The [four-byte reader](RESULTS.md#four-byte-machine-reader) passed a clean linked replay at `fc0c567`. The [combined checker](RESULTS.md#combined-checker) passed the linked tests and a clean proof replay at `fdb9d4a`. [Library timings](RESULTS.md#combined-checker-on-the-library-tasks) use the same executable.

`build/checker-fused` has a [clean linked proof](RESULTS.md#clean-fused-proof)
at `9a538fd`, 160 [native comparisons](tests/cosim-fused-results.txt)
and [five pairs against unmodified C](RESULTS.md#fused-application-without-page-advice).
Medians were 70.60 s and 134.04 s on the original pruned file.
The [partitioned atomic proof](RESULTS.md#partitioned-atomic-proof)
took 44.68 s median with huge pages.
Use `make fused-checker` and `make prove-fused` to reproduce this variant.

## Open work

The [cross-file induction](EXTENSIONS.md#segmented-reference-checker) is proved at the reference level. Its [machine implementation and further speedups](NEXT_STEPS.md) remain open. The single-file checker starts from the beginning and accepts no imports. The [visit limit](SOUNDNESS.md#the-ten-rule-call) and finite storage can reject valid proofs. Sub-second FLT checking remains a goal.

[Detailed evidence by milestone](HISTORY.md#detailed-evidence-by-milestone) · [Raw measurements](RESULTS.md) · [Trust boundary](SOUNDNESS.md#fermat-trust-boundary)
