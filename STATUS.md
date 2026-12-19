# Verification status

**Use `build/typed-scan-base`**, built by `make prove-frame`. For transparent huge pages use `build/typed-scan-start`. Both run the [same 26,621 bytes](RESULTS.md#record-reader-experiment) from initializer to return. [Reproduction instructions](README.md#reproduce) include the proof and executable checks.

| Evidence | What it establishes | Boundary |
|---|---|---|
| [Clean machine proof](proof/startup_machine.ml) | `HT_START_TASK_MACHINE` covers parsing, ten rules, declarations, axiom checks and the exact closed goal. Success implies derivability. | The [caller](SOUNDNESS.md#fermat-trust-boundary) supplies layout, task data and stable input. I/O, allocation, OS, hardware and the x86 model remain trusted. |
| [FLT instance](proof/typed_pins.ml) | `HT_START_MACHINE` checks the independent statement, three permitted axioms and 26 pinned declarations. | No universe assumption or imported theorem. The observed return value is experimental evidence. |
| [Library instances](SOUNDNESS.md#library-instances) | The same code checks `ONE_OR_PRIME` and `JORDAN_SCHOENFLIES_S2`. | These tasks use the declarations checked in their own traces with no extra pins. |
| [Model and native arithmetic](SOUNDNESS.md#fermat-in-host-arithmetic) | The linked FLT corollaries give a model of the history and Fermat’s Last Theorem over HOL Light’s `num`. | Success and a universe with a small infinite domain are required. |
| [Universe constructions](SOUNDNESS.md#what-can-be-constructed-inside-hol-light) | A finite-domain instance is proved outright. Harrison’s proposed bounds suffice for the infinite case. | [Both fresh replays passed](RESULTS.md#universe-construction-replays). The infinite bound remains an explicit premise. |
| [Independent kernel replay](RESULTS.md#independent-kernel-replay-of-the-pruned-file) | Fresh HOL Light checked every pruned claim and the exact conclusion with unchanged axioms. | A separate run on this file. |
| [Hardware tests](SOUNDNESS.md#which-x86-instructions-are-used) | All 152 seeded instruction comparisons passed for the recommended image. | Representative cases on this host. |
| [Full pruned FLT](RESULTS.md#fused-reader-without-page-advice) | One core, 109,639,392 claims, five alternating pairs. Medians were 81.85 s and 135.60 s for unmodified C. | Warm input, no page advice. [With huge pages](RESULTS.md#fused-reader-with-huge-pages) the medians were 67.35 s and 122.01 s for a modified C control. |

## Development builds

[Direct dispatch](RESULTS.md#dispatch-experiment) passed the linked proof incrementally. A clean run reached the final theorems and failed an internal closure audit on `job`. The [corrected audit](scripts/late.py) passes incrementally. The [shared operand decoder](RESULTS.md#shared-operand-decoder), [marker change](RESULTS.md#marker-bit-15-build) and [four-byte reader](RESULTS.md#four-byte-machine-reader) passed local proofs. The [combined checker](RESULTS.md#combined-checker) passed the linked tests. Its clean replay and paired timing runs are in progress.

## Open work

The [cross-file induction](EXTENSIONS.md#segmented-reference-checker) is proved at the reference level. Its [machine implementation and further speedups](NEXT_STEPS.md) remain open. The single-file checker starts from the beginning and accepts no imports. The [visit limit](SOUNDNESS.md#the-ten-rule-call) and finite storage can reject valid proofs. Sub-second FLT checking remains a goal.

[Detailed evidence by milestone](HISTORY.md#detailed-evidence-by-milestone) · [Raw measurements](RESULTS.md) · [Trust boundary](SOUNDNESS.md#fermat-trust-boundary)
