# Verification work outstanding

## Priority for the typed driver

1. Repeat the [clean call proof](RESULTS.md#clean-machine-proof-replay) on another host when available. Compare all 26,621 bytes of `.ht_start` against the measured build. Run the [entry regression](tests/entry.py) again after any changes to the launcher or memory layout.
2. The [six-order series](RESULTS.md#compact-and-wide-checkers-with-page-advice) measured both proved sections with transparent huge pages. The linked starter beat C in all five pairs [without page hints](RESULTS.md#no-page-advice-in-either-program) and in all five pairs [with near-full coverage](RESULTS.md#nearly-full-huge-page-coverage-in-both-programs). Use the same controls for future builds. Keep the earlier 26,057-byte test build separate.
3. The [combined checker](RESULTS.md#combined-checker) passed its clean proof and paired runs. The [fused application handler](RESULTS.md#clean-fused-proof) also passed the full proof. The [balanced comparisons](RESULTS.md#matched-runs-on-shorter-native-proofs) separate changes to proof size from changes to checker speed. The [unmodified C comparison](RESULTS.md#fused-application-without-page-advice) used no page advice. The [direct x86 comparison](RESULTS.md#comparing-the-two-x86-images-without-page-advice) found no clear gain for fusion under that policy. Keep both controls. For future changes measure [close visits and projection entries](RESULTS.md#why-term-placement-helps) alongside elapsed time. The partitioned layout saved work on both counts.
4. Keep the [linked route](RESULTS.md#linked-fermat-replays) for independent replay. Refine the [proved segment induction](EXTENSIONS.md#segmented-reference-checker) to machine code and test it on the twenty files. Keep restored contexts, hashes and generated summaries outside the trusted inputs. The [model construction](EXTENSIONS.md#model-extension) now takes an explicit universe supporting infinity.

## Producer experiments

[Attribution](benchmark/PRODUCER.md) puts more than 18.43 million
surviving claims inside `CYCLOTOMIC_FIELD_PID_13`. First separate the
Hermite bound, the prime enumeration and the 62 norm certificates.
Measure the call to `RING_RULE` within each certificate. If those calls
dominate, compare proofs of the same norm with intermediate products
reduced modulo the cyclotomic polynomial. Count the cost of proving
the reductions. Keep the original file as the timing control, and
replay any regenerated FLT proof from the beginning with both checkers.

## Reclaiming the archive

[Logical retirement](RESULTS.md#logical-retirement-of-theorems)
and [owner checks for reusable slots](RESULTS.md#reusing-theorem-storage)
are proved for the experimental explicit and implicit claim reader.
Measure the cost of the logical-to-physical directory, owner checks
and variable-length hypotheses. Refine the functional store to bounded
indices and actual memory. The C experiment also frees temporary terms
and types, which requires a separate reachability argument.

[Measured pruned peaks](RESULTS.md#last-use-and-peak-live-sets) of
261,194 theorem bodies and 342,264 sequent cells make the theorem
archive a useful first test. Keep logical theorem indices monotone
for absolute and relative references. A reclaimed entry must decode
to failure, even after its storage is reused. Keep pending operands,
premises and the final goal accessible until the consuming instruction
finishes. A proposed release list can be untrusted only if the machine
checks every subsequent access, including those from pending requests.

The [named dictionary experiment](RESULTS.md#measuring-reuse-in-the-named-dictionary) found similar performance at 128 MiB and 1 GiB. Shrinking to 32 MiB increased misses and run time. The named term graph needs additional invariants. Preserve children
reachable through live parents, hypotheses and statements, as well as
definitions and subset predicates. Remove stale hash links before
reuse, keep IDs unique among live nodes and invalidate derived cache
entries. The projected graph has separate lifetimes. Measure these
before extrapolating from the named graph. Include hint generation,
input size and lookup overhead in any speed comparison.

## Representation and foundations

Keep the existing named DAG as the wire representation. The B rule checks that its argument is the actual binder variable, and goal and definition matching need the original names. [HT_LOCAL_RACONV](proof/local.ml) proves equality of locally nameless projections equivalent to Model alpha conversion in paired environments. A node under different binders can have different projections. Cache empty-environment projections and use HT_LOCAL_BIND to close each abstraction over its child. Compare full keys on collisions. The [eight direct tests](proof/direct.ml) use sets of projections. The executable checks distinctness and scans the projected sequences in wire order while retaining named terms for later instructions. The [projection experiment](benchmark/projection/README.md) favors a free-variable filter. Bound traversal on heavily shared inputs. The [filter proof](proof/free_mask.ml) covers negative answers. [HT_CLOSE_SUBROUTINE](proof/close_verify.ml) now covers the complete recursive x86 close. The [outer loop](proof/project_return.ml) now proves successful projection from a valid named DAG and cache. The cached R case uses this invariant for comparisons. [HT_LOCAL_INST](proof/local_inst.ml) accounts for formerly distinct free variables becoming equal.

Keep declarations, theorem records, contexts and references to the input bytes live while their absolute slots are addressable. Keep pending pair storage through intervening declarations and recycle it after t. Use a separate scratch region for transient comparisons and instantiated terms. On success persist references to checked wire terms from the claim. Prove that no persistent store points into scratch before resetting its cursor. Any scratch interning table must discard or invalidate its entries at the same boundary. Reject on capacity or arithmetic overflow. Pruned inputs and verified last-use data can reduce permanent storage later.

Target syntactic derivability in an explicit object theory with checked conservative extensions and the three permitted axioms. Require the exact final context and empty assumptions, and resolve imports through checked earlier derivations. Review the [semantic theorem](proof/startup_model.ml) and its explicit universe conditions independently. The existing finite-individual Model proof cannot supply that result.

For independent coverage keep the [library checks](RESULTS.md#combined-checker-on-the-library-tasks) and [Candle replay](benchmark/candle/README.md) available. The [Candle experiment](benchmark/candle/README.md#measurements) shows broad coverage and a replay time about 5.8 times the C wall time on the first Fermat segment. A standalone Candle route would still require a verified reader, checked context and goal, and a compiler and runtime proof covering the delivered binary. The existing experiment can independently check claims during development.
