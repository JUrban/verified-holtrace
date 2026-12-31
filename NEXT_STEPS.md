# Next steps

## Shortening the full FLT proof

Follow the [fixed-checker challenge](CHALLENGE.md). Reproving the
62 norm identities saved 16,550,260 claims after the seven reductions.
[Source attribution](CHALLENGE.md#where-the-remaining-claims-come-from)
puts `CYCLOTOMIC_FIELD_PID_13` at about 3% of the resulting proof,
even including the full cost of the new supporting library. The source
already exploits the Galois action to use one witness per rational prime.
The [new rule profile](benchmark/PRODUCER.md#what-remains-after-the-norm-replacement)
shows that substitutions, equality modus ponens and application
congruence account for 73.47% of the remaining claims.

[Learning and merging lemmas](CHALLENGE.md#merging-the-learned-proofs)
then saved another 10,957,607 claims. Regenerating each of the three
stages gave identical files. The [30-second target](CHALLENGE.md#the-30-second-run)
was reached with sparse placement and huge pages. Keep reporting
results without page advice as well. Fewer claims can still mean more
substitution and binder work per claim.

1. Extend the [phrase and derived rule recorder](benchmark/PRODUCER.md)
   beyond the `ONE_OR_PRIME` prefix. Verify export offsets against the
   reference cuts, then account for the original slots retained after
   all reductions, including the norm replacement. Report the new
   proof library separately.
2. Use that profile to choose repeated work across files. Price changes
   to tactics or shared lemmas by writing and pruning complete proofs.
   Keep the same closed goal, three axioms and 26 pins. Rank by the
   number of claims accepted from scratch by both checkers.
3. Keep the original pruned proof as the same-core timing control.
   Report bytes, elapsed time and peak RSS for both programs. Evaluate
   any changes to the checker separately on a fixed proof.

## Priority for the typed driver

1. Repeat the [clean call proof](RESULTS.md#clean-machine-proof-replay) on another host when available. Compare all 26,621 bytes of `.ht_start` against the measured build. Run the [entry regression](tests/entry.py) again after any changes to the launcher or memory layout.
2. The [six-order series](RESULTS.md#compact-and-wide-checkers-with-page-advice) measured both proved sections with transparent huge pages. The linked starter beat C in all five pairs [without page hints](RESULTS.md#no-page-advice-in-either-program) and in all five pairs [with near-full coverage](RESULTS.md#nearly-full-huge-page-coverage-in-both-programs). Use the same controls for future builds. Keep the earlier 26,057-byte test build separate.
3. The [combined checker](RESULTS.md#combined-checker) passed its clean proof and paired runs. The [fused application handler](RESULTS.md#clean-fused-proof) also passed the full proof. The [balanced comparisons](RESULTS.md#matched-runs-on-shorter-native-proofs) separate changes to proof size from changes to checker speed. The [unmodified C comparison](RESULTS.md#fused-application-without-page-advice) used no page advice. The [direct x86 comparison](RESULTS.md#comparing-the-two-x86-images-without-page-advice) found no clear gain for fusion under that policy. Keep both controls. For future changes measure [close visits and projection entries](RESULTS.md#why-term-placement-helps) alongside elapsed time. The partitioned layout saved work on both counts.
4. Keep the [linked route](RESULTS.md#linked-fermat-replays) for independent replay. Refine the [proved segment induction](EXTENSIONS.md#segmented-reference-checker) to machine code and test it on the twenty files. Keep restored contexts, hashes and generated summaries outside the trusted inputs. The [model construction](EXTENSIONS.md#model-extension) now takes an explicit universe supporting infinity.

## Checking goals of your choice

[`build/holtrace-goals`](MANY.md) handles distinct requests anywhere
in one large proof and ordered imports in small proofs. Its x86 code
sets up the streaming store from one sparse mapping. The [C++ launcher](GOALS.md)
still handles cases outside the streaming profile at scale.

1. Reduce temporary storage for substitution comparisons. On
   [Bernstein's INT_NEG_0 files](benchmark/goals-local.txt), checking
   shared terms at insertion cut reader pair allocation from 39.11 GB
   to 1.80 GB. Of that remainder, `ht_localize` uses 1.00 GB. Compare
   any change on the two unpruned exports in the log as well. A cache
   under binders would need to account for the binding environment.

   The
   [default engine](MANY.md#can-i-use-the-ordinary-pruner-on-the-proof)
   now checks pruned declarations in streaming mode. It checks constants
   at introduction and can check subset laws after copying the answers.
   [The declaration scan](proof/sheet_code.ml) now lets streaming omit
   symbols that appear only in the specification. The [builder](proof/deck.ml)
   prepares the reader's descriptors from one set of engine vectors.
   A future single pass would need to account for operator names too.
   The engine's checked name directory only lists constants and
   conversion functions. The [AVX scan](MANY.md#what-does-the-declaration-scan-cost)
   took 0.46 s on sparse Fermat, about 1% of checking time with saved
   hints. Keep the two stages for now. If targeting machines without
   AVX, hoist the feature test out of the byte loop and measure again.
   [Different type introduction orders](proof/operator_transfer.ml)
   and [renamed binders](proof/binder_entry.ml) now work. On the stock
   real requests, [64-entry blocks and direct declaration tests](benchmark/goals-index.txt)
   cut the goals pass from 11.50 to 1.35 billion VM instructions.
   Term and theorem lookup fell from [73.29%](benchmark/goals-vm.txt)
   to 5.43%. The next candidates are repeated type computations, type
   validity and symbol matching.
   [Skew binary archives](MANY.md#does-looking-up-an-old-theorem-get-slower-as-the-file-grows)
   now give logarithmic lookup and a single traversal at file boundaries.
   Using the streaming engine for goals would need a separate policy
   for collecting arbitrary `X` requests. The existing engine checks exactly three allowed
   axioms and a supplied final target.
2. Scale the [ordered import check](proof/request_files.ml) to the
   twenty Fermat segments. A separate tool could still emit a single
   merged trace for other checkers.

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
