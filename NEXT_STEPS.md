# Verification work outstanding

## Ongoing Fermat experiment

The initial long run uses `scripts/fermat.sh` under `build/flt`. Consult [the monitoring commands](README.md#fermat) before starting another job. Inspect the trace and replay processes and the last confirmed segment in each log separately. Generation, checking and replay advance independently. Record hashes for closed segments only. An interrupted or errored run is incomplete even if an earlier segment passed.

After the final cut, check the exact FLT conclusion and empty hypotheses, foundational axioms and import resolution. Save all segment hashes, the terminal replay and link results, and resource usage. Recheck a pruned version with all dependencies linked. Report segmented results separately from measurements of a single trace. The upstream pipeline establishes an independent comparison point. Neither its log nor restored context is an input to the verified checker.

## Next implementation dependencies

1. Use the [set comparison](proof/claim_set.ml) for the next general reference path. Extend the streaming proof explicitly. Preserve the existing exact comparison proofs as a regression baseline. Confirm the new path accepts the two [ordering counterexamples](RESULTS.md#comparing-hypothesis-lists), rejects incorrect claims and still checks the exact requested goal.
2. Connect the general driver and the eight fixed-arity queues to actual R, U, B, V, E, F, P and Z inference validation, a theorem database, t and an exact end-of-input target. Start with a closed target and reject unsupported names, substitutions and extensions. Prove the resulting machine theorem with no remaining handler assumption. Rebuild and compare the bytes in the measured executable. Defer additional isolated speed work until this path runs.
3. Connect the S and T operand code already exercised by the queue harness. Prove the executable representation of simultaneous substitutions, including capture avoidance. Add name updates and prove state preservation through dictionary growth and driver spills. Test malformed pending sequences, boundary counts and wrong goals.
4. Refine the [transparent definition checker](proof/named.ml) with a shared representation for expanded terms and contexts. Extend the object theory with type definitions. Validate witnesses and both A and D theorems. Restrict X to the exact permitted axiom instances or proved imports. Match syntactic definitions for every symbol reachable from the target. Prove preservation under extensions and justify the metatheory for an infinite individual domain.
5. Compose the full machine loop, data layout and resource failures with the return contract. Verify the input and reporting path or state and justify concrete external contracts. Ensure no path through a failed read, wrong goal, extra axiom or unknown command reports success. Expand differential and independent replay tests alongside each verified operation.
6. Only compare general checker throughput on identical accepted inputs. Re-run the public suite and complete FLT with the exact proven executable, five fresh processes per condition. Include storage and decompression costs separately. Keep fast paths only after proving the same acceptance result and observing a repeatable gain.

## Remaining limits

The executable currently supports the grammar in [DESIGN.md](DESIGN.md). The machine proof covers a call, under the assumptions in [SOUNDNESS.md](SOUNDNESS.md). The main dependency for library support is the unimplemented general checker and extension theory. No library or complete FLT speedup can be extrapolated from the fixed grammar or an isolated parser benchmark.

## Representation and foundations

Keep the existing named DAG as the wire representation. The B rule checks that its argument is the actual binder variable, and goal and definition matching need the original names. For comparison, develop a locally nameless projection with bound indices and typed free variables. Its key obligation is equivalence with Model ACONV in the current binding environment. A node under different binders can have different projections. Only closed projections can be cached by node alone without another independence argument. Compare full keys on collisions. Claim sets can then use sorted unique projection IDs while still retaining named terms for later instructions. Type instantiation must account for formerly distinct free variables becoming equal.

Keep declarations, theorem records, contexts and references to the input bytes live while their absolute slots are addressable. Keep pending pair storage through intervening declarations and recycle it after t. Use a separate scratch region for transient comparisons and instantiated terms. On success persist references to checked wire terms from the claim. Prove that no persistent store points into scratch before resetting its cursor. Any scratch interning table must discard or invalidate its entries at the same boundary. Reject on capacity or arithmetic overflow. Pruned inputs and verified last-use data can reduce permanent storage later.

Target syntactic derivability in an explicit object theory with checked conservative extensions and the three permitted axioms. Require the exact final context and empty assumptions, and resolve imports through checked earlier derivations. For an additional semantic theorem covering infinity, justify a model with an infinite individual domain in an adequate metatheory. The existing finite-individual Model proof cannot supply that result.

Reassess the cost of the x86 route at the eight-rule milestone. A Candle or CakeML component would require a composition proof connecting its theory, data layout and calling convention to the verified routines and the delivered executable.
