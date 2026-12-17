# Verification work outstanding

## Ongoing Fermat experiment

The initial long run uses `scripts/fermat.sh` under `build/flt`. Consult [the monitoring commands](README.md#fermat) before starting another job. Inspect the trace and replay processes and the last confirmed segment in each log separately. Generation, checking and replay advance independently. Record hashes for closed segments only. An interrupted or errored run is incomplete even if an earlier segment passed.

After the final cut, check the exact FLT conclusion and empty hypotheses, foundational axioms and import resolution. Save all segment hashes, the terminal replay and link results, and resource usage. Recheck a pruned version with all dependencies linked. Report segmented results separately from measurements of a single trace. The upstream pipeline establishes an independent comparison point. Neither its log nor restored context is an input to the verified checker.

## Next implementation dependencies

1. Refine the [functional checker](proof/calculate.ml) to an efficient machine loop. The [ID decoder](proof/index_contract.ml) covers shortcut, absolute and negative IDs. The [combined fetch](proof/fetch.ml) also loads the word at that ID. Use its suffix length for the cursor. Byte framing, symbol lookup and typed updates are proved at reference level and need machine implementations. Resolve Model’s abstract fresh-name choice or implement a refinement modulo alpha conversion.
2. Connect [type](proof/typegraph.ml) and [term](proof/dag.ml) interning to the reference slots. Maintain ht_reference for every term declaration. Extend the [word arena](proof/arena.ml) initialized-prefix invariant to multiple arrays and prove non-overlap with code, input and stack across loop iterations. Reject arithmetic wrap and failed allocation. Keep structural identity distinct from alpha conversion. Implement checked symbol interning and extend adversarial collision tests to the dispatch loop.
3. Prove the general byte dispatch, construction of typed declarations, pending instruction, claims and target selection. Validate the entire hypothesis set and conclusion with correct alpha conversion, including instantiation under binders. Measure term allocation and application evaluation first on real inputs. The largest sampled C cost is term_new_eval.
4. Refine the [transparent definition checker](proof/named.ml) with a shared representation for expanded terms and contexts. Extend the object theory with type definitions. Validate witnesses and both A and D theorems. Restrict X to the exact permitted axiom instances or proved imports. Match syntactic definitions for every symbol reachable from the target. Prove preservation under extensions and justify the metatheory for an infinite individual domain.
5. Compose the full machine loop, data layout and resource failures with the return contract. Verify the input and reporting path or state and justify concrete external contracts. Ensure no path through a failed read, wrong goal, extra axiom or unknown command reports success. Expand differential and independent replay tests alongside each verified operation.
6. Only compare general checker throughput on identical accepted inputs. Re-run the public suite and complete FLT with the exact proven executable, five fresh processes per condition. Include storage and decompression costs separately. Keep fast paths only after proving the same acceptance result and observing a repeatable gain.

## Remaining limits

The executable currently supports the grammar in [DESIGN.md](DESIGN.md). The machine proof covers a call, under the assumptions in [SOUNDNESS.md](SOUNDNESS.md). The main dependency for library support is the unimplemented general checker and extension theory. No library or complete FLT speedup can be extrapolated from the fixed grammar or an isolated parser benchmark.
