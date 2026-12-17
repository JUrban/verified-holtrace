# Verification work outstanding

## Ongoing Fermat experiment

The initial long run uses `scripts/fermat.sh` under `build/flt`. Consult [the monitoring commands](README.md#fermat) before starting another job. Inspect the trace and replay processes and the last confirmed segment in each log separately. Generation, checking and replay advance independently. Record hashes for closed segments only. An interrupted or errored run is incomplete even if an earlier segment passed.

After the final cut, check the exact FLT conclusion and empty hypotheses, foundational axioms and import resolution. Save all segment hashes, the terminal replay and link results, and resource usage. Recheck a pruned version with all dependencies linked. Report segmented results separately from measurements of a single trace. The upstream pipeline establishes an independent comparison point. Neither its log nor restored context is an input to the verified checker.

## Next implementation dependencies

1. Implement the [remaining calls](proof/remainder.ml) at driver offset 4904. Connect the pending inference to reference slots stable across intervening declarations. Decode the operands with the [ID decoder](proof/index_contract.ml). Read only initialized slots and reject exhausted space. The [driver theorem](proof/boot.ml) now covers all six pure declaration wrappers and a shared state invariant.
2. Prove the inference, claim and name updates for the [functional checker](proof/calculate.ml). Keep structural identity distinct from alpha conversion. Check the entire hypothesis set and conclusion, including instantiation under binders. Resolve Model’s abstract fresh-name choice or implement a refinement modulo alpha conversion.
3. Prove final target selection and show that the extra stored state survives declaration calls and driver spills. Test malformed pending sequences, deliberate key collisions, boundary counts and wrong goals in the assembled driver. Compare term allocation and application evaluation against the measured C hotspot term_new_eval.
4. Refine the [transparent definition checker](proof/named.ml) with a shared representation for expanded terms and contexts. Extend the object theory with type definitions. Validate witnesses and both A and D theorems. Restrict X to the exact permitted axiom instances or proved imports. Match syntactic definitions for every symbol reachable from the target. Prove preservation under extensions and justify the metatheory for an infinite individual domain.
5. Compose the full machine loop, data layout and resource failures with the return contract. Verify the input and reporting path or state and justify concrete external contracts. Ensure no path through a failed read, wrong goal, extra axiom or unknown command reports success. Expand differential and independent replay tests alongside each verified operation.
6. Only compare general checker throughput on identical accepted inputs. Re-run the public suite and complete FLT with the exact proven executable, five fresh processes per condition. Include storage and decompression costs separately. Keep fast paths only after proving the same acceptance result and observing a repeatable gain.

## Remaining limits

The executable currently supports the grammar in [DESIGN.md](DESIGN.md). The machine proof covers a call, under the assumptions in [SOUNDNESS.md](SOUNDNESS.md). The main dependency for library support is the unimplemented general checker and extension theory. No library or complete FLT speedup can be extrapolated from the fixed grammar or an isolated parser benchmark.
