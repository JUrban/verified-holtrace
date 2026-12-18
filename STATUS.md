# Verification status

**Only the fixed beta target currently has an unconditional machine-code soundness theorem.** The general checker is under construction. No executable in this repository has verified Fermat's Last Theorem from the foundational axioms.

| Evidence | Scope | Boundary |
|---|---|---|
| Proved in HOL Light | [Fixed target](proof/machine.ml) | The actual x86 walker and checked table accept only a restricted native grammar. Success implies derivability and validity of the fixed beta theorem. The C launcher, memory contract and I/O remain external. |
| Proved in HOL Light | [Exact pure checker](proof/calculate.ml) and [streaming equivalence](proof/drain.ml) | All ten rules. Exact hypothesis lists and syntax can reject valid traces. Model's fresh-name choice is abstract. |
| Proved in HOL Light | [Set comparison](proof/claim_set_semantic.ml) and [streaming equivalence](proof/set_stream.ml) | All ten rules and changes of sequent representatives. Checks both inclusions modulo alpha and rejects duplicate claimed assumptions. A separate reference function with its own soundness theorem. |
| Proved in HOL Light | [Locally nameless terms](proof/local.ml) and [direct checks](proof/direct.ml) | Equality implements Model alpha equivalence. [All ten projected tests](proof/projected.ml) agree with the set checker, including term and type substitution with no fresh-name search. [Packed keys](proof/local_graph.ml) and [safe filter misses](proof/free_mask.ml) are proved. The [x86 interner](proof/lintern.ml) preserves the projected graph and its masks on success. |
| Proved in HOL Light | [Transparent constants](proof/named.ml) | The named checker validates fresh definitions and proves the expanded pure statement. No type definitions or infinity. |
| Proved in HOL Light | [Machine routines](SOUNDNESS.md) | Header, records, IDs, interned type and term construction, six declaration handlers, eight fixed-arity queues and a bounded reference-list decoder have local machine contracts. |
| Proved in HOL Light | [Claim intervals](proof/candidate.ml) and [EOF](proof/end_check.ml) | The x86 EOF path starting at byte 5,422 returns one only for the exact beta goal with no hypotheses, given the theorem store and dictionary invariants. |
| Differentially tested | [x86 projection](benchmark/projection/README.md#differential-check-of-the-assembly) | All slots, intermediate keys and masks match C on prime.50 and the first cut, pruned and unpruned. [Binder traversal](proof/close_verify.ml) has a machine proof. The cache loop and integration are outstanding. |
| Tested in C | [Projection and hypothesis operations](benchmark/projection/README.md) | Five runs per configuration on decoded declarations and claims. The separate assembly pass exercises the same binary-rule cases. |
| Proved in HOL Light | [x86 union with deletions](proof/merge_set.ml) | The call terminates on finite sentinel-terminated ID arrays. Success implies the exact set relation. Callers must establish meaningful IDs, term typing and duplicate-free claims. |
| Proved in HOL Light | [Driver and claim integration](proof/claim_handler.ml) | HT_VALIDATORS_SOUND reduces the check to one local validator contract per pending opcode. Claim parsing, publication, preservation and EOF are proved. |
| Proved in HOL Light | [U, R and B from x86 entry to return](proof/unary_semantic.ml) | The [6,877-byte checker](README.md#three-rule-executable) discharges all handler premises. Success implies acceptance, derivability and validity of the fixed beta goal. Requires a valid entry layout. Literal comparison can reject alpha variants. |
| Tested in an executable | [Eight-rule harness](tests/claims.c) | Its x86 code handles U, R, B and EOF. It uses C for V, E, F, P and Z. |
| Tested in an assembly harness | [All ten operand forms](tests/fixed.c) | The 5990-byte prefix adds S and T. A C observer checks operand identities and advances the theorem count. It skips inference validation. |
| Independent checks | [Claim diagnostic](RESULTS.md#comparing-hypothesis-lists) and [Fermat run](README.md#fermat) | Measurements use upstream tools. Segment checks leave dependencies to be linked. |
| Timing experiment | [Candle kernel replay](benchmark/candle/README.md#measurements) | Replays prime.50 and the first Fermat cut, pruned and unpruned. The [live replay](benchmark/candle/README.md#ten-closed-segments) linked ten cuts in one session. The reader and its report are unverified. |
| Missing | General proof-checking executable | Remaining machine inference checks, projected terms and sets, names, general goals, extension theory, complete executable and FLT replay with measured single-core performance. |

The next executable target uses the general driver for R, U, B, V, E, F, P and Z with checked claims and a fixed end goal. Unsupported instructions must reject. See [implementation order](NEXT_STEPS.md), [trust boundary](SOUNDNESS.md) and [reproduction instructions](README.md).
