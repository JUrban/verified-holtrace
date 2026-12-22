# Earlier checkers and experiments

See the [current checker](README.md) for the general task theorem, FLT reproduction and timings.

| Evidence | Current scope |
|---|---|
| [Kernel](proof/kernel.ml) and [semantics](proof/semantic.ml) | Derivability and model validity for all ten resolved pure HOL instructions |
| [Extended reference](proof/full_fermat.ml) | Syntactic FLT theorem conditional on the HOL function accepting. [Independent signature, type definitions and witnesses](EXTENSIONS.md#declarations-and-witnesses). [Proof-producing evaluation](proof/full_examples.ml) checks a small polymorphic A/D trace. |
| [Single-file Fermat executable](RESULTS.md#single-core-extended-fermat-run) | `build/typed-wide` accepted the full pruned Fermat file on one core with the independent FLT goal and [26 fixed declarations](RESULTS.md#checking-the-fixed-flt-history). In [all six orders on one core](RESULTS.md#all-six-orders-on-one-core), filtered took 110.46 s median, C 127.23 s and wide 136.70 s. Filtered used 13.18% less time than C by median within-group ratio. The 26,057-byte filtered experiment and the [proved compact interner](SOUNDNESS.md#compact-filter-and-startup) are separate versions. |
| [Functional reference](proof/calculate.ml) | A total HOL function from bytes to rejection or the final pure HOL sequent. [Proof-producing evaluation](proof/evaluate.ml) covers all ten rules in one native example |
| [Set comparison](proof/claim_set_semantic.ml) | A separate sound pure checker compares claims modulo alpha conversion and hypothesis order. It retains the exact claimed syntax for subsequent rules. |
| [Projected checks](proof/projected.ml) | All ten rules compare locally nameless conclusions and sets of hypotheses. HOL Light proves equivalence to the set specification, including both forms of capture avoidance |
| [Streaming reference](proof/drain.ml) | Forward reading and evaluation proved equivalent to the pure reference checker on every byte list |
| [Framing](proof/record.ml) | Verified x86 routines for the file header and for splitting the next record into its opcode, payload and remaining input |
| [General driver](proof/claim_handler.ml) | The driver proof now covers claim parsing, validation, publication, state preservation and EOF given a validator contract for each opcode |
| [Classical library goals](EXTENSIONS.md#eta-and-choice) | [HT_PAIR_MACHINE and HT_MIDDLE_MACHINE](proof/classical_machine.ml) check two prefixes of prime.50 with a fixed axiom policy. [Measurements](RESULTS.md#classical-library-prefixes) |
| [EXISTS_UNIQUE](proof/exists_unique.ml) | `build/exists-unique` checks the first 9,379 claims of the Fermat trace, ending at the characterization of unique existence. The longer pre-X prefix remains a boundary test. |
| [MONO_EXISTS checker](EXTENSIONS.md#first-named-target) | Two adapters check the unchanged 2,724-claim prefix of prime.50 with [five or nine fixed equations](proof/flex_semantic.ml). [Fresh-process measurements](RESULTS.md#five-pinned-equations-and-checked-auxiliaries) |
| [Supplied goal](proof/specified_semantic.ml) | The caller chooses a typed term. Returning 1 implies derivability and Model validity for the exact term, with no hypotheses. |
| [Theorem names](proof/export_semantic.ml) | The [15,185-byte checker](SOUNDNESS.md#the-export-enabled-call) checks all ten rules and name records through return. It accepts pure.50 unchanged with the fixed beta goal. |
| [Ten-rule machine proof](proof/ten_semantic.ml) | Adds type instantiation (T). The [14,603-byte checker](SOUNDNESS.md#the-ten-rule-call) verifies capture avoidance and collapse of hypotheses through return. |
| [Nine-rule machine proof](proof/nine_semantic.ml) | Adds simultaneous term substitution (S) through publication and EOF. The [13,447-byte checker](SOUNDNESS.md#the-nine-rule-call) retains no external validator premises. |
| [Eight-rule machine proof](proof/eight_semantic.ml) | Covers R, U, B, V, E, F, P and Z with no external inference callback. A successful return entails acceptance, derivability and Model validity for the fixed goal. |
| [Seven-rule machine proof](proof/seven_semantic.ml) | Adds V and E to the five-rule driver. Both compare all three equations and validate the claimed hypothesis union. |
| [Five-rule machine proof](proof/inference_semantic.ml) | U, R, B, P and Z with projected hypothesis comparison. A successful return implies reference acceptance, derivability and Model validity for the fixed goal. |
| [Cached reflexivity proof](proof/cached_semantic.ml) | U, R, B with R modulo alpha, verified from empty tables through return. The target is still the exact beta theorem. |
| [Three-rule machine proof](proof/unary_semantic.ml) | U, R and B with literal terms. For arbitrary input, under the memory and entry conditions, a successful x86 return implies reference acceptance, derivability and Model validity. No handler premises remain. |
| [General EOF path](proof/end_check.ml) | x86 return of one from the last dispatcher on EOF implies the archive ends in the exact fixed sequent. Requires a valid archive and declaration stores. |
| [General declaration path](proof/boot.ml) | The driver, dispatch and six x86 handlers start with empty dictionaries. The proof still assumes correct nondeclaration and end-of-input handling |
| [Pending inferences](proof/pending.ml) | Stable operand slots for all ten pure rules, including substitution lists. [Eight fixed-arity instructions](proof/queue_route.ml) now have x86 queue handlers. A claim must still verify the inference |
| [Opaque definition checker](EXTENSIONS.md#implemented-constant-rules) | The streaming HOL function checks C and proves syntactic derivability in the resulting history. Fresh extensions preserve previously published theorems. |
| [Definition reader](proof/named.ml) and [extension design](EXTENSIONS.md) | A HOL function with exact user and constant names, transparent definitions and a second check of the expansion in pure HOL |
| [Native specification](proof/native.ml) | A relation over complete ASCII byte sequences, typed declarations, numeric references, inference lines, claims and names in pure HOL |
| [Machine proof](proof/bridge.ml) | x86-64 success implies acceptance by the native specification, derivability and model validity for the fixed goal, with no object axioms |
| [ID decoder](proof/index_contract.ml) | A separate verified x86 subroutine for all three ID encodings, including [base-32 scanning](proof/scan.ml), overflow, range checks and suffix length |
| [Word arena](proof/arena.ml) and [fetch](proof/fetch.ml) | Separate verified x86 routines for bounded append, lookup, and decoding a wire reference directly into a stored word |
| [Interning](proof/fast.ml) | A separate 55-byte x86 routine for canonical 64-bit keys with exact equality even when all keys collide |
| [Types](proof/typegraph.ml) and [terms](proof/dag.ml) | Canonical IDs, stable across insertion, related to HOL syntax by verified [node construction](proof/node.ml) |
| [Application](proof/apply.ml) | An x86 routine checks resolved function and argument references against the expected result type, then interns the term on success |
| [Binary term declarations](proof/extend.ml) | Separate x86 handlers for e and f payloads on a valid pure prefix, including ID decoding, type and binder checks, interning and reference-slot update |
| [Symbol lookup](proof/name.ml) | x86 interning of arbitrary nonempty byte strings with exact identity and preservation of old mappings |
| [Type slot updates](proof/publish.ml) | x86 insertion of a validated type key and its reference slot, including distinct capacity checks |
| [Type variables](proof/tyvar.ml) | x86 construction and publication of a type variable from the full payload of an a record |
| [Type constructors](proof/constructor.ml) | x86 reading, interning and publication of b payloads for bool, ind and fun |
| [Primitive constants](proof/constant.ml) | x86 parsing, type checking and publication of equality and choice on c records |
| [Term variables](proof/variable.ml) | x86 type lookup, exact name lookup and publication of d payloads |
| [Executable](src/launch.c) | The launcher reads stdin, calls the verified subroutine and reports success. Its I/O and allocation remain trusted |
| [Measurements](RESULTS.md) | Five single-core repetitions on shared inputs and three public C baselines |
| [FLT pipeline](scripts/fermat.sh) | [All 20 segments](RESULTS.md#linked-fermat-replays) checked by C, replayed in HOL Light and independently linked. Candle also replayed the full proof. The x86 theorem covers single files. The pruned single-file run needs no segment imports. |

## Earlier tests and examples

After [setup](REPRODUCE.md#build-and-prove-the-checker), the following commands reproduce the intermediate stages.

```sh
make -j2 prove         # earlier semantics, machine and extension suites
make core              # extract and C-check three prime.50 prefixes
make test-core         # check library prefixes and mutations
CPU=17 make test-typed-multi  # full multi.50 check, allow 10 GiB
CPU=17 make test-library-entry # Linux/GDB audits for prime and multi
build/pair-exists <build/pair-exists.50   # accepted PAIR_EXISTS_THM
CPU=18 taskset -c 18 make classical-benchmark
build/basis <build/mono-exists.50   # accepted MONO_EXISTS
make test-prex         # requires segment 1, checks EXISTS_UNIQUE and the prefix before X
make replay-prex       # independent HOL Light replay including that prefix
CPU=18 taskset -c 18 make basis-benchmark # five fixed equations
CPU=18 taskset -c 18 make core-benchmark  # C, automatic width and four forced widths
CPU=18 taskset -c 18 make unique-benchmark  # EXISTS_UNIQUE in segment 1
CPU=18 taskset -c 18 make prex-benchmark  # same comparison on the prefix before X
make replay            # HOL Light replay of fixtures, MONO_EXISTS and ONE_OR_PRIME
build/slice < tests/derive.50
make benchmark         # CPU=18 by default, override for a different CPU set
make profile
# After segment one and benchmark/segment.sh
make line-traces       # check opcodes, lengths and cursors on four traces
make fetch-traces      # check actual arena loads and cursor positions
make app-traces        # compare the application type check on six inputs
make comb-benchmark    # time application payloads, typing and insertion on segment one
make intern-benchmark  # isolate declared application keys and compare interning routines
make index-traces      # differential ID checks on four real traces
make scan-traces       # compare all magnitudes, including arities
make scan-benchmark    # isolated numeric decoding, results in build/scan.json
```

The example prints `verified |- (\p:bool. p) p = p`. A malformed, unsupported or wrong-target stream exits 100 without success output. The wrapper exits 111 on handled resource or I/O errors. An accepted run exits 0. See [DESIGN.md](DESIGN.md) for the exact grammar and [SOUNDNESS.md](SOUNDNESS.md) for the machine assumptions.

[pure.50](tests/pure.50) uses all ten pure rules to derive the same beta equation. Run `make semantic` to evaluate it inside HOL Light. Look for HT_PURE_FILE_SEMANTIC in build/semantic.log. The machine audit also evaluates the [streaming version](proof/stream_examples.ml) and eleven rejection cases directly in HOL Light. Look for HT_STREAM_CONCLUSION in build/machine.log. Both evaluations produce proofs. The standalone slice rejects that broader grammar.

For the minimal executable build use `make check`. This checks linkage only. Run `make prove` for the HOL proofs. A successful proof run writes `SEMANTIC_CHECKED`, `MACHINE_CHECKED`, `EXPORTS_CHECKED`, `SPECIFIED_CHECKED` and `OUTER_CHECKED` in `build/{semantic,machine,exports,specified,outer}.log`. The last stage (`make prove-outer`) checks the [definition-aware machine theorems](EXTENSIONS.md#extension-code-proofs) and compares all checker bytes with the linked executable. Run `make test-core` separately to check acceptance of the actual prefix. The build rejects OCaml load errors even if the toplevel exits zero. Proofs take minutes. For per-file CPU timings see [measured replay costs](RESULTS.md#cost-of-the-older-driver-proofs). `make clean` removes local executable products and preserves downloaded data and long-running traces.

## Adaptive table sizes

All six [library adapters](EXTENSIONS.md#first-named-target) use the same
18,877 checker bytes. The launcher chooses a [fixed mask per pool](SOUNDNESS.md#adaptive-bucket-selection)
from the input length. [Single-core medians](RESULTS.md#classical-library-prefixes)
were 2.643 ms for EXCLUDED_MIDDLE and 6.521 ms for PAIR_EXISTS_THM.
[Earlier measurements](RESULTS.md#five-pinned-equations-and-checked-auxiliaries)
cover the preceding axiom-free build.

## Ten-rule executable

```sh
make build/ten
build/ten <tests/ten.50
python3 tests/ten.py
# accepted |- (\p:bool. p) p = p
```

[HT_TEN_MACHINE](proof/ten_semantic.ml) covers all 14,603 bytes of
`.ht_inference` from entry through return. There is no inference callback.
The [call contract](SOUNDNESS.md#the-ten-rule-call) assumes initialized
tables, the stated memory layout and the supplied input bytes. The
launcher reads up to 1 GiB. See [the timings](RESULTS.md#ten-rule-executable)
for synthetic inputs and the commands to reproduce them.

[ten.50](tests/ten.50) uses all ten rules and changes the type of a
free variable under a binder. [The tests](tests/ten.py) include captured
variables, invalid pairs, merged hypotheses and a changed free name.
The checker accepts [pure.50](tests/pure.50) up to its last line. The final
`/!HT_PURE_BETA` name record still causes rejection. Library traces also
need definitions, axiom handling and a way to specify a different goal.

### Theorem names

```sh
make build/exports
build/exports <tests/pure.50
python3 tests/exports.py
make prove-exports
```

This separate build checks theorem references and interns names in a
dedicated dictionary. It rejects a repeated name, allows multiple names
for one theorem, and still checks the exact beta goal at EOF. [HT_EXPORTS_MACHINE](proof/export_semantic.ml)
covers this build from entry to return. The theorem names are annotations.
Its conclusion concerns the last sequent. The launcher and external memory
contract have the same role as in the ten-rule build.

### Separate typed goal

```sh
make build/specified
python3 scripts/goal.py tests/tcapture.json build/tcapture.goal
build/specified build/tcapture.goal <tests/tcapture.50
python3 tests/specified.py
make prove-specified
```

This build takes the expected goal from a second file. [The example](tests/tcapture.json)
specifies the equality of two copies of `\x':bool. x` where `x` remains free.
Changing the binder name changes the exact goal. The proposed conclusion
and all intermediate inferences still come from the trace. There must be
no hypotheses on the final theorem.

[The encoder](scripts/goal.py) translates a JSON syntax tree to 16-bit
little-endian tokens. Its input is independent of the trace, and it has no
role in checking proofs. [HT_SPECIFIED_MACHINE](proof/specified_semantic.ml)
covers the entire 15,185-byte checker call. For tokens encoding a term
`goal`, returning 1 proves reference acceptance of the same trace with
last sequent `([],goal)`, syntactic derivability and Model validity.
The adapter, translation from JSON and success message remain external.
See [the call contract](SOUNDNESS.md#the-separate-goal-comparison).

## Nine-rule executable

```sh
make build/nine
build/nine <tests/nine.50
python3 tests/nine.py
```

This adds simultaneous term substitution (S) to the eight-rule driver.
The [fixture](tests/nine.50) uses all nine rules and introduces new
terms between the substitution and its claim. The [tests](tests/nine.py)
also exercise capture avoidance, coinciding hypothesis images, first
match for repeated keys, malformed operands and pending rules at EOF.
The program uses the 1 GiB adapter and the same fixed beta goal. It
decodes T operands but rejects T claims. It lacks names, definitions,
axioms and general targets.

The [machine theorem](proof/nine_semantic.ml) covers all 13,447 bytes
of the linked checker from entry through return. The [caller
contract](SOUNDNESS.md#the-nine-rule-call) includes initialized tables,
disjoint storage and the input in memory. Run `make prove` for both
the proof and the linked-byte audit. Run `CPU=18 make nine-benchmark`
after `make reference` for the [paired synthetic runs](RESULTS.md#nine-rule-executable).
`CPU=18 make compact` repeats verification and timing with 19 bucket bits.
The 1 GiB adapter can reserve up to about 30.625 GiB of virtual memory
including the separate buffer for substitution operands.

## Eight-rule executable

```sh
make build/eight
build/eight <tests/eight.50
build/eight <tests/abs.50
python3 tests/eight.py
```

This driver verifies the eight fixed-arity pure rules. It adds
abstraction (F) to the seven-rule driver. The [first input](tests/eight.50)
exercises all eight. The [second](tests/abs.50) uses F with a nonempty
parent hypothesis. Both finish at the exact beta goal
`|- (\p:bool. p) p = p`. A successful return from the
[12,055-byte section](proof/eight_semantic.ml) uses no external
inference validation. See [the proof boundary](SOUNDNESS.md#the-eight-rule-call).
The default adapter caps input at 16 MiB. Use `make build/eight-large`
for a 1 GiB input limit with byte-identical checker and lookup sections.
It reads a private copy from stdin and limits each store to the smaller
of input length plus one and 2^28 entries. At maximum capacity this
reserves about 28.625 GiB of virtual address space. The launcher depends
on demand-zero allocation. See the [segment-sized synthetic
test](RESULTS.md#large-input-adapter). Substitutions,
definitions, names, axioms and general targets remain unsupported.
[Matched timings](RESULTS.md#eight-rule-executable) include shared
and distinct terms and a nonempty hypothesis case. `make compact`
replays the proofs and repeats the benchmark with [fewer hash
buckets](RESULTS.md#fewer-hash-buckets) for small dictionaries.

## Seven-rule executable

```sh
make build/seven
build/seven <tests/seven.50
python3 tests/seven.py
```

This driver adds transitivity (V) and application congruence (E) to
the [five-rule checker](#five-rule-executable). It looks up the two
parent theorems and compares all three equations using cached alpha
classes. The [machine theorem](proof/seven_semantic.ml) covers all
seven rules through return for the same fixed beta goal. See the
[proof boundary](SOUNDNESS.md#the-seven-rule-call). Two proper
prefixes of this fixture already derive the target at complete
record boundaries. The test checks every truncation point.

## Five-rule executable

```sh
make build/inference
build/inference <tests/binary.50
python3 tests/inference.py
```

This driver adds equality modus ponens (P) and deduction antisymmetry
(Z) to U, R and B. It checks both operands from previous accepted
claims. It compares conclusions modulo alpha for R, P and Z, checks
the Boolean types and distinctness of the proposed hypotheses and
checks the union with opposite deletion on Z. See the [proof for the
linked section](proof/inference_semantic.ml), [caller obligations](SOUNDNESS.md#the-inference-call)
and [real-trace hypothesis tests](benchmark/projection/README.md#checking-the-complete-hypothesis-path).
It still checks an exact fixed beta goal. Other rules reject.

## Three-rule executable

```sh
make build/unary
build/unary <tests/unary.50
```

This separate development binary uses the general driver and accepts the fixed beta goal. It checks assumption, reflexivity and beta conversion with exact named terms. Other pending opcodes are rejected at claim validation. The [adapter](src/unary_launch.c) reads at most 16 MiB. It uses exit status 100 on rejection and 111 on handled resource or I/O errors. Success prints `accepted` and the target. [HT_UNARY_MACHINE](proof/unary_semantic.ml) covers the 6,877 bytes from entry through return. The [memory layout, initialized context, I/O and reporting](SOUNDNESS.md#the-complete-three-rule-call) remain caller obligations. The proof establishes soundness. Valid alpha variants may still be rejected.

### Cached reflexivity executable

`make build/cached && python3 tests/cached.py` exercises a second version
of the driver. Before each claim it [fills the cache](src/precache.S)
through the last named record. The [R validator](src/refl.S) compares
both sides of the claimed equation to the operand using projected IDs.
U, B and the final goal retain their literal checks. The integration
test accepts renamed binders across declarations, rejects free variable
changes, and then checks the exact beta goal. The adapter reserves one
projected record per input byte plus one and allows 64 recursive visits
per reserved record across the run. Exhaustion rejects. [HT_CACHED_MACHINE](proof/cached_semantic.ml)
covers the 7,903 bytes of this version of the checker. A successful
return under the [entry conditions](SOUNDNESS.md#the-cached-call) implies
reference acceptance, derivability and Model validity of the fixed
goal. The adapter and I/O remain external.

## Detailed evidence by milestone

The rows below record results for earlier programs and individual
components at the time of each milestone. For the recommended executable,
its proof and open work, see [current status](STATUS.md).

| Evidence | Scope | Boundary |
|---|---|---|
| Proved in a clean HOL Light session | [General typed call](proof/typed_assembly.ml) | HT_TASK_MACHINE quantifies over a closed goal, three well-typed closed axiom statements and a required [declaration list](proof/typed_requirements.ml). The updated FLT corollary retains its exact names. The wide and compact calls and all three corollaries passed [fresh replays](RESULTS.md#generalized-call-replay). |
| Proved in a clean HOL Light session | [Machine semantics](SOUNDNESS.md#semantic-corollaries) | HT_START_MODEL_MACHINE and HT_TYPED_MODEL_MACHINE additionally construct an inhabited model of the accepted FLT history given a universe with an infinite small domain. The [prefix proof](proof/fermat_existence.ml) covers all three exact axiom statements. The [functional, wide and compact proofs](RESULTS.md#generalized-call-replay) all passed clean replays at `90baa45`. |
| Proved in a clean HOL Light session | [Host arithmetic](SOUNDNESS.md#fermat-in-host-arithmetic) | HT_START_ARITH_MACHINE and HT_TYPED_ARITH_MACHINE derive the literal statement in host arithmetic on success given the same universe assumption. The [functional theorem](proof/host_fermat.ml) passed a clean replay at `d93b6b0`. All four [fresh machine replays](RESULTS.md#semantic-proof-replay) passed at `f8785d8`. This includes the linked locality image that checked pruned FLT. |
| Proved in a clean HOL Light session | [Direct projection](RESULTS.md#keeping-the-projected-ids-unchanged) and [bucket locality](RESULTS.md#inline-locality-build) | Both `make prove-mask` and `make prove-near` passed at `8ecac1b`, including HT_START_MODEL_MACHINE. The executable and section comparisons passed for both. [Five locality pairs](RESULTS.md#matched-runs-with-bucket-locality) gave 74.13 s median against 122.05 s for the C snapshot control, paired ratio 0.607. |
| Proved in a clean HOL Light session | [Fused record reader](RESULTS.md#record-reader-experiment) | `make prove-frame` passed from scratch at `6e9b37f` and `1c3b054` through the linked task, FLT, prime, Jordan, model and arithmetic theorems. Both `typed-scan` launchers use exactly the same verified image. |
| Measured | [Locality without page advice](RESULTS.md#locality-without-page-advice) | `typed-near-base` finished first in all five pairs against unmodified C. The medians were 88.41 s and 136.00 s. All ten page samples showed 0% coverage. |
| Measured | [Neither program requests huge pages](RESULTS.md#no-page-advice-in-either-program) | Five alternating pairs on pruned FLT gave 129.22 s median for `typed-start-base` and 139.24 s for unmodified C. The entire checker image matches `typed-start`. All ten samples had zero huge-page coverage. |
| Measured | [Nearly full huge-page coverage](RESULTS.md#nearly-full-huge-page-coverage-in-both-programs) | Five alternating pairs gave 86.54 s median for `typed-start` and 115.28 s for C with reserved vectors and input snapshot. Coverage exceeded 99.79% in every sample. |
| Measured | [Page size](RESULTS.md#transparent-huge-pages-and-hardware-counters) and [named dictionary reuse](RESULTS.md#measuring-reuse-in-the-named-dictionary) | Single full-file trials with counters took 108.83 s with the huge page hint and the original wide checker bytes, 93.77 s with the hint and compact filtering. The separate reuse experiment found no advantage at 32 MiB. It supplies no proof result. |
| Proved in a clean HOL Light session | [Startup](proof/startup_code.ml) | The 125-byte prefix initializes both type records, the compact bucket, the character table pointer and the ind operator. The [audit](tests/entry.py) overwrites all 13 destinations before the first instruction and checks them at the driver. HT_START_TASK_MACHINE, HT_START_MACHINE and the image audit all passed from scratch. |
| Tested in an executable | [Filtered interner](RESULTS.md#all-six-orders-on-one-core) | Filtered finished first in all six orders on CPU 17. Median times were 110.46 s filtered, 127.23 s C and 136.70 s wide. By median within-group ratio filtered used 13.18% less time than C and 19.31% less than wide. The 26,057-byte version still needs a machine proof. The [compact version](proof/compact.ml) passed the full FLT call proof with a shorter routine. |
| Tested in an executable | [Single-core pruned Fermat](RESULTS.md#checking-the-fixed-flt-history) | `build/typed-wide` accepted the full 3,915,837,298 bytes with the FLT goal, axiom policy and 26 required declarations. The same executable accepted the [unpruned file](RESULTS.md#single-file-fermat-proof) with 207,386,250 claims and 34 type introductions. The [six groups](benchmark/triples.json) put it 7.59% behind C. The [T matcher](SOUNDNESS.md#the-ten-rule-call) can reject a valid comparison above 2^26 visits after unfolding sharing. |
| Proved in a clean HOL Light session | [Typed entry through return](proof/typed_assembly.ml) | HT_TYPED_MACHINE connects the 25,981 bytes to [direct-calculus FLT](proof/plain_fermat.ml). Startup from the concrete memory layout, the declaration hook's routing, loop frame and EOF are discharged. The [A](proof/typed_subset.ml), [D](proof/typed_companion.ml), [b](proof/typed_type_slot.ml), [d](proof/typed_user.ml), [a, e, f](proof/typed_decl.ml), [c](proof/typed_const.ml), [C](proof/typed_c.ml), [X with its t](proof/typed_x.ml) and t for [subset laws](proof/typed_law.ml) and [constant definitions](proof/typed_defclaim.ml) cases are discharged. [HT_TD_NORMAL_CASE](proof/typed_normal.ml) covers inference requests, ordinary claims, exports and rejection of other tags. Both wide and compact have passed this proof. The 26,057-byte experiment is separate. |
| Proved in HOL Light | [Fixed FLT declarations](proof/typed_pins.ml) | The 26 expected formulas identify the required entries in an indexed history. [HT_ANCHOR_FINISH](proof/anchor_finish.ml) checks the cursor update after publication of a declaration fact. [Dispatch and EOF](proof/anchor_route.ml) are checked against the x86 bytes. |
| Proved in HOL Light | [Type records](proof/typed_b.ml) and [subset installation](proof/typed_a.ml) | The typed gate now checks b and A from dispatch through return, including the private type marker discipline and pending-request checks. |
| Proved in HOL Light | [D dispatch](proof/typed_d.ml) and [subset claim dispatch](proof/typed_t.ml) | From the typed gate entry, D checks for conflicting pending requests and resolves the reference. Under a pending A or D, t publishes exactly the requested law. |
| Proved in a clean HOL Light session | [Two library instances](proof/typed_libraries.ml) | HT_PRIME_MACHINE and HT_JORDAN_MACHINE specialize the general theorem to the decoded closed statements under the same axiom policy in each checked theory. The adapter supplies zero required declarations for these tasks. The [entry audit](tests/entry.py) passed on both files. The [linked starter versions](SOUNDNESS.md#library-instances) passed a [clean replay](RESULTS.md#linked-startup-trial) at `7dbcb77`. |
| Tested in an executable | [Second library](RESULTS.md#a-second-library-under-the-t-visit-limit) | The same wide checker section passed multi.50 through JORDAN_SCHOENFLIES_S2, including 28,085,600 claims. The target uses the trace's definitions. |
| Tested in an executable | [Dependency regressions](tests/anchors.py) | The pruned prefix through <= passes and four altered histories fail despite the same final equation. |
| Tested in an executable | [Extended driver](RESULTS.md#extended-driver-on-prime50) | `build/typed` checks the entire 91,068-claim prime.50 file, including the three X records, six A/D pairs and the exact ONE_OR_PRIME statement. [Comparison vectors](proof/typed_goals.ml) are computed independently. The general call proof includes this goal. Its mathematical dependencies still need separate pins. |
| Proved in HOL Light | [Fixed target](proof/machine.ml) | The actual x86 walker and checked table accept only a restricted native grammar. Success implies derivability and validity of the fixed beta theorem. The C launcher, memory contract and I/O remain external. |
| Proved in HOL Light | [Exact pure checker](proof/calculate.ml) and [streaming equivalence](proof/drain.ml) | All ten rules. Exact hypothesis lists and syntax can reject valid traces. Model's fresh-name choice is abstract. |
| Proved in HOL Light | [Set comparison](proof/claim_set_semantic.ml) and [streaming equivalence](proof/set_stream.ml) | All ten rules and changes of sequent representatives. Checks both inclusions modulo alpha and rejects duplicate claimed assumptions. A separate reference function with its own soundness theorem. |
| Proved in HOL Light | [Locally nameless terms](proof/local.ml) and [direct checks](proof/direct.ml) | Equality implements Model alpha equivalence. [All ten projected tests](proof/projected.ml) agree with the set checker, including term and type substitution with no fresh-name search. [Packed keys](proof/local_graph.ml) and [safe filter misses](proof/free_mask.ml) are proved. The [x86 interner](proof/lintern.ml) preserves the projected graph and its masks on success. |
| Proved in HOL Light | [Transparent constants](proof/named.ml) | The named checker validates fresh definitions and proves the expanded pure statement. No type definitions or infinity. |
| Proved in HOL Light | [Opaque constants](EXTENSIONS.md#implemented-constant-rules) | The streaming reader proves syntactic derivability in its checked history. A fresh declaration preserves earlier proofs. [Conservativity](proof/expansion_sound.ml) holds for all checked constant histories. [Statement identity](proof/expansion_slice.ml) needs only a checked subhistory covering the target dependencies. |
| Proved in HOL Light | [Adaptive interning](SOUNDNESS.md#adaptive-bucket-selection) | Capacity fixes each bucket mask. [Three library prefixes](RESULTS.md#five-pinned-equations-and-checked-auxiliaries) use the same checker bytes. The width heuristic and allocation are in C. |
| Proved in HOL Light | [Constant uses](proof/scheme_return.ml) and [pinned history](proof/core_history.ml) | A successful 300-byte x86 comparison supplies a simultaneous type instance. All nine definitions in the MONO_EXISTS target pass the object-logic history check. |
| Proved in HOL Light | [Definition body](proof/seal_return.ml) | The 417-byte x86 routine checks closure and type variable coverage for any body and its actual type. [Entry contract](EXTENSIONS.md#checking-a-definition-body). Auxiliary C records use this check. |
| Proved in HOL Light | [Named regions](SOUNDNESS.md#named-regions) | HT_NAMED_ENSURES frames invariants with disjoint read and write regions. HT_ARENA_REUSE preserves live cells across reuse of the suffix. Reachability of stored IDs needs a separate proof. |
| Local x86 proofs | [Type constructors](EXTENSIONS.md#machine-type-applications) | [HT_B_PROPER](proof/type_store.ml) proves reference record agreement and proper slots for primitive and introduced types, assuming an installed directory. No slot exposes the raw marker ID. [All joined Fermat type rows](RESULTS.md#type-ids-on-real-traces) passed a separate differential harness. |
| Local x86 proofs | [Subset type support](EXTENSIONS.md#declarations-and-witnesses) | [HT_AINSTALL_MACHINE](proof/ainstall.ml) proves the 2,899-byte A payload routine through the witness check, theory extension, construction and installation of both schemes, and preservation of old IDs and the proof archive. [HT_BIJUSE_MACHINE](proof/bijuse.ml) checks uses of the new constants at proper type instances. [HT_BIJCLAIM_MACHINE](proof/bijclaim.ml) verifies both bijection conclusions given a selected companion and a single claim slot. [HT_DREAD_MACHINE](proof/dread.ml) verifies D reference decoding. [HT_BIJTHEOREM_MACHINE](proof/bijtheorem.ml) decodes the native claim payload, selects the companion and publishes the theorem. |
| Local x86 proofs | [Extension routines](EXTENSIONS.md#extension-code-proofs) | Covers the ordinary-step guards, lookup, suffix and equation comparison, declaration index writes and theorem publication under their respective entry conditions. |
| Proved in HOL Light | [MONO_EXISTS](EXTENSIONS.md#first-named-target) | [HT_OUTER_MACHINE](proof/outer_machine.ml) covers the call from entry through return for any supplied, well-formed definition history and goal. The specialization checks the [fixed inputs](proof/core_history.ml). Success implies syntactic derivability with no hypotheses in that history. |
| Proved in HOL Light | [EXISTS_UNIQUE](proof/exists_unique.ml) | `build/exists-unique` checks 9,379 claims of the first Fermat cut. HT_EXISTS_UNIQUE_SEMANTIC gives pure derivability and Model validity for the expanded unique-existence characterization. |
| Proved in a clean HOL Light session | [Model-relative soundness](proof/fermat_model.ml) | [HT_MODEL_SOUND](proof/subset_model.ml) handles all ten rules and the declaration facts. HT_FLT_CHECK_VALID gives truth in every model of the checked history with the three permitted axioms. [HT_INHABITED_MODEL](proof/interpret_history.ml) constructs models under a prefix condition on the axioms. |
| Reference policy | [Foundation statements](EXTENSIONS.md#foundation-policy) | Typed eta, choice and infinity statements, checked dependencies and finite-domain obstruction proved. The general machine theorem requires the supplied policy to satisfy these constraints. The earlier finite-individual model cannot interpret infinity. |
| Proved in HOL Light | [Eta and choice](EXTENSIONS.md#eta-and-choice) | [HT_MIDDLE_MACHINE and HT_PAIR_MACHINE](proof/classical_machine.ml) specialize the x86 policy to the two exact typed statements. The launcher disables the infinity slot. Only paired latest-slot X and t encodings are supported. |
| Proved in HOL Light | [Five retained equations](proof/flex_semantic.ml) | `build/basis` checks MONO_EXISTS with four auxiliary definitions. HT_BASIS_SEMANTIC gives pure derivability and Model validity after expanding with five fixed equations. |
| Proved in HOL Light | [Fermat prefix before the first X](proof/prex.ml) | `build/prex` uses identical checker bytes. [HT_PREX_SEMANTIC](proof/outer_semantic.ml) pins ten definitions and an unnamed reflexivity goal. [9,640 claims](RESULTS.md#fermat-prefix-before-the-first-x) end before any axiom or type definition. |
| Proved in HOL Light | [Machine routines](SOUNDNESS.md) | Header, records, IDs, interned type and term construction, six declaration handlers, eight fixed-arity queues and a bounded reference-list decoder have local machine contracts. |
| Proved in HOL Light | [Claim intervals](proof/candidate.ml) and [EOF](proof/end_check.ml) | The x86 EOF path starting at byte 5,422 returns one only for the exact beta goal with no hypotheses, given the theorem store and dictionary invariants. |
| Proved in HOL Light | [744-byte x86 projection](proof/project_return.ml) | Covers the cache loop, [recursive close](proof/close_verify.ml) and interning. [Differential tests](benchmark/projection/README.md#differential-check-of-the-assembly) matched C on all slots, intermediate keys and masks on prime.50 and the first cut, pruned and unpruned. |
| Proved in HOL Light | [793-byte x86 alpha comparison](proof/alpha_return.ml) | Includes projection. Given two valid named IDs and initialized storage, returns 1 for alpha-equivalence, 2 for inequality or 0 on failure. The cached driver fills all IDs at once. |
| Proved in HOL Light | [Separate typed goal](proof/specified_semantic.ml) | All ten rules, names and the [316-byte comparator](proof/expect_return.ml) in one [15,185-byte call](SOUNDNESS.md#the-separate-goal-comparison). The caller supplies the [encoding](proof/expect_tokens.ml) of the expected term. |
| Proved in HOL Light | [Theorem names](proof/export_semantic.ml) | All ten rules and name records in [15,185 bytes](SOUNDNESS.md#the-export-enabled-call), with the fixed goal and adapter obligations. [Tests](tests/exports.py) include the complete [pure.50](tests/pure.50). No name-based import or target selection. |
| Proved in HOL Light | [Ten-rule driver](proof/ten_semantic.ml) | [14,603 bytes](HISTORY.md#ten-rule-executable), all ten rules through publication and EOF. Fixed beta goal. The [1,142-byte T validator](SOUNDNESS.md#the-ten-rule-call) resolves operands and checks the full sequent. |
| Proved in HOL Light | [T comparison](proof/treturn.ml) | The 616-byte comparator checks one projected term against its type instance given a valid dictionary and pair table. |
| Proved in HOL Light | [Nine-rule driver](proof/nine_semantic.ml) | [13,447 bytes](HISTORY.md#nine-rule-executable), the eight fixed rules plus term substitution S. Checks capture avoidance and both hypothesis inclusions. Same fixed goal and adapter obligations. T claims reject. |
| Proved in HOL Light | [Eight-rule driver](proof/eight_semantic.ml) | [12,055 bytes](HISTORY.md#eight-rule-executable), U, R, B, P, Z, V, E and F. General driver through return with no validator premises. Same fixed goal and adapter obligations. [Two table sizes](RESULTS.md#fewer-hash-buckets) replayed from scratch. |
| Proved in HOL Light | [Seven-rule driver](proof/seven_semantic.ml) | [11,100 bytes](HISTORY.md#seven-rule-executable), U, R, B, P, Z, V and E. Includes the middle-term and application checks. Same fixed goal and caller obligations as below. |
| Proved in HOL Light | [Abstraction precheck](proof/free_run.ml) | [241 bytes](SOUNDNESS.md#abstraction-precheck). F resolves the parent, checks the binder tag and verifies the free-variable condition with bounded scratch. The seven-rule driver excludes F. |
| Proved in HOL Light | [Five-rule driver](proof/inference_semantic.ml) | [9,211 bytes](HISTORY.md#five-rule-executable), U, R, B, P and Z. Covers the conditional branches, projection, parents, conclusions, hypotheses and EOF through return. No rule premises remain. The same fixed goal and external adapter obligations apply. |
| Proved in HOL Light | [Driver with cached reflexivity](proof/cached_semantic.ml) | [7,903 bytes](HISTORY.md#cached-reflexivity-executable) from entry to return. U, R, B with R modulo alpha. Starts with empty tables. No validator or claim-handler premise remains. Same fixed goal and external adapter as before. |
| Proved in HOL Light | [S validator](proof/srule_run.ml) | [810 bytes](SOUNDNESS.md#s-validator) through return. On decoded pairs, stable tables and identified archive ranges, success implies the reference HInst step. This call has a standalone harness. The nine-rule program calls it after projection. |
| Proved in HOL Light | [S operands](proof/sbind_loop.ml) | [96 bytes](SOUNDNESS.md#s-operand-preparation) from an array of decoded slot pairs to checked projected bindings and mask. Requires a stable view of the term store. |
| Proved in HOL Light | [S conclusion and hypothesis comparison](proof/sclaim_run.ml) | [451 bytes](SOUNDNESS.md#s-claim-comparison) through return. Assumes valid bindings, projections and list ranges. Success gives equality of the conclusion image and both hypothesis sets after substitution. Separate from the driver. |
| Proved in HOL Light | [S comparison](proof/sreturn.ml) | [254 bytes](SOUNDNESS.md#projected-substitution-comparison) through return. A match implies the projected substitution equation. Requires valid keys, masks and pairs. |
| Tested on extracted claims | [S and T comparison](benchmark/projection/README.md#substitution-on-projections) | The C prototype checks images directly. The [S assembly](src/smatch.S) agrees on individual comparisons. Operand validation and the hypothesis search are outside that routine. The nine-rule driver integrates S. |
| Tested in C | [Projection and hypothesis operations](benchmark/projection/README.md) | Five runs per configuration on decoded declarations and claims. The separate assembly pass exercises the same binary-rule cases. |
| Proved in HOL Light | [x86 union with deletions](proof/merge_set.ml) | The call terminates on finite sentinel-terminated ID arrays. Success implies the exact set relation. Callers must establish meaningful IDs, term typing and duplicate-free claims. |
| Proved in HOL Light | [381-byte binary hypothesis check](proof/sets.ml) | From valid archive ranges, checks Boolean type tags, distinct projected keys and the union with optional deletion. Given conclusion agreement, success implies the reference claim relation. [Measurements](benchmark/projection/README.md#checking-the-complete-hypothesis-path) cover real hypothesis lists. The rule-specific conclusion checks are separate. |
| Proved in HOL Light | [Driver and claim integration](proof/claim_handler.ml) | HT_VALIDATORS_SOUND reduces the check to one local validator contract per pending opcode. Claim parsing, publication, preservation and EOF are proved. |
| Proved in HOL Light | [U, R and B from x86 entry to return](proof/unary_semantic.ml) | The [6,877-byte checker](HISTORY.md#three-rule-executable) discharges all handler premises. Success implies acceptance, derivability and validity of the fixed beta goal. Requires a valid entry layout. Literal comparison can reject alpha variants. |
| Tested in an executable | [Eight-rule harness](tests/claims.c) | Its x86 code handles U, R, B and EOF. It uses C for V, E, F, P and Z. |
| Tested in an assembly harness | [All ten operand forms](tests/fixed.c) | The 5990-byte prefix adds S and T. A C observer checks operand identities and advances the theorem count. It skips inference validation. |
| Independent kernel replay | [Full pruned file](RESULTS.md#independent-kernel-replay-of-the-pruned-file) | Fresh HOL Light checked every claim without imports and confirmed the exact closed FLT conclusion and unchanged axioms. |
| Independent checks | [Claim diagnostic](RESULTS.md#comparing-hypothesis-lists) and [Fermat run](REPRODUCE.md#fermat) | [All 20 cuts](benchmark/segments-20.json) passed C and HOL Light replay. The Python linker resolved the imports and identified the same three axioms. The machine theorem concerns single files. |
| Timing experiment | [Single-file Fermat proofs](RESULTS.md#single-file-fermat-proof) | C accepted five runs each. Medians were 235.43 s joined and 137.36 s pruned. No independent axiom or target check in the C timing. |
| Timing experiment | [Candle kernel replay](benchmark/candle/README.md#measurements) | Replays prime.50 and the first Fermat cut, pruned and unpruned. The [full replay](benchmark/candle/README.md#fermats-last-theorem) linked all 20 cuts and matched the closed FLT statement and three axioms. The reader and its report are unverified. |
| Proved in HOL Light | [Name freshness](proof/manifest_fresh.ml) and [equation decoding](proof/defhead_equation.ml) | The 114-byte manifest guard rejects repeated or reserved names. The 231-byte equation test identifies the typed body and checks the name. |
| Proved in HOL Light | [Auxiliary definitions](EXTENSIONS.md#auxiliary-declarations) | [HT_FLEX_MACHINE](proof/outer_machine.ml) checks arbitrary mixtures of pinned and name-only rows. [HT_FLEX_SEMANTIC](proof/flex_semantic.ml) identifies the expanded goal using a well-formed retained history covering its dependencies. |
| Proved in HOL Light | [Direct type syntax](EXTENSIONS.md#direct-type-syntax) | Bijection for proper types, type substitution, instance matching and [term typing](proof/plain_language.ml). [HT_SCHEME_PLAIN](proof/scheme_plain.ml) gives the x86 result in that syntax. [HT_XPROOF_PLAIN](proof/plain_context.ml) and [HT_TRANSLATE_THEORY](proof/plain_theory.ml) lift the ten rules, declaration equations and earlier witnesses. |
| Proved in HOL Light | [Typed subset declarations](proof/type_rules.ml) and [independent FLT slice](proof/fermat_slice.ml) | [HT_FLT_SIGNATURE](proof/fermat_goal.ml) checks the selected equations and type predicates. HT_FLT_WITNESSES requires earlier derivations for all subset types. [Semantic extension](EXTENSIONS.md#model-extension) is open. |
| Proved in HOL Light | [Single-file functional reference](proof/full_fermat.ml) | HT_FLT_CHECK_SOUND gives syntactic derivability from acceptance for any bytes, with checked declarations and a fixed goal. [HT_FLT_CHECK_PLAIN](proof/plain_fermat.ml) gives a direct typed theory and derivation with all 26 dependencies pinned. [Polymorphic A/D example](proof/full_examples.ml). The full trace is checked by machine execution. HOL Light evaluates only small fixtures directly. |
