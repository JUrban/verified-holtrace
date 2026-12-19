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

After [setup](README.md#reproduce), the following commands reproduce the intermediate stages.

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
