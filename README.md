# verified-holtrace

The current checker is [`build/typed-compact-thp`](src/typed_launch.c), a single-core x86-64 HOLTrace checker. The [HOL Light call theorem](proof/typed_assembly.ml) covers its 25,981-byte checker section from entry through return. For any input bytes, under the [layout and startup assumptions](SOUNDNESS.md#composition-of-the-typed-driver), returning 1 implies a derivation of the [independently specified Fermat statement](proof/plain_fermat.ml) with no hypotheses. The permitted axioms are eta, choice and infinity. No inference handler, declaration handler or other validation procedure remains a premise. The proof uses Harrison's HOL Light and s2n-bignum framework. See the [project specification](HANDOFF.md).

The [clean compact replay](RESULTS.md#compact-machine-proof-replay) passed without checkpoints. Its checker bytes and character table match the Linux page-hint build that [accepted pruned FLT in 93.77 s](RESULTS.md#transparent-huge-pages-and-hardware-counters) on one core. This is a single timing under proof load. The [original wide build](RESULTS.md#clean-machine-proof-replay) passed two clean replays. The C adapters, process environment and printed report are outside the call theorem.

**[Technical report](REPORT.md)** · [One-page status](STATUS.md) · [Trust boundary](SOUNDNESS.md#fermat-trust-boundary) · [Claim comparisons on real traces](RESULTS.md#comparing-hypothesis-lists) · [Candle timings](benchmark/candle/README.md#measurements) · [Next executable milestone](NEXT_STEPS.md)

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

## Reproduce

Use x86-64 Linux. The tested host has Ubuntu 24.04, GCC 13.3, binutils 2.42, GNU Make, git, curl, tar, gzip, zstd, Python 3.12, GMP development headers, OCaml 4.14.1 with findlib, camlp5 8.02.01 and camlp-streams. Zarith builds locally. Use an ordinary user account and a path without spaces. The public baseline needs several GB of disk and about 6 GiB free memory. The FLT pipeline is larger.

```sh
make setup             # fetch pinned sources, build HOL Light and C, unpack public inputs
make test              # build, compare linked code and data, run regressions and fuzz
make prove-typed       # original 28-bit checker and call theorem
make prove-compact     # compact interner, typed call and linked starter
make typed-compact-thp # same compact checker bytes with Linux page advice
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

For the original wide Fermat theorem use `make prove-typed` and check for `TYPED_CHECKED`. This builds in a fresh `build/wide28-*` directory and copies the executable and extracted checker section to `build/typed-wide` and `build/typed-wide.bin`. To run that exact executable after [preparing the input](#fermat), use `taskset -c 17 build/typed-wide fermat build/fermat-pruned.50`. Choose an available core in place of 17.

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

## Incremental HOL Light sessions

For local development after setup and `make check`, [the optional installer](scripts/dmtcp.sh) builds [DMTCP 4.2.0](https://github.com/dmtcp/dmtcp/tree/f8009ce7b4ad211311ca2f72a929b975e4aa1155) into the ignored build directory. Use [checkpoint.py](scripts/checkpoint.py) to reuse a prefix in an independent HOL process.

```sh
scripts/dmtcp.sh
scripts/checkpoint.py --save foundation
scripts/checkpoint.py --from foundation --save prefix proof/fetch.ml proof/terms.ml
scripts/checkpoint.py --from prefix --save native proof/args.ml proof/apply.ml
scripts/checkpoint.py --from native --save comb proof/comb.ml
scripts/checkpoint.py --from comb --save result proof/result.ml
scripts/checkpoint.py --from result --save emit proof/emit.ml
scripts/checkpoint.py --from emit --save finish proof/finish.ml proof/declaration.ml
scripts/checkpoint.py --from finish --save fullbinary proof/abstraction.ml
scripts/checkpoint.py --from fullbinary --save extend proof/extend.ml
scripts/checkpoint.py --from extend --save names proof/names.ml
scripts/checkpoint.py --from names --save nameloop proof/name_loop.ml
scripts/checkpoint.py --from nameloop --save symbols proof/name.ml
scripts/checkpoint.py --from symbols --save publish proof/publish.ml
scripts/checkpoint.py --from publish --save tyvar proof/tyvar.ml
scripts/checkpoint.py --from tyvar --save token proof/token.ml
scripts/checkpoint.py --from token --save fun proof/fun.ml
scripts/checkpoint.py --from fun --save tycon proof/tycon.ml
scripts/checkpoint.py --from tycon --save constructor proof/constructor.ml
scripts/checkpoint.py --from constructor --save atom proof/atom.ml
scripts/checkpoint.py --from atom --save typed proof/typed_fetch.ml
scripts/checkpoint.py --from typed --save variable proof/variable.ml
scripts/checkpoint.py --from variable --save unfun proof/unfun.ml
scripts/checkpoint.py --from unfun --save predicate proof/predicate.ml
scripts/checkpoint.py --from predicate --save primitive proof/primitive.ml
scripts/checkpoint.py --from primitive --save constant proof/constant.ml
scripts/checkpoint.py --from constant --save drain proof/drain.ml
scripts/checkpoint.py --from drain --save record proof/record.ml
scripts/checkpoint.py --from record --save drive proof/drive.ml
scripts/checkpoint.py --from drive --save control proof/drive_verify.ml
scripts/checkpoint.py --from control --save dispatch proof/dispatch.ml
scripts/checkpoint.py --from dispatch --save wrapb proof/wrapb.ml
scripts/checkpoint.py --from wrapb --save wrapa proof/wrapa.ml
scripts/checkpoint.py --from wrapa --save wrapterm proof/wrapterm.ml
scripts/checkpoint.py --from wrapterm --save wrapd proof/wrapd.ml
scripts/checkpoint.py --from wrapd --save stores proof/stores.ml
scripts/checkpoint.py --from stores --save protect proof/protect.ml
scripts/checkpoint.py --from protect --save preserve proof/preserve.ml
scripts/checkpoint.py --from preserve --save layout proof/layout.ml
scripts/checkpoint.py --from layout --save route proof/route.ml
scripts/checkpoint.py --from route --save room proof/room.ml
scripts/checkpoint.py --from room --save handler proof/handler.ml
scripts/checkpoint.py --from handler --save keep proof/keep.ml
scripts/checkpoint.py --from keep --save remainder proof/remainder.ml
scripts/checkpoint.py --from remainder --save boot proof/boot.ml
scripts/checkpoint.py --from boot --save operands proof/pending.ml
scripts/checkpoint.py --from operands --save pairdecode proof/duo.ml
scripts/checkpoint.py --from pairdecode --save queued proof/queue_route.ml
scripts/checkpoint.py --from queued --save state proof/state.ml
scripts/checkpoint.py --from state --save queued_boot proof/queue_boot.ml
scripts/checkpoint.py --from queued_boot --repl
```

Use `--repl` to enter HOL Light after restoring the checked prefix. Terminate phrases with `;;` and end the session with EOF. The helper records a log for every worker. If combined with `--save`, only the checked prefix is saved. Any subsequent interactive commands are local to the worker and are outside the audit.

Saving requires an unused name. Omit `--save` to test edits repeatedly. To change a loaded file, start from a checkpoint before that file. Independent processes can use the same parent with different output names. Each has a private coordinator, log and output directory. Commands load proofs from the x86 working directory. Load the complete machine driver only after generating the two Model copies used by [the clean run](scripts/prove.sh).

Some DMTCP restarts on the development host have died with signal 11. The helper retries snapshot creation when DMTCP reports an inconsistent allocator. That precaution has not eliminated all failures. For a failed restore, start further back in the chain, for example with `scripts/checkpoint.py --from handler proof/queue_route.ml`. A failed run provides no proof result.

These images contain live process memory and are executable local artifacts. Use only your own images at the same path on the same host. The helper checks repository pins, recorded proof files, referenced objects and image hashes to catch stale caches. It runs `check_axioms()` and checks for load errors. It cannot certify the saved runtime, detect all environment changes or substitute for replaying the proofs. Keep `make prove` as the independent clean acceptance test. Neither it nor the checker uses DMTCP.

## Fermat

The full reference run succeeded. [Segment hashes and witnesses](benchmark/segments-20.json)
record the closed FLT conclusion, all three axioms and resolution of
122,200 imports. The [Candle replay](benchmark/candle/README.md#fermats-last-theorem)
used the same bytes. See [measurements and scope](RESULTS.md#linked-fermat-replays).

After setup, run `make fermat > build/fermat.log 2>&1` once from the repository root. This is a long-running experiment based on [Fermat's upstream driver](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/holtrace/README.md). It starts an instrumented HOL session, a C checker following completed segments, and a separate HOL replay. It then runs the independent Python link check with four workers. It uses a pool during setup and limits the run to CPUs 1–16. Each individual checker is single-threaded. On another CPU set, run `taskset -c <available-list> scripts/fermat.sh` with at most 16 CPUs. The script caps each process address space at 28 GiB. Keep total consumption below 80 GB. Use a fresh work directory for each run, e.g. `scripts/fermat.sh trial2` under `build/`. Set `HT_FILES=2` only for a shortened diagnostic run.

```sh
cat build/flt/run/pids
ps -C ocaml-hol -o pid,etime,pcpu,rss
tail build/flt/run/{seg.manifest,ccheck.txt,trace.log,replay.log}
tail build/fermat.log
python3 benchmark/segments.py >build/segments.json
# After the full pipeline succeeds
python3 benchmark/segments.py --final-log build/fermat.log >build/complete.json
```

Check the actual processes as well as the logs. The last open segment is incomplete until listed in the manifest. The full upstream result requires exit 0, the full `GOOD END` marker, every C check, cross-segment links and a replay matching the exact closed FLT statement under the three allowed axioms. Earlier theorems appear as axiom lines in later segments. Accepting individual segments in C cannot validate their dependencies.

### Single-file conversion

After a complete run, the optional [converter](benchmark/join-fermat.cpp)
produces one native HOLTrace proof. It uses a C++17 compiler and the
standard library. Run the following in sequence with enough disk for two
more traces. The C and HOL Light replay jobs can require tens of GiB.
The x86 adapter reserves sparse arrays. Allow at least 64 GiB of virtual
address space and see [measured resident sizes](RESULTS.md#single-file-fermat-proof).

```sh
CPU=18 make join-fermat      # build/joined.50
CPU=18 make prune-fermat     # build/fermat-pruned.50
CPU=17 make run-typed-pruned # single-core wide checker, fixed FLT target
CPU=17 make run-typed-joined # same executable on the unpruned file
CPU=17 make test-typed-entry # Linux/GDB test of the caller on the pruned file
CPU=17 make test-thp-entry   # check both optional Linux huge-page launchers
CPU=17 make bench-thp        # C and two launchers in all six orders
CPU=17 make live-pruned      # offline lifetime analysis only
make test-counters           # Linux, report available process counters
CPU=17 make bench-reuse      # diagnostic reuse of named-key slots
CPU=19 make verify-full      # five fresh C checks of just the joined file
CPU=19 make verify-pruned    # five fresh C checks of just the pruned file
CPU=18 make verify-fermat    # five fresh C checks of each, build/single-c.json
make replay                  # install the replay kernel and exercise the controls
CPU=18 make replay-single    # independent kernel check, build/single-hol.log
```

The converter renumbers all four ID spaces, interns exact named terms,
retains the first definition of each symbol and replaces later cut imports
with references to earlier proofs. Only the initial cut may introduce X.
It exports just FERMAT_LAST_THEOREM. When the label points to an earlier
claim, an empty term substitution puts the same sequent last.
[Tests](tests/join.py) cover repeated declarations, imports, changed
statements and both types of goal position. Run them with `make test-join`
after `make reference`.

[Five C checks](RESULTS.md#single-file-fermat-proof) took a median of
137.36 seconds on the 3.92 GB pruned file.

Treat both output files as untrusted proof inputs. The converter counts
three initial axioms and retains the requested name. A separate replay
must check their actual statements, the definitions and the final goal.
C accepts arbitrary X lines. A malicious label alone can name any theorem.

[The independent replay](scripts/replay-single.sh) starts a new HOL Light
process with no theorem imports. The restore worker can introduce checked
definitions. It compares all the claims, forbids new axioms and fails on
an unresolved X. After restoring, the script checks the exact closed
statement written before replay and checks the axioms again. The [full pruned replay](RESULTS.md#independent-kernel-replay-of-the-pruned-file)
checked 109,639,392 claims and matched all three axioms without adding any.
A negative control with the FERMAT_LAST_THEOREM label attached to ONE_OR_PRIME passed
the C checker and the kernel inference checks. The final statement
comparison rejected it.

## Source lock

The authority for downloads is [scripts/setup.sh](scripts/setup.sh), with SHA-256 checks on each archive and trace.

| Source | Revision |
|---|---|
| [HOLTrace](https://holtrace.cr.yp.to/download.html) | 20261122, public domain with alternatives including 0BSD and MIT per doc/license.md |
| [HOL Light](https://github.com/jrh13/hol-light) | 18bf208633d206f69a63d7691630ed5ade0626fb |
| [s2n-bignum](https://github.com/awslabs/s2n-bignum) | 662afc22c16f59e8c75d58b126958dc07be496a3 |
| [Fermat](https://github.com/hol-light-family/Fermat) | 65219203458bc475f762099ebee7ca2dec060843 |
| [Zarith](https://github.com/ocaml/Zarith) | 667d742948914aa1f80d5ad5abb98bc412335e51 |

HOLTrace's newer release includes the C pruner and a pre-5.2 Dynarray shim. Fermat's cut tracer also needs set and reset. The local driver adds them to the tracing copy for OCaml 4.14. It leaves the replay kernel unchanged. The plain reference build uses upstream flags with seccomp disabled because this host lacks its development headers. Use isolated inputs for the experimental C tools. See [NEXT_STEPS.md](NEXT_STEPS.md) for remaining work.
