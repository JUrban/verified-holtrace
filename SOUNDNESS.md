# What a successful check establishes

Start with the [trust boundary](#fermat-trust-boundary) for the released
checker. [How it works](HOW_IT_WORKS.md#the-machine-theorem-line-by-line)
explains the generic theorem from entry to return. The sections below
detail the Fermat result, the proof obligations and the earlier stages.

[HT_TYPED_MACHINE](proof/typed_assembly.ml) quantifies over arbitrary input
bytes, memory addresses and entry registers. Under `ht_typed_layout` and
`ht_td_startup` it proves return to the supplied address with restored
saved registers. A return value of zero includes malformed input and
capacity exhaustion. Returning 1 implies `ht_flt_check (MAP val bs) = SOME ds`
for some checked history and [ht_pflt_result](proof/plain_fermat.ml) for
its translation. That result states well-formedness of the theory under
the three allowed axioms, inclusion of all 26 required entries, a closed
Boolean target, and a derivation of that target with empty hypotheses.
This is a syntactic result. See [the full composition](#composition-of-the-typed-driver)
and the [semantic corollaries](#semantic-corollaries).

## Fermat trust boundary

The [linked starter theorem](proof/startup_machine.ml) starts at
`ht_startup` and ends on return to the caller with the result in `RAX`.
It covers the [combined checker](RESULTS.md#combined-checker)
in `build/verified-holtrace`, including the 125-byte initializer.
A [fresh replay for `build/checker-fused`](RESULTS.md#clean-fused-proof) covers the alternative application handler in a complete linked image.
Earlier replays cover the [fused reader](RESULTS.md#record-reader-experiment),
the [locality build](RESULTS.md#inline-locality-build) and compact
baseline `typed-start`.
The core theorem starts at `ht_inference`. Both use a single native proof file.

| Layer | What the result relies on |
|---|---|
| Proof checking | The HOL Light kernel and foundations, its OCaml implementation and runtime, and the system running them. The [replay](scripts/prove.sh) checks axioms and requires a closed theorem. Review the [formal statement and definitions](proof/plain_fermat.ml) to identify the intended mathematical claim. |
| Object logic | The derivation may use eta, choice and infinity. Definitions and subset types must pass the theory rules. There is no assumption that the proof file, linker, pruner or declaration hints tell the truth. The additional model construction assumes an [explicit universe](proof/universe.ml) with a small infinite domain. |
| Machine instructions | The pinned s2n-bignum x86 semantics must describe execution on the CPU. [Byte comparison](proof/typed_program.ml) ties the core to `.ht_inference`, and [the startup audit](proof/startup_machine.ml) checks all of `.ht_start` for the combined call. The build, extraction and loading must deliver these same bytes. Hashes identify artifacts and play no role in the derivation. |
| Entry data | The [launcher](src/typed_launch.c) must supply the required arguments, return slot, stack and nonoverlapping storage, zeroed dictionary heads and valid manifest descriptors. The linked starter installs the type seeds and character table pointer. For entry at `ht_inference` the caller supplies them. The goal, three axiom vectors and 26 declaration vectors must match their independently specified encodings. The checker verifies the proposed declarations. |
| Actual launch | The [entry audit](#testing-the-caller) checked 59 disjoint ranges on both files, with 3,608 manifest rows on the pruned trace and 4,146 on the unpruned trace. It compared all input and checker bytes and read the initial tables and vectors. The startup test checked 60 ranges and poisoned all 104 bytes initialized by the starter on pruned FLT. These tests of concrete states supply no premise to HOL Light. |
| Execution and report | The OS and hardware must keep memory mapped and accessible, the input immutable and execution free of outside interference. The wrapper, file selection, allocation, printing and conversion of `RAX` to process status are external. In particular, Unix exit status 0 denotes an accepted call returning 1. |

## One inference per claim

The checker accepts a restricted profile of HOLTrace 1. The
[upstream format](https://holtrace.cr.yp.to/format.html) allows
multiple inference lines before a theorem and uses the most recent
one for the claim. The typed driver instead rejects a second inference
while a request is pending. Declarations can still intervene.
For example, duplicating the `R#` line of [box.50](tests/box.50)
gives four inferences for three theorem statements. Upstream C accepts
this file. The [regression](tests/typed.py) requires rejection in the
typed driver. The difference concerns which files can be checked.
Both programs accept the original fixture.

## Semantic corollaries

[HT_TYPED_MODEL_MACHINE](proof/typed_model.ml) at `ht_inference` and
[HT_START_MODEL_MACHINE](proof/startup_model.ml) at `ht_startup` have
the same entry contracts as their syntactic counterparts. On success
they retain the derivation and add the following implication for the
translated declaration history `es`.

```text
!u i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i
      ==> ht_flt_interpreted u i es
```

The conclusion supplies an inhabited family of valuations with the
checked declarations and permitted axioms. It also states that in every
model of that history and policy the exact [reflected FLT formula](proof/plain_fermat.ml)
evaluates to true. The [construction](EXTENSIONS.md#model-extension)
uses full function spaces over small domains. The existence of such a
universe is an explicit assumption for the additional semantic claim.
The syntactic derivation has no universe premise.

### Fermat in host arithmetic

[HT_START_ARITH_MACHINE](proof/startup_model.ml) and
[HT_TYPED_ARITH_MACHINE](proof/typed_model.ml) use the same call contracts.
A successful return still entails `ht_flt_check` and `ht_pflt_result`.
It also implies the following HOL Light proposition.

```ocaml
!u i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE i
      ==> (!n x y z:num.
             3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
             ==> ~(x EXP n + y EXP n = z EXP n))
```

Here `num`, `<=`, `+` and `EXP` are HOL Light’s own type and operations.
[HT_FLT_CHECK_ARITH](proof/host_fermat.ml) proves the implication from
the functional check. It uses [the pinned definitions](EXTENSIONS.md#reading-the-statement-in-host-arithmetic)
to interpret the statement. Neither the universe nor a successful run
on a particular input is asserted as an axiom. Running the program
supplies experimental evidence for the return value. The proof covers
all input bytes satisfying the call contract. See [replay status](STATUS.md).

#### What can be constructed inside HOL Light?

[HT_FINITE_UNIVERSE and HT_FINITE_DOMAIN](proof/universe_codes.ml)
prove unconditionally that the interface has an instance. Its carrier
is `num`. The small domains are exactly the nonempty finite subsets
excluding one reserved code. A function is represented by a code for
its graph restricted to its domain. The empty graph supplies the reserved
code. This construction checks even the requirement that a function on a
small domain may take values anywhere in the carrier. It witnesses
`ht_universe_ok` and the existence of small sets. It cannot witness
`INFINITE i` for any of them.

For the infinite case, [HT_HARRISON_UNIVERSE](proof/universe_infinite.ml)
proves the following implication, with type variables `D` and `J`.

```ocaml
INFINITE(:D) /\ (:D) <_c (:J) /\
(!s:J->bool. s <_c (:J) ==> {t | t SUBSET s} <_c (:J))
==> ?u i. ht_universe_ok u /\ ht_usmall u i /\ INFINITE (i:(J->bool)->bool)
```

The bound `J` dominates an infinite domain and is closed under taking
power sets below the bound. The carrier `J->bool` has room to code all
graphs of size below the bound. Removing the reserved code from a
countably infinite subset yields the required `i`. `HT_HARRISON_ARITH`
combines this construction with `HT_FLT_CHECK_ARITH`. A successful
functional check and these cardinal hypotheses suffice for native FLT.
No new axiom is installed. [Both clean replays](RESULTS.md#universe-construction-replays) passed.

[Harrison’s Model/modelset.ml](https://github.com/jrh13/hol-light/blob/18bf208633d206f69a63d7691630ed5ade0626fb/Model/modelset.ml#L48-L96)
proves its active `I_AXIOM` for **finite** individuals and a countable
bound. Its commented alternative for infinite individuals would supply
the two cardinal comparisons above, using the power-set clause only at
`J`. The distinction parallels [Harrison’s two consistency results,
section 1](https://www.cl.cam.ac.uk/~jrh13/papers/holhol.pdf#page=3).
Ordinary HOL suffices for the version without infinity. The full result
uses an additional set-theoretic assumption. [Kumar, Arthan, Myreen
and Owens, section 3](https://link.springer.com/content/pdf/10.1007/s10817-015-9357-x.pdf#page=6)
instead parameterize their semantics by a set theory that includes an
infinite set.

[Gödel’s second incompleteness theorem](https://plato.stanford.edu/entries/goedel-incompleteness/)
limits what a consistent, effectively axiomatized theory strong enough
for arithmetic can prove about its own consistency. In particular it
rules out an internal model construction that the theory can show
entails its own standard formal consistency statement. Applying that
argument to this exact interface would require a reduction to such a
statement for the host logic. We have no such reduction and make no
claim of independence for this premise or for FLT. The checker’s
syntactic soundness theorem uses none of these cardinal assumptions.

## Which x86 instructions are used?

The [instruction inventory](tests/forms.md) covers the compact checker
and the 125-byte starter. `make test-forms` extracts the pinned linked
image and checks the table. [The generator](tests/forms.py) classifies
90 forms by mnemonic, operand kind, width and relative branch width.
It distinguishes RIP-relative addresses for LEA. It groups ordinary
addressing modes, register numbers, displacements and alternative opcode
encodings of the same form. In the table, `r` denotes a register,
`m` memory and `i` an immediate, with widths in bits.

The 25,981 bytes contain 7,409 decoded instruction positions counting
overlapping entries and padding. Two bytes at offsets 0x6349 and
0x634a spell the names `a` and `r` and are data. The [compact binder](src/compact.S)
at 18 sites includes `31 c0 c3` inside the multiplier 0x61c3c031.
A full-table miss branches into this immediate to execute
`xor eax,eax` and `ret`. This saves three bytes at each site so the replacement fits the
original 77-byte slot without moving the surrounding calls. The
machine proof checks both decodings. Both are counted here. The inventory
checks that every direct branch and call lands at a decoded instruction.
The starter has 21 more positions. No `BT` or `BTS` uses memory.
The variable-offset `BTS` forms are `bts r9d,ecx` and `bts r8d,eax`.

`make test-cosim` runs a separate hardware comparison using the pinned
[s2n-bignum simulator](https://github.com/awslabs/s2n-bignum/blob/662afc22c16f59e8c75d58b126958dc07be496a3/x86/proofs/simulator.ml).
It selects representative register encodings from the image, including
every distinct `BT` and `BTS`, and redirects simple memory operands
to `[rsp+32]` in a test buffer. It uses upstream branch, stack and
call/return sequences, including RIP-relative LEA. The [driver](tests/cosim.ml)
uses seeded inputs and rejects skips and traps. The upstream comparator
allows architecturally undefined outputs. This samples defined behavior
on a native CPU. It leaves the processor model in the trust boundary.

The fresh HOL Light run on the Xeon Platinum 8173M reported
`FORMS_CHECKED 146` with no skips. It included 52 register cases,
23 memory cases, 68 branch sequences, one push, one pop and one
call/return sequence. The [decoded cases](tests/cosim-results.txt)
include both variable-offset `BTS` encodings, the multiplier and the
RIP-relative load of an address. The count exceeds 90 because the
upstream harness exercises extra branch conditions and directions,
and multiple bit-test encodings are included. Each case tests a
sampled state. The [compact binder test](tests/compact.c) independently
executes full hits and misses, including the overlapping return path.

For the direct projection build, `make test-mask-cosim` reported
`FORMS_CHECKED 147` with no skips. Its [inventory](tests/forms-mask.md)
has 91 forms at 7,431 core and 21 startup positions, with 17 copies of
the compact interner. The [decoded cases](tests/cosim-mask-results.txt)
include one new register test for `bts edx,31`. This checks the
instruction that marks a projection as containing an abstraction.

For the [locality build](tests/forms-near.md), `make test-near-cosim`
reported `FORMS_CHECKED 149` with no skips. The [decoded cases](tests/cosim-near-results.txt)
include the 32-bit register ADD and CMOVB used in the three 115-byte
interners. There are 55 register tests, 23 memory tests, 68 branch
sequences, two stack tests and a call/return sequence. Each of the
14 remaining compact interners still has the overlapping return.

For the [fused reader](tests/forms-frame.md), `make test-frame-cosim`
reported `FORMS_CHECKED 152` with no skips. The [decoded cases](tests/cosim-frame-results.txt)
include the byte load and the immediate subtraction and comparison on
AL. This run covered 57 register cases, 24 memory cases, 68 branch
sequences, two stack tests and one call/return sequence.

`make test-late-cosim` repeated this test for the [direct dispatch
image](tests/forms-late.md). All [152 cases](tests/cosim-late-results.txt)
passed, with the same counts per category. This checks representative
encodings against native execution. The combined checker proof is
separate.

For the [shared operand decoder](tests/forms-refs.md), `make test-refs-cosim`
checked [153 cases](tests/cosim-refs-results.txt) including `sub eax,1`.
For [marker bit 15](tests/forms-marker.md), `make test-marker-cosim`
checked [154 cases](tests/cosim-marker-results.txt), including `bt edx,15`,
`bts edx,15` and `bts edx,ecx`. Both runs passed 24 memory cases, 68 branch
sequences, two stack tests and one call/return sequence. The respective
register counts were 58 and 59.

`make test-quartet-cosim` passed [157 cases](tests/cosim-quartet-results.txt)
for the [four-byte reader build](tests/forms-quartet.md), including
`bsf rax,rax`. For the [combined build](tests/forms-checker.md),
`make test-checker-cosim` passed [158 cases](tests/cosim-checker-results.txt),
including the marker bit operations. The two suites used 62 and 63
register cases respectively, plus 24 memory cases, 68 branch sequences,
two stack tests and one call/return sequence each.

For the [fused application experiment](tests/forms-fused.md),
`make test-fused-cosim` passed [160 native comparisons](tests/cosim-fused-results.txt).
These cover 65 register cases, 24 memory cases, 68 branch sequences,
two stack tests and a call/return sequence. They include both uses
of `BTS` with immediate 63 in the new application path.

## Earlier call boundaries

The earlier [definition-aware call](EXTENSIONS.md#auxiliary-declarations)
starts with a manifest at pc. The [entry predicate](proof/flex_entry.ml)
uses a write to RIP only to express the body precondition at pc + 114.
The [machine proof](proof/outer_machine.ml) executes the manifest and
proves that a fallthrough establishes this precondition. A zero return
can indicate rejection or resource exhaustion. A one return establishes
the [specified statement](proof/classical_machine.ml) with no hypotheses,
given the layout, supplied patterns and target encoding. The launcher
and its interpretation of the exit status are external. Earlier stages
of the development are documented below.

## What the manifest may propose

For `build/basis`, the [launcher scan](src/flex_hints.h) supplies the
names of the auxiliary declarations. [HT_BASIS_SEMANTIC](proof/flex_semantic.ml)
quantifies over **every** list of these names. An incorrect suggestion
can cause rejection. It cannot change the expanded MONO_EXISTS statement
on success. The manifest guard checks freshness even on a bucket
collision. Consumption checks each name in order against the C records,
checks the auxiliary bodies and requires exhaustion at EOF.

That guarantee concerns the proposed names only. It still assumes the
specified five equations, goal, disabled axiom slots, input bytes and
memory contract. A launcher that corrupts these inputs or misreports
the return value is outside the theorem. For `build/pair-exists` the
COND and I names are fixed by the plan and the trace supplies their bodies.

## Axiom policy at entry

[HT_PAIR_MACHINE](proof/classical_machine.ml) assumes `ht_ax_layout`
at pc + 114 and `ht_flex_entry` at pc. The [456-byte context](src/opaque.h)
holds three pairs of a pointer and a 64-bit count, at offsets 408/416,
424/432 and 440/448. The counts measure 16-bit words. Each vector
identifies a complete typed term, with zero length disabling that slot.
[HT_OUTER_PATTERNS](proof/outer_patterns.ml) and the memory invariants
preserve the supplied vectors throughout the call. The [audit](scripts/prove.sh)
checks the exact bytes of all six linked checker sections.

For the [two classical targets](EXTENSIONS.md#eta-and-choice) the
[policy](tests/classical.tokens) must encode ETA_AX, SELECT_AX and an
empty third vector. The goal and descriptor words must equal the
[respective target](proof/classical_goal.ml). Given these conditions,
success proves a derivation in the checked history with no hypotheses
and only the permitted axioms. [HT_AX_MACHINE](proof/outer_machine.ml)
alone gives a derivation relative to the supplied policy, so a caller
cannot replace those vectors arbitrarily and claim the same result.
The four axiom-free adapters disable all three slots.

## Machine boundary for the original slice

[HT_MACHINE_NATIVE](proof/bridge.ml) is a HOL Light `ensures x86` judgment. It quantifies over an arbitrary byte list bs with length below 2^64, input and table addresses, code location, stack pointer and return address. The precondition specifies the exact machine code, register arguments, return slot, input bytes and fixed transition table. It contains no well-formedness or provability assumption on bs. At the return address RSP has advanced by 8. If RAX is 1 then all three facts hold.

* `ht_pure (MAP val bs) [] ht_goal` holds. The complete input satisfies the general native pure HOL grammar with an empty initial context, well-typed declarations and a checked instruction history ending at exactly the target.
* `[] |- ht_goal` in the formalized object calculus.
* `[] |= ht_goal` under the Model interpretation.

The fixed target is `(λp:bool. p) p = p` with a free p of type bool, no hypotheses and no object axioms. The byte-level postcondition matters because the target by itself has a short independent beta proof. A theorem about the target alone would say nothing about trace validation.

[HT_WALK_SUBROUTINE](proof/walk.ml) proves the exact result for all byte transition functions. It follows the real loads, shifts, branches and return through induction on input length. The empty case skips the load. The inductive step reads one byte, advances the input pointer and decreases the remaining count by one. HT_TABLE_OFFSET identifies the lookup offset as 256 times the current state plus the octet and proves it below 65536. The frame allows ABI-clobbered registers, flags and events and a changed stack pointer. Memory contents are preserved. The hardware model uses total, modular memory. For a real call require valid readable ranges including the return slot, accessible executable code, a functioning stack, no address wrap into unmapped or noncanonical memory, and stable contents throughout. There is no separate trace theorem excluding speculative reads.

[The decoder proof](proof/slice.ml) reduces the generated transition function for all states, proves one-step language equations, composes them into whole-record equations and reconstructs a checked instruction history. HT_EQ_SUFFIX handles arbitrarily many transitivity steps by induction. HT_END excludes success with any unconsumed suffix. HT_REPLAY and HT_ACCEPT connect accepted bytes to the resolved checker. HT_ENV_OK checks that the eight fixed terms are well typed. [HT_MACHINE_SEMANTIC](proof/combined.ml) gives the intermediate result with bs equal to the exact header and fixed arena followed by rest, `ht_decode ins rest` and `ht_run ins [] ([],ht_goal)`.

[HT_GENERAL](proof/bridge.ml) turns that witness into acceptance by the general native relation. HT_DECLARATIONS proves the initial 11 lines build the declared types and reversed term arena, with every application and binder checked. HT_WIRE parses each inference and its claim with the general index rules. HT_REST inducts over the same resolved history. The size of the theorem database plus the remaining byte count never exceeds the initial input size, ruling out 64-bit index overflow. Agreement of the general relation with the informal standard is still a matter of specification review.

## Code and data identity

* `define_assert_from_elf` checks the .text of build/walk.o against all 33 literal bytes in the proof. The code has no external calls or relocations.
* [src/table.py](src/table.py) proposes 65536 bytes. [The proof driver](proof/export.ml) reads each complete row, reconstructs the symbolic decision for every input octet from its nonzero entries, and compares it with a closed HOL theorem about ht_next. The default is zero. The machine precondition requires the corresponding table at the address passed in RDX.
* `make check` extracts .ht_code and .ht_table from the linked ELF, compares both byte-for-byte, and prints hashes. These are build checks. The logical theorem is conditional on the specified code and table in memory. Loading, section extraction, file identity, and the OCaml code connecting artifacts to HOL terms remain external to the logic.

## Reference and foundations

[HT_SOUND](proof/kernel.ml) proves successful resolved replay implies derivability for arbitrary input instructions and target sequent. HT_STEP uses each matching clause of upstream [Model/syntax.ml](https://github.com/jrh13/hol-light/blob/18bf208633d206f69a63d7691630ed5ade0626fb/Model/syntax.ml). HT_GET requires a strict bound before dereference. HT_PRESERVE maintains derivability of every stored theorem. [HT_PURE_SOUND](proof/native.ml) applies the same result to the broader native acceptance relation. HT_NATIVE_EXAMPLE proves acceptance from explicit octets for a Boolean assumption. HT_FINAL_LF requires the last byte to be LF. HT_INDEX_UNIQUE, HT_INDEX and HT_INDICES establish determinism of individual IDs, progress and lookup bounds. HT_SHIFT_BOUND gives a precise overflow guard for accumulating digits. The mathematical reader uses unbounded naturals.

HT_PURE_SEMANTIC and HT_MACHINE_SEMANTIC use upstream HOL_IS_SOUND. Semantic validity means the conclusion and hypotheses have Boolean type and every legal valuation satisfying the hypotheses makes the conclusion true. The x86 build renames two colliding identifiers in copies of the upstream model files, element and ch. The standalone semantic build uses the originals. The inaccessible-universe axiom shown in a comment in Model/modelset.ml is inactive. The actual upstream proof uses finite ind_model and proves its size lemma.

The metatheory is HOL Light with its standard ETA_AX, SELECT_AX and INFINITY_AX. The proof driver runs check_axioms() and checks for open hypotheses on exported results. `make audit` also scans the project proof sources for admissions and unsafe shortcuts. The kernel, definitions and inference primitive implementation, OCaml runtime, processor model and its correspondence to hardware remain trusted. This result gives no consistency proof for HOL Light with all its own axioms. The [typed result](#semantic-corollaries) handles infinite individuals and conservative extensions under its explicit universe hypothesis.

## Outside the theorem

[src/launch.c](src/launch.c) is unverified. It must snapshot every byte through EOF, provide the exact length and table, enter at state 2, and report success only on a return of exactly 1. Its growth policy rejects streams reaching 8 GiB. Handled allocation failures, failed reads and output errors exit 111. Callers must inspect the exit status, since a write failure can leave partial output. The theorem covers the machine return channel. It does not cover libc, the OS, dynamic loader, process termination, output text, decompression or memory exhaustion in the launcher. No external logical operations occur inside the verified subroutine.

The native C benchmark, FLT tracer, segmented replay, pruner and linker scripts are separate experiments. No precomputed theorem, segment import, trace hash or external checker verdict is a premise of the slice theorem. The original slice rejects the FLT inputs. The [full checker](#fermat-trust-boundary) has a separate theorem and launcher.

## Numeric subroutine

[HT_SCAN_SUBROUTINE](proof/scan.ml) concerns a separate System V routine with RDI pointing to the bytes, RSI the available length strictly below 2^64−1, and RDX a 256-entry digit table. It returns through the specified stack slot and preserves memory. The code and environment conditions are analogous to the walker. The byte table maps ASCII 0–9 and A–V to 0–31 and everything else to 32. The proof driver checks each generated entry against a closed theorem. The Makefile compares the linked shared object's code and table with the proof inputs.

For every such byte list the exact maximal base-32 prefix is specified by ht_scan applied to the numeric octets with initial accumulator 0. If its mathematical value is below 2^64, RAX holds that value and RDX the number of unconsumed bytes. Otherwise RDX is 2^64−1 and RAX is unspecified. The upper length bound reserves this sentinel. HT_SCAN_FIRST and HT_SCAN_SECOND use five more accumulator bits each. HT_SCAN_LOOP checks the remaining digits with a right shift by 59. HT_SHIFT_BOUND and HT_OVERFLOW justify early error on a digit that would overflow. An empty prefix returns zero with the entire input left over. This scanner alone permits leading zeroes. The reference decoder has further syntax and ID checks. The fixed checker does not call this subroutine.

[HT_SCAN_MAGNITUDE](proof/scan_read.ml) connects those machine results to ht_magnitude. In its postcondition, ht_from_scan interprets the register pair using the original input, rejecting padding and empty or overflowed scans, then consuming an optional separator. HT_SCAN_DROP justifies locating the suffix by length. The interpretation is a mathematical function. The theorem does not claim that the scanner itself performs the checks in that function.

[HT_READ_INDEX and HT_READ_INDICES](proof/read.ml) give equivalences in both directions for total functions returning a reference or a list of references and the exact suffix, including short forms and signed and absolute forms. HT_READ_CASES checks concrete successes and failures inside HOL.

## Full ID decoding subroutine

[HT_INDEX_CONTRACT](proof/index_contract.ml) is a closed System V x86-64 theorem with input pointer RDI, length RSI below 2^64−1, table pointer RDX and count RCX below 2^64. RDX points at the digit table followed by the table for the ten one-byte shortcuts. Its preconditions require the same stable machine environment as the walker and a conventional readable return slot. The frame allows changes only to RIP, RSP, RAX, RDX, RCX, RDI, RSI, R8–R11, flags and events. At the specified return address RSP has advanced by eight bytes.

* RDX is all ones if and only if there are no i, ys for which ht_index count xs i ys holds on the supplied bytes xs.
* For every matching i, ys, RAX equals i, i is strictly below count, RDX equals LENGTH ys and this is strictly less than the input length. HT_INDEX_UNIQUE gives a unique suffix.

[HT_INDEX_SUBROUTINE](proof/index.ml) proves the stronger functional result using ht_read_index. The proof checks all 292 instruction bytes. HT_CORE_BYTES identifies the exact 124-byte embedded segment with the scanner body. HT_INDEX_SCAN applies HT_SCAN_CORE while preserving the original pointer, length and arena size. HT_NONZERO_DIGITS justifies the extra negative-argument load. HT_INDEX_SPACE justifies the final load through the decomposition into consumed bytes and the remaining suffix. The driver validates every shortcut table entry. The build compares the shared object's code and 512-byte table with the proof inputs. The result is a safe numeric reference under the above preconditions. No actual arena object is fetched by this subroutine.

## Functional reference checker

[HT_CHECK_EXACT](proof/calculate.ml) establishes `ht_check bs = SOME(h,p) <=> ht_pure bs h p` for every byte list and sequent. HT_CHECK_UNIQUE proves at most one result. HT_EVAL establishes agreement with ht_step for every rule, including failure on missing operands or failed rule conditions. HT_REPLAY_EXACT checks the claimed sequent at each step. [HT_CHECK_SEMANTIC](proof/semantic.ml) derives both syntactic and model validity from the functional return alone. HT_MACHINE_FUNCTIONAL specializes this result to the successful machine return, with the fixed target and original input bytes.

The function is total in HOL. The upstream definitions VSUBST and INST use VARIANT in capture-avoidance cases, which Model specifies by a freshness property. It does not choose an executable name-generation algorithm. [The fixture evaluator](proof/evaluate.ml) uses HOL Light's Compute conversions to produce theorems for the concrete inputs. The examples require no arbitrary fresh names. A computation that leaves a residual expression fails the test. The tests import bytes via OCaml, with the same external file-identity assumption as the object importer. Compiling or directly refining the full function to a general binary is outstanding.

## Arena and reference resolution

[HT_PUT_SUCCESS](proof/arena.ml) proves the 16-byte append routine for a physical array of at most 2^61 words separated from code and the caller's return slot. The frame allows just the next word to change in memory. The new length is returned and every old entry is preserved. HT_PUT_FULL allows any 64-bit used count at least the supplied capacity. In this case the return is zero and memory is preserved. HT_GET_SUBROUTINE proves that the 21-byte lookup returns the logical entry with a separate success flag, or two zeros for an invalid distance. The logical list is newest first. Machine callers must supply allocated address ranges and counts consistent with the physical array.

[HT_FETCH_SUBROUTINE](proof/fetch.ml) proves a combined 319-byte routine. The first 27 bytes call the verified 292-byte decoder and use the complemented distance relative to the end of the initialized array. The proof checks composition at the actual call PC and the address calculation modulo 2^64. The stack needs two writable scratch words immediately below its return slot, disjoint from code, input, class tables and the initialized array. The frame permits only those two memory words to change. These contracts share the calling and hardware assumptions of the walker.

HT_FETCH_CONTRACT allows any relation R representing logical entries by words. Given the pointwise representation invariant, RAX represents the specified logical entry under R and RDX gives the exact remaining length. RDX is all ones precisely on failure. This permits many representations for one object. The term instantiation uses ht_reference below. A caller still needs to preserve this invariant through all updates. The routines are building blocks for the general checker. The fixed executable does not call them.

## Named definitions at reference level

[HT_NAMED_SEMANTIC](proof/semantic.ml) starts from `ht_named_goal bs defs p`. The user supplies an exact list of definitions and a syntactic goal. The list includes both the tagged and the unfolded right hand sides. Success requires this exact context, final conclusion and empty hypotheses. It implies a well-formed named context and a pure HOL term q with `ht_erase (ht_flatten_ctx defs) p = SOME q`, `[] |- q` and `[] |= q`. For general sequents HT_NAMED_SOUND gives derivability after unfolding the hypotheses and conclusion.

[HT_DEFINE](proof/context.ml) checks the left variable, name, freshness, free variables, type, and visibility of all type variables. HT_RHS_VISIBLE says that two substitutions agreeing on the declared type agree on each type variable in the body. HT_TYPE_INSTANCE proves type matching sound and complete. HT_ERASE_TYPE proves preservation of well-typing and type. HT_NAMED_STABLE proves that in the final environment each earlier definition still unfolds to its recorded body. The names of exported theorems do not determine the target.

The semantics here gives meaning by transparent unfolding in pure HOL. The proofs do not establish completeness for HOL Light, equality with upstream syntax on every input, support for type definitions, or any result for newly postulated axioms. The named checker is a HOL reference function and has no general machine-code refinement yet.

## Collision-safe dictionary

[HT_FIND_SUBROUTINE](proof/find.ml) implements exact lookup on a finite chain, with zero denoting its end and positive links identifying records. [HT_DICTIONARY](proof/pool.ml) instantiates the chain with a filtered list of all records. The selector may send every key to one bucket. HT_ID_EXACT characterizes membership, HT_INTERN preserves uniqueness and HT_INTERN_STABLE preserves earlier IDs. [HT_INSERT_SUCCESS](proof/insert.ml) proves the new head and both fields of the next record, with other buckets and existing records preserved.

[HT_INTERN_CONTRACT](proof/intern.ml) for the composed routine and [HT_FAST_CONTRACT](proof/fast.ml) for the fused routine share a specification. For a dictionary satisfying ht_dictionary, the return value zero implies that the key was absent, the capacity was exhausted and the dictionary still represents the same keys. Otherwise the updated dictionary contains the key at the returned ID, all old records retain their IDs and the length grows exactly on a miss. HT_DICTIONARY_EMPTY reduces the initial invariant to zeroed heads. No condition on the uninitialized tail is required.

The caller supplies the address of the bucket for the chosen hash, in range. The table and record regions are disjoint, with at most 2^61 head words and 2^60 two-word records. They must be valid at those sizes and separated from the machine code and live stack. The composed routine needs two further stack words below the return slot. The fused routine needs none. [HT_BIND_CONTRACT](proof/bind.ml) removes the supplied bucket address and proves the 24-bit hash bound and address computation for every capacity.

### Adaptive bucket selection

The [interner](proof/bind.ml) extracts bits 32 through 55 of the product
of the key and `0x61c88647`. It masks them with the low 24 bits of the
record capacity. The capacity and hence the hash function stay fixed
for each dictionary's lifetime. Collision checks use the entire 64-bit key.
Read-only users can rely on the weaker property that every key is
readable at its ID. They need no hypothesis about collision chains.

The [launcher](src/unary_launch.c) takes n equal to one plus the byte
count, capped at 2^28, and chooses the smallest b in 12 through 24
with n ≤ 16 × 2^b. It rounds the record capacity up to the first number
congruent to 2^b − 1 modulo 2^24. [HT_PICK_CAP and HT_PICK_HASH](proof/hash_mask.ml)
prove the bounds and mask for the arithmetic expression, including
unsigned wraparound. Only heads below 2^b can be touched by this indexing.
The C implementation of the choice is external. An arbitrary capacity
still gives an index below 2^24. The contract still requires all 2^24
heads per pool to be initialized.

This trades virtual address space for fewer physical pages touched.
There are fewer than 2^24 extra record slots per pool. Masks, caches
and other arrays indexed by pool IDs must cover those slots too. Dense
slots and inference arrays stay at n. The 1 GiB adapter for the pinned
driver can reserve about 39.25 GiB in these arrays and the input buffer,
including 640 MiB of heads. The launcher relies on demand-zero memory.

## Typing and canonical IDs

[HT_GRAPH_INTERN](proof/graph.ml) requires a representation in which the current IDs and objects determine each other. The key must also be injective and stay meaningful after adding new IDs. [HT_PACK_INJ](proof/dag.ml) proves injectivity in the field bounds. HT_DAG_EQUALITY characterizes structural term equality, including binder names. Alpha conversion requires a separate check. HT_DAG_WT derives well-typing of stored terms. HT_DAG_EXTEND preserves the relation on extending the injective maps of names and types.

[HT_NODE_WIDE](proof/node.ml) proves rejection of any out-of-range field with no memory writes. HT_NODE_DAG and [HT_TYPE_NODE](proof/typegraph.ml) cover in-range inputs of the appropriate shape in their respective dictionaries. The term theorem assumes well-typing of the proposed term. Each theorem accounts for the seventh argument in the stack word above the return slot. Each step preserves all earlier IDs. The type representation is for the pure grammar. The name map is a parameter and no untrusted wire number can simply be assumed to implement it.

[HT_APP_DECLARATION](proof/app.ml) covers the application type check given validated wire distances and reference slots satisfying ht_reference. It relates the result to ht_typed_node for opcode 101. Failure is equivalent to NONE. On success the result is the key for the typed term. [HT_APPLY_CONTRACT](proof/apply.ml) composes type checking and interning on resolved references. Zero implies a type error or a full dictionary on a miss, with the original term dictionary preserved. Otherwise the application has the declared type and the new dictionary represents it at the returned ID. The routine uses eight scratch bytes below the return slot and two arguments above it. Its frame permits updates to the scratch word, selected head and term records. A surrounding loop must separate the type arena and other live data from those writes to preserve them. The type and term references are internal operands from a valid prefix.

## Application declarations from bytes

[HT_COMB_DECLARATION](proof/declaration.ml) proves the return contract of ht_comb32 on arbitrary payloads shorter than 2^64−1 bytes given the length, location and separation conditions of the theorem. The type and term slot arrays must represent the prior declarations in order. The two dictionaries must encode their respective graphs over pure syntax, with both type count and term capacity below 2^31. The machine uses the validated classification table, six stack arguments and 88 bytes of stack scratch below the return address. [HT_PAIR_SUBROUTINE](proof/pair.ml) and [HT_ARGS_SUBROUTINE](proof/args.ml) justify the nested fetches. The [machine proof](proof/comb.ml) checks all 666 code bytes including the embedded routines.

Nonzero RAX implies that the functional reader ht_read_tmline on the e opcode followed by these bytes returns a term. The extended dictionary represents that term by RAX and its type has ID RDX. Every previous term mapping persists. The dictionary size either stays fixed or increases by one. Zero RAX implies parse or type failure, or a full term dictionary, and preserves the dictionary. The frame allows changes to the scratch, term records and term bucket heads. A caller that needs to keep the input, tables and type data must keep them disjoint from these writes. This result leaves line framing, dispatch, appending the new reference and the initial prefix invariant to the surrounding program.

## Abstraction and prefix updates

[HT_ABS_DECLARATION](proof/abstraction.ml) establishes the corresponding payload contract for f, opcode 102. The type record at the declared ID must encode the exact function type. [HT_VAR_READ](proof/binder.ml) relates the top two bits of the binder record to the Var constructor. This suffices for the pure reader. For the separate named reader, defined constants encoded by tagged variables would need an extra namespace check before use as binders.

[HT_EXTEND_COMB and HT_EXTEND_ABS](proof/extend.ml) take these payloads and an additional slot capacity. The type and term slot arrays initially represent the two sequences of prior declarations. The code and the 216-byte stack range starting 152 bytes below the return address must each be disjoint from the three mutable regions. The term records, term bucket heads and term slot array are pairwise disjoint. The theorem lists the other scratch exclusions. The proof covers the complete calls through RET, including failure when no reference slot remains.

Nonzero RAX is the exact new number of distinct terms. The functional declaration reader returns a term, and the term slots represent that term prepended to the logical list of prior declarations. The physical array grows upwards, so the latest declaration has distance zero. The updated term graph and dictionary agree and preserve the previous term mappings. [HT_INTERN_MAX](proof/result.ml) establishes the count calculation. [HT_EMIT_DECL](proof/emit.ml) proves the slot update and [HT_FINISH](proof/finish.ml) verifies its calling convention. Zero RAX implies an invalid declaration, a full term dictionary or a full slot array. Callers must stop on failure. The frame allows updates to the term slots, term records, term heads and 152-byte scratch, so a surrounding loop needs to separate all other persistent data from these areas. The caller still supplies the opcode choice, payload boundary and prefix invariant.

## Symbols and type slots

[HT_NAME_CONTRACT](proof/name.ml) covers ht_name, including an empty input or a name containing any octet. It assumes a valid suffix dictionary, capacity below 2^31, byte count below 2^64 and the stated disjointness of input, code, stack and dictionary. Its frame permits writes to 32 bytes of stack scratch, the record array and the bucket heads. Nonzero RAX denotes the exact string returned by ht_symbol and RDX gives the updated distinct count. All old name mappings persist. Failure implies either empty input or less remaining capacity than the byte count. Shared suffixes can allow success with less free space. [HT_NAME_LOOP](proof/name_loop.ml) proves the loop by induction over the reversed input. [HT_NAME_RESOLVE](proof/names.ml) connects this traversal to exact octet decoding. A surrounding line parser is responsible for printable ASCII constraints.

[HT_PUBLISH_TYPE](proof/publish.ml) takes a key satisfying ht_tykey for the supplied type. On success it extends the type graph and type slots and returns the canonical ID in RAX and count in RDX. Failure implies a full type dictionary or slot array. The code uses two stack arguments and 16 bytes of scratch. Its frame permits changes to scratch, the selected bucket, the record region and the slot array. HT_TYPES_EXTEND proves that extending the name mapping preserves the earlier type graph. The key precondition still requires verification by the caller.

[HT_TYVAR_DECLARATION](proof/tyvar.ml) discharges this key precondition for an entire a payload. It composes name insertion, key construction and publication, using 40 bytes of stack scratch. On success the type slot represents the type returned by ht_read_tyline on the payload prefixed by byte 97. RAX, RDX and R11 hold its ID, the distinct type count and the distinct suffix count. The caller must stop on zero RAX. An empty payload or exhaustion can cause failure, including when part of the name is already in the dictionary.

[HT_TOKEN_MATCH](proof/token.ml) proves exact comparison against any keyword of up to seven bytes. Each token starts with a one bit, followed by the bytes in order, and all longer strings map to zero. [HT_FUN_SUBROUTINE](proof/fun.ml) applies this to the suffix after decoding two type slots. It returns the packed function key in RAX when exactly the three bytes of "fun" remain and the two reads succeeded. Otherwise it returns the all-ones word. The caller must supply valid 31-bit type IDs for the packed fields to be meaningful and the error value to be distinct. The stack scratch range is 72 bytes. The arity field precedes the input to this routine.

[HT_TYCON_SUBROUTINE](proof/tycon.ml) covers arity parsing and the base cases. HT_ARITY_TWO proves when the canonical magnitude decoder accepts two and which bytes remain. HT_TYCON_SHORT proves that fewer than six bytes exclude a function type. [HT_TYCON_KEYS](proof/constructor.ml) proves agreement with ht_read_tyline on b payloads, using the type graph and its slots. No valid key can equal the error sentinel. HT_CONSTRUCTOR_DECLARATION combines decoding with publication. On success it gives the same ht_type_post contract as the type variable handler. On failure it gives rejection by ht_read_tyline or exhaustion. It needs 80 bytes of scratch.

[HT_ATOM_TERM](proof/atom.ml) publishes a checked term key and its type ID. The term must be represented by that key in the current graph and the type ID must represent its actual type. The routine preserves R11 and returns the new distinct term count in RAX, with zero signalling exhaustion. The reference array grows by one slot on every success, including repeated terms.

[HT_VARIABLE_DECLARATION](proof/variable.ml) discharges the term key and type obligations for d on a valid pure prefix. [HT_TYPED_FETCH](proof/typed_fetch.ml) gives the type and the remaining bytes. The entire suffix is the variable name. Name insertion preserves the term graph, and the key uses both the canonical name and type IDs. R11 returns the new suffix count. The routine uses 48 bytes of stack scratch. Zero RAX implies an invalid declaration, insufficient room for the worst-case suffix count, or exhaustion of the term or reference array. Stop on failure since a dictionary may have changed.

[HT_CONSTANT_DECLARATION](proof/constant.ml) covers c for the pure model, with the same ht_emit_post as the e and f handlers and 32 bytes of stack scratch. The reference must leave a single byte. Equality requires the declared type A → (A → Bool) and choice requires (A → Bool) → A. [HT_UNFUN](proof/unfun.ml) obtains the exact domain and codomain IDs on a function type. [HT_PREDICATE](proof/predicate.ml) checks a required domain and Bool result. [HT_PRIMITIVE](proof/primitive.ml) uses the appropriate component as A to obtain the exact term key or reject. The handler then publishes the key. It has no context of defined constants.

[The integration test](tests/declarations.c) calls all six handlers using the same arrays. It compares C dispatch with assembly dispatch and skips inference lines. This comparison checks the stored representations only.

## Forward reading

[HT_STREAM_CHECK](proof/drain.ml) proves equality of ht_stream_check bs and ht_check (MAP val bs) for every byte list. The [state transition](proof/advance.ml) updates the type, term, theorem and name histories, together with at most one pending inference. It checks each explicit claim before adding the result. The length of the unread suffix bounds the number of records remaining. [HT_RECORD_STEP](proof/record_step.ml) drops exactly one record and resets that bound. HT_RECORD_FAIL proves that a failed read on nonempty input implies rejection. At end of file the caller must use ht_finish_state instead. HT_MACHINE_STREAM relates the existing fixed-goal machine proof to this streaming function.

[HT_HEADER_SUBROUTINE](proof/header.ml) checks the eleven literal header bytes and returns the suffix length and address or an all-ones length. [HT_LINE_SUBROUTINE](proof/line.ml) consumes printable ASCII through one LF, permitting a zero-length line. [HT_RECORD_SUBROUTINE](proof/record.ml) rejects that empty case, missing LF and nonprintable data with zero RAX. Otherwise it returns the first byte in RAX, the payload address and length in RDI and RSI, and the next address and length in RCX and RDX. It needs eight bytes of stack scratch disjoint from code and input. These three machine theorems require an input length below 2^64. Successful framing still requires the caller to validate the opcode and payload.

## General driver and dispatch boundary

The general [driver](src/drive.S) occupies 229 bytes, including the header and record routines. [HT_DRIVE_START](proof/drive.ml) saves the callee registers, checks the header and either enters the body or exits with zero. HT_DRIVE_BODY splits one nonempty record and enters the handler with the payload span, opcode and context. HT_DRIVE_EOF reaches the same address with opcode zero and payload length zero. The record and EOF calls have distinct return addresses. HT_DRIVE_RESUME either stops on zero or resumes at the saved suffix. HT_DRIVE_EXIT restores the three saved registers, stack pointer and return PC.

[HT_DRIVE_LOOP](proof/drive_loop.ml) uses well-founded induction on the remaining byte count. The explicit ht_drive_contract requires the handler to preserve the saved stack and to implement the [chosen transition](proof/policy.ml) on success, including the new unread span. The invariant must survive the driver's register and stack scratch changes. On EOF a positive return requires ht_finish_state to equal the exact requested sequent. Effects of the handler outside this contract have no frame guarantee. [HT_DRIVE_SOUND](proof/drive_verify.ml) composes the blocks. **It is conditional on the handler contract and initialization.** Given those premises the call returns zero or returns one with reference acceptance and derivability. This theorem establishes no completeness or resource bound for the handler. Instantiating its premises is necessary before any general executable can claim soundness.

[HT_DISPATCH](proof/dispatch.ml) proves the branches at the handler entry, including the fallback for every value outside the six declarations. HT_DISPATCH_TARGETS proves the exact embedded wrapper bytes at each destination. The linked [test callback](tests/dispatch.S) passes over all other commands and counts the EOF call. It deliberately omits theorem checking and cannot instantiate ht_drive_contract.

## Shared declaration state

[HT_ROUTE](proof/route.ml) connects the dispatcher to the six [wrapper contracts](proof/layout.ml). The contracts relate a 152-byte header and three dictionaries to the same type and term histories. On success each wrapper appends one reference slot, preserves the meanings of earlier entries and implements the corresponding ht_advance step for every theorem database, name list and pending instruction. Failure may leave partially modified stores. The driver stops immediately on a zero return.

[HT_DECL_HANDLER](proof/handler.ml) proves the declaration case of the loop. The memory layout separates the mutable stores and 224 bytes below the loop stack pointer from the unread input, code and decoding tables. A further 32 bytes starting at that pointer hold the saved registers and caller return address. [The frame proofs](proof/keep.ml) account for driver spills, declaration calls and the prologue. The auxiliary state for the other instructions must be stable under these writes and under extensions of the declaration histories.

[HT_PREFIX_SOUND](proof/boot.ml) starts from zero counts and cleared hash heads. It assumes the input, code, tables, header, space bounds, and auxiliary state specified there. Its **unproved handler premise** [ht_remainder](proof/remainder.ml) starts at byte 4904, immediately after the driver and six-arm dispatcher. It still requires a proof of every nondeclaration transition and of the exact sequent check at EOF. Subject to those premises, returning one implies acceptance by ht_check and derivability of the requested pure HOL sequent. The theorem does not show that the linked test callback implements these operations or that any FLT certificate can pass.

## Pending inference operands

The [operand representation](proof/operand.ml) uses zero-based physical positions. A wire reference at distance d in an array of n entries denotes position n − 1 − d, where d < n. HT_SLOT_READ relates this position to the actual word in memory. An intervening declaration leaves earlier positions unchanged. HT_ABS_PAIRS accounts for the opposite orders of the on-wire substitution operands and the syntax passed to the kernel.

[HT_PACKET](proof/pending.ml) proves equivalence between the pure inference parser and a representation by opcode, two positions and a list of substitution pairs. HT_SAVED_RULE_EXTEND preserves the rule across both type and term extensions. [HT_SLOT_SUBROUTINE](proof/slot.ml) and [HT_DUO_SUBROUTINE](proof/duo.ml) implement position decoding for one and two possibly different counts. A return of all ones in RDX indicates failure. On success RDX is the exact suffix length.

[HT_QUEUE_ROUTE](proof/queue_route.ml) covers R, B, U, F, E, P, V and Z. On a successful call, the old pending word was zero and the three words at context offsets 152, 160 and 168 represent the pending instruction prescribed by ht_advance. F reads a term reference followed by a theorem reference. The other binary rules read two theorem references. The only possible memory changes are the three pending fields and 64 bytes below the handler stack pointer. This proof assumes the stated counts, layout, code, tables, stack and input spans. It does not check the truth of a claim. The [auxiliary invariant](proof/state.ml) keeps the original operands valid through intervening declarations and separates the unread bytes from mutable output areas.

[HT_QUEUE_SOUND](proof/queue_boot.ml) composes both dispatchers with the driver. At entry, the caller provides zeroed declaration counts, cleared lookup heads, a zero pending opcode and a zero theorem count. The theorem depends on the specified memory layout, the remaining auxiliary state and its preservation conditions. The [outstanding handler contract](proof/queue_control.ml) now starts at byte 5422. It includes the claims themselves, type and term substitutions, names and the exact goal at EOF. These premises are necessary to derive acceptance by the pure checker from a positive machine return. This composition remains conditional.

## Claims modulo alpha conversion

[ht_set_check](proof/claim_set.ml) is a second pure reference entry point. It shares the parser and the ten rule evaluator with ht_check. The [driver contract](proof/drive_loop.ml) has an explicit Boolean parameter selecting the comparison. This is a proof parameter. HT_DRIVE_SOUND, HT_PREFIX_SOUND and HT_QUEUE_SOUND specialize it to false, retaining the exact comparison and Model derivability. HT_DRIVE_SET_SOUND, HT_PREFIX_SET_SOUND and HT_QUEUE_SET_SOUND specialize it to true, concluding ht_set_check acceptance and ht_derives. All six theorems are conditional on their respective handler premises. HT_POLICY_NONCLAIM lets the same declaration and operand proofs apply in both cases.

The set checker requires a well-typed Boolean conclusion alpha-equivalent to the inferred conclusion. Every inferred assumption must have an alpha-equivalent claimed assumption, and conversely. Every claimed hypothesis must be Boolean and no two may be alpha-equivalent. An inference may produce duplicates, particularly when substitution identifies two variables. They require just one claimed representative. The next step uses exactly the terms written by the producer. This preserves operations such as B that examine binder spelling. An application must still check the exact requested final sequent, including an empty hypothesis list for a closed proof.

HT_SET_SOUND gives syntactic derivability in ht_derives. That calculus has the ten Model rules and a change of representatives validated by ht_matches. It is a distinct judgment from Model's original derivability on literal lists. [HT_SET_SEMANTIC](proof/claim_set_semantic.ml) proves both derivability in this calculus and validity in the same finite-individual model. The step proof applies Model's ten semantic rule theorems. For a change of representatives, SEMANTICS_ACONV transfers truth of each needed assumption and the conclusion under every legal valuation. The reverse inclusion and duplicate checks further restrict acceptance.

[Kernel evaluation](proof/claim_set_examples.ml) proves the new results for order.50, collapse.50, alpha.50 and pure.50, the three differences from ht_check, and ten rejecting mutations. In particular an alpha-renamed conclusion may be logically sound even when the pinned C verifier rejects its spelling. This policy does not promise C's exact acceptance language. Both HOL entry points still use Model's abstract VARIANT for capture avoidance. A deterministic implementation and an alpha refinement theorem are needed for general executable substitution.

[HT_SET_STREAM_CHECK](proof/set_stream.ml) proves equality between the set checker and a forward cursor on all byte lists. HT_SET_DRAIN_MORE unfolds one nonempty record and HT_SET_RECORD_STEP relates consumption to the machine record parser. The [cursor examples](proof/set_stream_examples.ml) reduce the forward recurrence directly.

[HT_LOCAL_RACONV](proof/local.ml) characterizes Model alpha conversion by equality of two locally nameless projections under paired binder environments. HT_LOCAL_BIND adds a binder by closing occurrences of the typed variable in a previously projected body. [HT_DIRECT](proof/direct.ml) shows that the eight fixed-arity inference checks expressed with this projection, set union, deletion and equality are equivalent to ht_set_step restricted to those eight rules. The first machine rule below specializes this comparison to identical named terms.

## Private claim intervals and final goal

The [eight-rule path](src/claims.S) starts immediately after the fixed queue dispatcher. It uses a 216-byte context with a pointer to term-slot indices, their capacity, a pointer to exclusive end offsets and a theorem limit. The limit requires an extra end-offset cell for the zero origin. For each theorem the last index of the interval is the conclusion. Earlier indices are the hypotheses. End offsets count cells. The [archive invariant](proof/claims.ml) associates each theorem with its exact wire terms and is preserved by appending term declarations. [HT_ARCHIVE_LOOKUP](proof/candidate.ml) proves the two memory lookups yield the specified typed reference.

[The x86 block proofs](proof/stage.ml) cover dispatch, bounds, the call to the bounded decoder, rejection of empty lists and decoder errors, writing the private end offset, entry to the validator and the return that publishes the next theorem. HT_CLAIMS_CANDIDATE connects a successful nonempty decode to the reference claim parser. HT_DIRECT_CLAIM requires the eight-rule check before extending the logical database. The complete claim path is now proved below for the three-rule validator.

[HT_CLAIMS_EOF](proof/end_check.ml) starts at the same dispatch address with opcode zero, a context described by ht_at_end and a pending flag reflecting the logical state. It preserves memory and returns zero or one. One implies the last sequent is exactly the fixed Boolean beta goal with no assumptions and no pending instruction. [HT_TARGET_LAST](proof/goal_return.ml) combines the singleton interval check with [the 316-byte goal routine](src/goal.S). [HT_GOAL_CODE](proof/goal_code.ml) proves the machine comparison and [HT_GOAL_EXACT](proof/goal_terms.ml) inverts its successful key comparisons through the three dictionaries. This lookup is independent of the order in which the symbols and terms were declared. It needs no preassigned object IDs. The EOF theorem assumes the input archive. It does not show that the C inference callback builds such an archive.

[HT_EIGHT_PREFIX](proof/claim_frame.ml) specializes the set-based general driver to the same beta goal. It starts with the blank declarations, zero pending word and theorem count, and a zero first archive boundary. The code, tables, stack and memory regions must satisfy ht_queue_boot, ht_proof_place and the entry predicates. HT_PROOF_PENDING protects stored references across new declarations, pending operand updates and stack saves. [HT_CHECK_FALLBACK](proof/claim_loop.ml) connects EOF to the driver and rejects every other unsupported opcode.

The intermediate theorem has one **handler premise**, ht_t_contract. On a t record, execution from offset 5,422 must resume at the driver with the suffix intact and the saved registers protected. A nonzero result must implement ht_set_advance and restore the whole invariant for the new state. This includes proving that the claimed theorem follows from the pending rule before publishing the archive entry. Under that premise the driver returns zero or returns one with acceptance by ht_set_check and derivability of the exact closed sequent. The C callback has no such proof.

## Projected substitution and claim tests

[HT_LOCAL_VSUBST](proof/local_subst.ml) proves that projecting Model's simultaneous substitution is equivalent to mapping its substitution list over the free variables of the projection. Replacement terms are projected at top level. Bound indices stay unchanged. The proof covers both branches of the binder case and relies on the freshness property of VARIANT.

[HT_LOCAL_INST](proof/local_inst.ml) proves the analogous result for type instantiation. Free-variable keys and binder types change while bound indices stay unchanged. The invariant of HT_INST_CORE accounts for both a successful result and a clash with the surrounding binders. When Model retries on a fresh variable the body has the same size, the abstraction has the same projection, and that binder cannot clash again.

[HT_PROJECTED](proof/projected.ml) connects both tests and the eight direct rules to ht_set_step for every rule, database and claimed sequent. It uses sets of projected hypotheses, allowing formerly distinct assumptions to coalesce. HT_PROJECTED_CAPTURE exercises a term substitution and a type instantiation that each require a fresh name in Model. These are HOL functions and theorems. The [ten-rule call](#the-ten-rule-call) uses the projection results for both substitutions.

## Union and deletion of projected hypotheses

[HT_MERGE_STEP](proof/merge.ml) models all branches of the [x86 merge](src/merge.S). Each input is a finite list of 32-bit keys followed by the reserved value UINT32_MAX. Neither deletion key may be the terminator. HT_MERGE_PROGRESS shows that each back edge consumes at least one parent entry. [HT_MERGE_SUBROUTINE](proof/merge_set.ml) proves termination through RET, memory preservation and the set equation on success. A zero return gives no conclusion. The implication needs no sorting premise. The producer should sort the lists to avoid false rejections.

HT_MERGE_CLAIM transports this equation to ht_emit_claim under an interpretation of the keys. Each deletion key must match exactly the intended class in its own list. For union without deletion, zero can be used if the list has no zero key. The caller must also establish that the sequent is Boolean, its claimed hypotheses are distinct modulo alpha, and its conclusion agrees with the rule. The current [projection harness](benchmark/projection/README.md#machine-code-comparison-on-the-same-lists) exercises the check outside the main driver.

## Projection IDs and the free-variable filter

[HT_LGRAPH_INTERN](proof/local_graph.ml) instantiates the interned graph with a two-bit tag and two 31-bit fields for bound indices, free variables, primitive constants, applications and binders. HT_LGRAPH_ALPHA identifies equality of interned top-level projection IDs with Model ACONV under the graph invariant. This requires comparing the entire key on a hash collision. [HT_MASK_SKIP](proof/free_mask.ml) allows skipping a subtree on a clear bit. HT_MASK_COLLISION explains why clearing a bit after closing one variable would be incorrect when a different free variable still needs the same bit. The x86 code for constructing this graph and maintaining the masks is still needed.

## First machine inference

[HT_ASSUMPTION](proof/validator.ml) specializes the validator interface at opcode 85 (U). [HT_ASSUME_RULE](proof/assume_return.ml) covers the 111 bytes of [ht_assume](src/assume.S) through RET. The operands and candidate are provided by the pending slot and archive invariants. The machine checks for exactly two cells, reads both terms through the slot array, compares their full typed references with the operand and checks that its type record has the Boolean key. [HT_ASSUME_CLAIM](proof/assume.ml) connects this to ht_direct. Success implies a valid assumption inference. Memory and the driver's saved registers are preserved.

This comparison accepts repeated declarations with the same canonical term and type, but can reject an alpha-equivalent spelling. The test binary includes the 6,439 previous bytes followed by this validator. Its callback asserts that it never receives U or EOF. This intermediate harness uses C for the remaining seven rules. The general driver theorem still requires composition through publication and the other rule cases.

## Linked three-rule validator

[HT_EQUATION](proof/equation.ml) follows two application nodes and checks the equality primitive. The typed graph gives the primitive instance and Boolean result type. A successful decode yields the actual operand IDs in R8 and R9. [HT_BETA_EXACT](proof/rb_terms.ml) checks the abstraction key against the argument ID and the claimed right-hand side. It requires a literal binder match. [HT_RB_RULE](proof/rb_return.ml) combines these checks with a singleton interval and the pending left operand. Both REFL and BETA require empty assumptions.

[HT_UNARY_VALIDATOR](proof/unary.ml) combines the U handler, the shared R and B handler, and a three-byte rejecting tail. For every pending opcode below 256 this establishes [ht_validator](proof/validator.ml), including termination through RET, memory preservation and ht_direct on acceptance. This covers the 438 bytes starting at offset 6,439. The full 6,877-byte section in `build/unary` has SHA-256 `1f0d89bad0de00bcb745879b8e055a1ab238b9b79759b2d39490629fc2242853`. The build compares these bytes to the constituent routines and checks the 512-byte decoding tables separately. The [tests](tests/unary.py) include a minimal beta proof, all three rules, 10,000 reflexivity steps and every strict truncation of the three-rule fixture. Driver integration and the unverified C launcher remain outside this validator theorem.

## The complete three-rule call

[HT_UNARY_MACHINE](proof/unary_semantic.ml) quantifies over the input bytes, layout, code address, caller's return address and saved registers. It is an x86 judgment for the general driver. The caller must establish [ht_unary_layout and ht_unary_entry](proof/unary_code.ml). They require the loaded checker bytes, input, decoding tables, stack and return slot, disjoint working memory, empty dictionaries and zero counts, and the initial end offset. They place no logical condition on the input. [The C adapter](src/unary_launch.c) and the system providing this memory are outside the theorem.

The machine returns zero or one. Return of one entails all of the following.

* `ht_set_check (MAP val bs) = SOME ht_beta_sequent` on these input bytes.
* The claimed closed beta equation is derivable in the pure calculus allowing changes of representatives.
* The same closed equation is valid in Model's semantics.

[HT_T_CLOSE](proof/claim_handler.ml) discharges the driver claim premise using the local validators. [HT_T_STAGE](proof/claim_finish.ml) keeps the candidate private until validation. [HT_VALIDATED_PUBLISH](proof/validate_call.ml) proves the successful transition updates the theorem count and clears the pending opcode. [HT_T_KEEP](proof/claim_memory.ml) and the [region proofs](proof/claim_place.ml) protect declarations, pointers, code, the saved frame and the suffix.

[HT_UNARY_BYTES](proof/unary_code.ml) splits a single loaded section at the exact machine offsets. The proof audit reads `build/unary.bin` extracted from the linked executable and compares each byte with the HOL definitions. The static tables are checked separately. The proof does not cover printing the target, allocating or initializing the stores, or file I/O. It permits rejection of valid inputs. The tested implementation uses literal equality, handles U, R and B and rejects unsupported claims.

### Interning projected terms

[HT_LINTERN](proof/lintern.ml) covers 123 bytes including the embedded
collision-checked dictionary operation. The caller supplies a key whose
fields encode the requested projected term, the correct low 32 bits of
the free-variable mask, and an existing projected store satisfying
`ht_lstore`. On nonzero return the resulting store satisfies the same
invariant, all previous ID meanings survive, and the returned ID denotes
the requested term. The proof distinguishes failure, an existing key and
insertion. The last case publishes the new count and mask. Writes are
confined to two stack words, the count, masks, chain heads and records.
This is a local contract. Callers must justify the supplied masks and
keys and maintain the store when named dictionaries grow.

[HT_CLOSE_INSPECT](proof/close.ml) follows the x86 close dispatcher from
its entry to return, the interner or the compound-node path.
[HT_CLOSE_READY](proof/close_terms.ml) interprets those control transfers
using the mask and key invariants. A successful direct return denotes
the unchanged term. The tail call supplies the correct bound-index key
and mask. The remaining branch identifies an application or lambda with
valid child references. These lemmas do not cover the recursive calls.

[Compound cases](proof/close_repack.ml) have local contracts for saving
and restoring registers, preparing the first recursive call, continuing
with the operand after a successful operator call, propagating failure,
and packing the result. [HT_CLOSE_JOIN](proof/close_join.ml) takes the
final child's ID in RAX, constructs the corresponding key and mask, and
calls the verified interner. It reaches the register restore at byte
215 with failure or an extended projected store. It assumes that the
pending operator or binder type and the new child already have the
required meanings.

[HT_CLOSE_SUBROUTINE](proof/close_verify.ml) composes those local results
into a machine contract for all 348 bytes, including recursive calls
and the embedded interner. Its proof inducts on the frame count. The
[application case](proof/close_first.ml) carries the operator result
through the operand call, and the [lambda case](proof/close_body.ml)
increments the depth. [The call invariant](proof/close_call.ml) allows
48 bytes per frame plus 16 for interning, within a 65,536-byte scratch
bound. The depth plus the remaining frame count must fit in 31 bits.
Given a valid store, an input projection ID and a positive named ID for
the variable to close, a nonzero return denotes exactly `ht_close v d t`
and preserves all earlier projected IDs and masks. Failure can leave a
partial store and must abort the check. The outer loop must establish
those preconditions and check for zero. No bound on successful replay
time follows from this theorem.

The released projection loop supplies 1,024 recursive frames to each
binder closure. It rejects if a path still requires another frame
after those have been used. A mask can cut a path short, so the tree
depth alone need not cause rejection. This limit is independent of
the visit counts for `S` and `T`. The [deep stack experiment](RESULTS.md#deep-abstractions-and-proof-export)
has a different image and memory contract.

[HT_CACHE_ALPHA](proof/project_cache.ml) relates equality of two 32-bit
cache loads directly to Model alpha conversion. It requires the cache
invariant, which associates every filled named slot with its projection
in the empty environment. HT_CACHE_PUBLISH extends this invariant by one
slot. HT_CACHE_NAMED and HT_LSTORE_EXTEND permit growth of the named
dictionaries. The latter uses HT_LGRAPH_COVER to show that every free
variable contributing to a mask already has a stable name ID.
[Loop instructions](proof/project.ml) and [node construction](proof/project_nodes.ml)
have local x86 contracts. [HT_PROJECT_STEP](proof/project_step.ml)
proves that one iteration preserves the cache and adds a correct entry.
[HT_PROJECT_RUN](proof/project_loop.ml) inducts on the number of unfilled
slots up to the target, including the case of a cache hit.

[HT_PROJECT_SUBROUTINE](proof/project_return.ml) covers the entire 744-byte
routine, from entry through the hardware return. Its preconditions include
a valid named DAG, a target ID denoting a term, a valid projection store
and cache prefix, and disjoint code, data and stack regions. It uses
49,200 bytes of stack below the return address. A nonzero result denotes
the empty-environment projection of the requested term. The new cache
length is the maximum of the old length and requested ID. Every existing
projected ID still denotes its original term. Forward references in a
compound node cause rejection, so the proof needs no separate ordering
assumption about the named dictionary. As with close, a zero result must
abort verification. The cached checker invokes this routine before each claim.

[HT_ALPHA_SUBROUTINE](proof/alpha_return.ml) covers 793 bytes, including
the projection routine. Both input IDs must denote named terms in the
same typed DAG. The caller supplies a valid cache prefix and 49,216
bytes below the return address. Identical IDs return 1 immediately.
Otherwise the comparator requests the larger ID, so a successful call
also covers the smaller ID. [HT_ALPHA_VALUE](proof/alpha_result.ml)
relates the two 32-bit values to Model's `ACONV` without any assumption
about hash collisions. On success the result is 1 exactly for
alpha-equivalent inputs and 2 exactly for inequivalent inputs. The
cache remains valid and earlier projected IDs retain their meanings.
Zero indicates failure and must abort the check, including when a
caller wants to establish inequality. The original `build/unary` still requires exact IDs.

[HT_ROUTE_KNOWN](proof/route.ml) strengthens declaration dispatch with
two caller-chosen relations, one for types and one for named terms.
[ht_known](proof/known.ml) requires every pair in these relations to
hold in the current dictionaries. Each successful declaration preserves
both relations. Empty relations give the original dispatch contract.
The [declaration handler](proof/handler.ml) lets the auxiliary state
select its relations before execution. This is needed to keep cached
meanings across declarations. The memory footprint alone only guarantees
that declarations leave the separate cache bytes untouched.

### Keeping the cache across claims

[HT_LINK_PREFIX](proof/projection_boot.ml) extends the driver theorem
with a projection store, starting with zero heads, zero records and a
zero-length filled prefix. The remaining premise is the claim contract
for this extended state. [HT_LINK_PENDING](proof/projection_queue.ml)
carries the link through the stack saves, dispatch, arbitrary successful
declarations and fixed-arity queue operations. The two lower bounds can
remain unchanged as long as they cover all filled cache entries.
[HT_PROJECTION_OPEN and HT_PROJECTION_SAVE](proof/projection_keep.ml)
transport this persistent information to and from the actual current
DAG. No named dictionary must be copied at run time.

The development binary `build/cached` calls the projection routine on
the last named ID before checking any claim. The resulting full cache
allows read-only validators to use two array loads for alpha comparison.
The cache and interning tables are writable only during projection. A
failed projection must stop checking. The original unconditional call
theorem applies to `build/unary`.

[HT_PRECACHE](proof/precache.ml) covers all 790 bytes from the claim
validator entry to an early failure return or the start of rule
checking. It requires the projection state and named DAG invariants,
the actual named count at offset 72, and the specified layout. It uses
49,208 bytes of stack below the return address. On continuation, every
named term has been projected. [HT_COMPLETE](proof/refl_result.ml)
turns this into the read-only alpha comparison property. HT_REFL_RULE
requires exactly one claim slot, checks a typed equation and compares
both sides with the operand. [HT_CACHED_TAIL](proof/cached_validator.ml)
combines it with the literal U and B cases. The call proof below connects these contracts to the archive.

## The cached call

[HT_CACHED_MACHINE](proof/cached_semantic.ml) proves the full x86 call
for `build/cached`. It accepts the same fixed beta goal, with U, R and B
and an alpha-aware R validator. [HT_PC_RUN](proof/cached_link.ml)
specializes the projection proof to the actual term dictionary and
transfers the resulting comparison guarantee to the read-only rule
checks. [HT_PASS_FRAME](proof/cached_memory.ml) protects the staged
archive, saved addresses, code, input suffix and declarations.
[HT_PC_CONTINUE](proof/cached_finish.ml) checks the result before
publication. An exhausted store can be left partially written only on
rejection. [HT_PC_CLOSE](proof/cached_handler.ml) discharges the claim
premise of HT_LINK_PREFIX. [HT_CACHED_SOUND](proof/cached_sound.ml)
discharges all remaining validator premises.

The layout and entry conditions in [cached_code.ml](proof/cached_code.ml)
require initialized empty stores, the projection header at context
offset 216, correct named storage and cache capacities, and disjoint
buffers and stack as specified. The 7,903 bytes of the `.ht_cached`
section have SHA-256
`f3d1481bce6b006c57c4ad6e9fe2b186d0a8db4d4ff25bbb9f40ef39abdd6932`.
The proof gate compares every byte with the HOL code definition and
checks the theorem's hypotheses. As in the original call theorem,
allocation, input acquisition, the C caller and result reporting are
outside this proof. A successful return implies reference acceptance
and derivability, and the Model theorem gives validity. Completeness
and an upper bound on the time to a successful return remain open.

## The inference call

The [five-rule executable](src/inference.S) extends the cached driver
with [P](proof/eqmp.ml) and [Z](proof/deduct.ml). Its 9,211-byte
`.ht_inference` section has SHA-256
`44e62b4149d788fbc2427c53574b4a5a3aa344274f18b7aa96d5359781221465`.
[HT_INFERENCE_MACHINE](proof/inference_semantic.ml) starts at its first
byte with the [specified entry state](proof/inference_code.ml) and
covers the code through return. A return value of one entails acceptance
by the reference set checker, derivability and Model validity of the
fixed closed beta goal. This uses the same allocation, input, and table
assumptions as the cached call. The System V adapter saves RBP, R14
and R15 outside that section. The internal call can clobber these
registers. The adapter, file I/O and reporting are outside the theorem.

For each binary claim [HT_BINARY_VALIDATOR](proof/binary.ml) reads both
parent slots from the archive and applies the [hypothesis
check](proof/sets.ml) after the conclusion check. The cache represents
alpha classes on the live DAG. [HT_ENCODED](proof/encoded.ml) constructs
an inverse on these represented terms in the proof. Neither injectivity
of a hash function nor hypothesis ordering is assumed. The walk can
reject valid reorderings. Each binary case has a copy of the same
verified hypothesis code.

## The seven-rule call

The [program theorem](proof/program.ml) combines the first 7,229 bytes
of the driver with a table of validators. Each opcode needs a proof
that its path either rejects or establishes its reference step. The
[seven-rule instance](proof/seven_code.ml) appends 3,871 bytes of
validators. The SHA-256 of the resulting 11,100-byte `.ht_inference`
section of `build/seven` is
`5f589294da1a34e514d396642c756ecbfaf3db831177719775e5a6645cc234ff`.
[HT_SEVEN_MACHINE](proof/seven_semantic.ml) covers that section through
return with the same goal, caller obligations and exclusions as the
five-rule proof.

[Transitivity](proof/trans.ml) compares the middle terms of the two
parents and checks the two outer endpoints against the proposed
equation. [Application congruence](proof/mkcomb.ml) decomposes the
two proposed applications and compares their operators and arguments
against the corresponding parents. Both paths use the
[three equation checks](proof/equations.ml) and the existing binary
hypothesis check. All comparisons of these endpoints use projection
IDs, so a change of bound variable alone preserves the match.

## Abstraction precheck

[HT_FREE_RUN](proof/free_run.ml) verifies a conditional 241-byte pass.
The [first 101 bytes](src/absopen.S) skip every non-F opcode.
For F they check the tag of the variable, resolve the parent's interval
and pass its hypotheses to [HT_VISIT_RUN](proof/visit_run.ml). The
[140-byte traversal](src/visit.S) uses a private stack below RSP. On an
application it saves the operator and processes the argument first.
A matching binder hides the variable throughout its body. A matching
free variable, an exhausted visit budget or a full stack on a push
causes rejection.

The [archive lookup proof](proof/visit_range.ml) identifies the roots
of the scan and proves that they remain readable despite scratch writes.
A successful fallthrough establishes the free-variable side condition
of the pending rule. The frame confines writes to 49,152 bytes below
RSP and preserves the three saved driver registers. See the [limits
and tests](benchmark/projection/README.md#abstraction-side-conditions).
The eight-rule executable links this pass to the equation and hypothesis checks.

## The eight-rule call

[HT_EIGHT_MACHINE](proof/eight_semantic.ml) covers all 12,055 bytes of
the `.ht_inference` section in `build/eight`, SHA-256
`9801467b1ab818533b14e647daff8167c664d12a776437f4463024300421aacd`.
Under the [entry and layout conditions](proof/eight_code.ml), return
value one entails acceptance by the set checker on the actual input
bytes, derivability and Model validity of the fixed beta goal. The
caller supplies disjoint storage and initialized tables. The adapter,
file I/O, allocation and success report are outside the theorem.

The [preparation proof](proof/ready.ml) combines the ABS precheck
with projection. Both borrow scratch below RSP. Their writes must
preserve the input, code, saved registers, return addresses, declarations
and theorem archive. The precheck also preserves the projection tables.
The [claim handler](proof/ready_handler.ml) carries its conclusion through
validation and publication. A claim becomes a parent only after both passes
succeed.

The [F validator](proof/abs_rule.ml) checks the literal named lambda
keys for both sides of the equation. It checks the candidate hypotheses
for type and distinctness. It supplies the same parent twice to the
[union walk](proof/setone.ml), using idempotence of set union. Literal
checks and the forward walk can reject valid alternate encodings.
Traversal and storage limits also permit rejection. All eight rule
contracts have proofs and the remaining opcodes reject.

## Projected substitution comparison

[HT_SMATCH_SUBROUTINE](proof/sreturn.ml) covers all 254 bytes of
[smatch.S](src/smatch.S), including both returns, with the private register
convention described in the source. It takes two projected IDs and a list
of projected source and replacement pairs. The precondition requires a
[stable view](proof/sframe.ml) of code, keys, masks and the pairs outside
the 49,152-byte scratch area below the return address. The caller must
establish that view. [HT_SMATCH_MODEL](proof/ssite.ml) derives it from
the projected store, pair array and nonoverlap conditions, and proves
that returning one implies `ACONV (VSUBST il l) r`. The caller must also check the source variables and replacement
types before using the result as an inference.

A successful return proves the direct image equation on projected terms.
[HT_SIMAGE](proof/simage.ml) identifies that image on a whole term with
the projection of Model's VSUBST. Equality of projections implements
alpha-equivalence. [HT_REPLACE_SKIP](proof/simage.ml) justifies skipping
an entire subtree when its free mask has no bit in common with the
substitution sources. A filter hit still requires exact checks.
[HT_SM_LOOKUP](proof/slookup.ml) uses the first matching ID. Application
descent saves two pending 31-bit IDs in one word. An abstraction compares
the type ID and recurses on the closed body, with no binder-name lookup.

[HT_SM_TREE](proof/stree.ml) proves the recursive comparison by induction
on the source. A mismatch or exhaustion of 6,144 pending pairs or the
16,777,216-node budget can return zero. The internal call preserves the
table arguments, RBX, R12, R13 and memory outside scratch. The full
eight-rule call does not execute this code. Handling S additionally
requires decoded bindings, a parent and candidate, checking the two
hypothesis sets and composing the result with publication.

### S operand preparation

[HT_SBIND](proof/sbind_loop.ml) takes the physical output of the
list decoder and the corresponding logical slot relation. On success
the [96-byte loop](src/sbind.S) has checked every pair and replaced
the slot numbers in place with the two projection IDs, in wire order.
R8 contains the disjunction of the source bits. A rejected pair can
leave an already converted prefix in this private buffer. The buffer
must be disjoint from the return address. The caller must supply a
stable view of code and term slots during conversion. [HT_SB_READY](proof/soperand.ml)
derives the slot properties from named terms and a filled projection
cache. [HT_SB_HEAD_STEP](proof/sbind_step.ml) proves the variable tag
and type check including repeated entries. The standalone tests also
exercise the handoff to the comparison routine.

### S claim comparison

[HT_SCLAIM](proof/sclaim_run.ml) covers the 451 bytes starting at
[ht_sclaim](src/sclaim.S), including the comparison helper. It assumes
two ranges ending at the two conclusions, a stable mapping from the
slots to projected terms, checked replacement pairs, and 49,232 bytes
of stack scratch. A return of one implies the claimed conclusion is
the image of the parent conclusion and the claimed hypothesis set
equals the image of the parent set. The empty case compares only the
conclusions if both lists are empty. Otherwise the routine checks
each inclusion separately. Distinct parent hypotheses can have the
same image. A failed search or exhaustion can reject. This result
alone does not check the Boolean types or uniqueness of the claimed
hypotheses, decode the pairs, or establish that a parent is proved.
The eight-rule executable still rejects S.

### S validator

[HT_SRULE](proof/srule_run.ml) covers all 810 bytes in the
[standalone test section](tests/srule.S). The machine audit compares
the extracted bytes with the concatenation in HOL. The prefix checks
duplicate projections and Boolean types for the hypotheses, checks
the Boolean conclusion, and passes the decoded slot pairs to the
binding loop. [HT_SRANGES](proof/sranges.ml) reads the parent and
candidate endpoints from the archive and passes their addresses to
the conclusion and hypothesis comparison. A return of one implies
`ht_set_step (HInst j il) db (h,q)`. The frame allows changes only to
the pair array, the stack scratch and permitted registers.

The theorem requires a parent lookup, the relation between the decoded
slots and logical replacements, the two ranges and stable reads from
the dictionaries, cache, slots and archive. [HT_SL_ARCHIVE](proof/srange.ml)
connects the abstract roots to stored sequents. [HT_S_VALIDATOR](proof/svalidator.ml) establishes those premises
from the saved S rule, raw pairs and a live store stable outside the
two scratch regions. It obtains the parent from the old database and
the private candidate from the newest slot. It constructs the actual
intervals and projection functions from the store.

### S and T queue

The [expanded context](src/inst.h) is 312 bytes. A separate pair buffer
has a pointer at offset 288, capacity at 296 and count at 304. These
fields survive the staging of a claim. [HT_SQ_ROUTE](proof/sub_route.ml)
covers the 568 bytes following the fixed-arity dispatcher for either
substitution opcode. On success the old pending tag was zero, a parent
and an even number of slot indices have been decoded, and the saved
rule agrees with a streaming step on the original payload. A successful
decode says nothing about validity of the eventual claim. [HT_I_LINK_PENDING](proof/inst_link.ml)
keeps the saved pairs and projection invariant across intervening
declarations. Only a pending S or T can require a nonempty pair buffer.
The next successful decode overwrites its count. The conditional
prefix theorem HT_I_LINK_PREFIX still requires the branch at byte
5422 to handle both substitutions, claims and EOF.

[HT_SQ_STEP](proof/inst_step.ml) proves the streaming transition for
both queue tags through the return to the loop. It shows that the
decoded pairs, registered parent and the surviving declaration and
projection stores all describe the same logical step.
[HT_I_PREFIX](proof/inst_fallback.ml) adds the new EOF path, using
the same beta target, and rejects unsupported tags. This leaves one
claim-handler premise at byte 5990. It covers the whole t handler,
including reading, validating and publishing the claim, for any
pending rule. These are conditional results for the new layout.

## The nine-rule call

[HT_NINE_MACHINE](proof/nine_semantic.ml) proves the same entry-to-return
result as the eight-rule call for the 13,447-byte `.ht_inference` section of
`build/nine`, SHA-256
`f769f93f152d0cc237e36217e9beb7e7a418da91710730a20577e8d90e72ce84`.
Under [ht_nine_layout and ht_nine_entry](proof/nine_code.ml), return
value one implies acceptance by the set checker on those input bytes,
derivability and Model validity of the fixed beta sequent. There is no
remaining inference or claim-handler premise. The System V wrapper,
allocation, initial table contents, input and report remain caller
obligations. In particular, the caller provides a separate array of
64-bit operand slots and stack scratch extending 49,280 bytes below
the checker entry RSP.

The [staging proof](proof/inst_stage.ml) carries the pending list to
the [preparation pass](proof/inst_ready.ml). A successful projection
covers all named nodes at the time of this claim. [HT_IV_VIEW](proof/inst_site.ml)
establishes the stable dictionaries, slot IDs and archive boundaries
used by S. [HT_IV_NINE](proof/inst_guard.ml) selects the S validator
or the previous eight-rule table. T cannot pass the latter, even
with a nonempty operand list. [HT_IC_VALIDATE](proof/inst_validate.ml)
connects successful validation to the logical step and publication.
[HT_IC_CLOSE](proof/inst_close.ml) discharges the last handler premise.
Only the claimed sequent survives. The scratch buffer may be overwritten
by the next substitution. As before, bounded resources and restrictive
checks can reject valid proofs.

## The ten-rule call

[HT_TEN_MACHINE](proof/ten_semantic.ml) has the same success result and
caller responsibilities as the nine-rule call. [ht_ten_layout and
ht_ten_entry](proof/ten_code.ml) specialize the shared driver to the
14,603-byte section in `build/ten`, SHA-256
`00949280409e75a797e55e4d8e942f3f7b53e6808f3961e5f34f88161957ee41`.
The conclusion still specifies the fixed beta goal. There are no
assumptions about the validity of any inference.

At byte 8038 [the guard](proof/type_guard.ml) selects T or skips its
1,142-byte validator. [HT_TV_VIEW](proof/type_site.ml) gets the original
type slot vector, dictionaries, archive and memory separation from
the driver state. [HT_TRULE](proof/trule_run.ml) covers the validator
through return. [HT_TBIND](proof/tbind_loop.ml) checks the source
type-variable tags and rewrites decoded slot pairs to canonical type
IDs in scratch. The [616-byte comparison](proof/treturn.ml) respects
first-match order, instantiates typed free variables and binder types,
and preserves bound indices. [HT_LOCAL_INST](proof/local_inst.ml) connects
this test to Model even if a binder would have to be renamed.

Both substitutions use [the same scan](proof/sclaim_run.ml) in both
directions. The claimed hypotheses must be distinct modulo alpha.
Several original hypotheses can have the same image, so comparing
list lengths would be wrong. [HT_TCLAIM_STEP](proof/tclaim_step.ml)
connects the T image test to the set-based rule. [HT_SUITE_TEN](proof/suite.ml)
discharges the validator contract for the shared publication and return
proof. A successful claim archives the named terms from the trace.
**Completeness limit for T.** The current matcher permits 2^26
(67,108,864) node visits per comparison. Exhaustion rejects the claim,
even when the two projected graphs represent a valid instance.
The bound counts occurrences after unfolding sharing. An unchanged
hypothesis in pruned Fermat needs 20,389,425 visits. The [regression
test](tests/tmatch.c) includes a shared input just below the budget
and a larger one that must fail. The same source and destination ID
can still be wrong after a type substitution.

The comparison stack and traversal budgets are finite. A valid claim
can be rejected on exhaustion.

## The export-enabled call

[HT_EXPORTS_MACHINE](proof/export_semantic.ml) takes arbitrary input bytes,
[layout conditions](proof/export_contract.ml) and an [entry state](proof/export_code.ml).
A successful return implies that `ht_set_check` on those bytes returns the
exact beta sequent, which is derivable and valid in Model. The statement
has no handler premise. It concerns the last theorem regardless of its name.

The record call at offset 49 now targets a [ten-byte gate](proof/export_gate.ml)
at offset 14,603. EOF still goes to 229. The gate sends ordinary records
to 229 and slash records to the [572-byte routine](proof/slash_run.ml).
The latter reads an existing theorem index and a nonempty name, interns
its suffixes separately and rejects reuse of a full name. Distinct names
can refer to one theorem. The [invariant](proof/marks.ml) requires a
nonzero mark for each name already used. No theorem is imported on the
strength of a mark. [Ordinary records](proof/export_inner.ml) preserve the
label data. [Slash records](proof/export_step.ml) preserve the declarations,
archive, pending inference and unread suffix.

The [adapter](src/unary_launch.c) additionally provides the five words
at offsets 312 through 351, separate label storage and zeroed hash heads.
The initial label count must be zero. Marks are zeroed for usability.
A stray nonzero mark can reject a fresh label.

Run `make prove-exports` for the separate [proof session](proof/exports.ml).
[The module selector](scripts/export-modules.py) specializes the asserted
driver bytes and record route, skips proofs of superseded entry points
and redirects dependencies in `build/exp-proof`. It keeps the original
handler contract for the ordinary branch. HOL Light checks the changed
object and replays the proofs. The audit compares the entire linked
`.ht_inference` section with the concatenated program in the proof, checks
the axioms and rejects open hypotheses or free variables in the reported
theorems. The section with a runtime bucket mask has SHA-256
`8e442f14703fe7da65276fc2a0e0751c9b7c1eb1a292a053302c7db681253783`.

## The separate goal comparison

[HT_EXPECT](proof/expect_return.ml) covers all 316 bytes replacing the
fixed comparison at section offset 6,691 in `build/specified`. It takes
the packed root from the trace's named DAG and a separate list of 16-bit
words. Context offsets 352 and 360 hold the address and word count.
[The traversal proof](proof/expect_loop.ml) counts down the remaining
tokens while maintaining a stack of at most 6,144 pending references.
Its scratch is 49,152 bytes immediately below the return address. The
caller must supply [stable reads](proof/expect_graph.ml) of the graph,
goal and code outside that scratch.

The encoding uses prefix order. A variable carries a name followed by a
type. An abstraction encodes the binder as a complete variable. Each
name byte other than the last has its ordinary value. The last has 256
added. The HOL encoding reserves 521 for an empty name. The executable
graph uses only nonempty names.

| Token | Constructor | Children in traversal order |
|---:|---|---|
| 512 | Var | name, type |
| 513 | Equal | operand type |
| 514 | Comb | function, argument |
| 515 | Abs | binder, body |
| 516 | Bool | |
| 517 | Tyvar | name |
| 518 | Fun | domain, codomain |
| 519 | Ind | |
| 520 | Select | result type |

[HT_EXPECT_INJ](proof/expect_tokens.ml) gives exact named equality from
equal encodings. The stored conclusion can be alpha-equivalent to a rule
result. It must still match the supplied goal exactly. The adapter limits
the goal file to 16 MiB and rejects partial tokens. The [tests](tests/specified.py)
exercise the last usable scratch cell and exhaustion on the next push,
capture avoidance, choice, individual and variable types, truncated
streams, changed bytes and trailing tokens.

[HT_SPECIFIED_MACHINE](proof/specified_semantic.ml) composes the comparator
with the actual export-enabled driver. Its premises are [ht_sg_layout](proof/specified_body.ml)
and `MAP val ws = ht_expected_term goal`. Its [entry state](proof/specified_code.ml)
adds the buffer and two context words to the export-enabled call. These
locations must be disjoint from the listed writes, including the pushes
at startup and the scratch used by the final traversal. The equality
premise identifies the requested theorem. The caller must independently
check which term its file encodes.

[HT_SG_EQUIPPED](proof/specified_code.ml) extracts the comparator bytes
from the actual target slot. [HT_SG_EOF](proof/specified_eof.ml) checks
the final archived conclusion with no hypotheses and no pending rule.
[HT_SG_CONTRACT](proof/specified_contract.ml) joins ordinary and name
records while preserving the goal. The result restores the caller's saved
state and returns 0 or 1. In the latter case the reference set checker
returns exactly `SOME ([],goal)` and both `ht_derives [] goal` and
`[] |= goal` hold. The logical theorem has no validator premises.
`make prove-specified` runs the separate proof and checks the linked
section against the HOL definitions. It is included in `make prove`.

## Named regions

[HT_NAMED_ENSURES](proof/footprint.ml) lifts an x86 call contract
to preserve a predicate P. A layout maps names of any type to byte
ranges. Only the finite list of names participating in the proof
needs a pairwise nonoverlap assumption. The proof checks that the
read and write names are listed and disjoint. The frame relation must
imply `ht_protected` outside the writes. The footprint proof for P
shows that agreement on every subrange of the read regions suffices
to preserve P. HT_FOOTPRINT_AND combines predicates by concatenating
their footprints. HT_NAMED_FRAME provides the corresponding rule for
an individual state transition.

The [theorem store](proof/claim_frame.ml) has a header, cells and
end offsets. [HT_STORE_SCRATCH](proof/live_regions.ml) preserves it
across a call using 49,152 bytes of private scratch. [HT_SCHEME_STORES](proof/scheme_proper.ml)
instantiates that rule for the polymorphic matcher. The [A reader](proof/ahead_store.ml)
combines the [declaration footprint](proof/decl_footprint.ml) with the
theorem store to survive writes in its 72-byte stack region.

[HT_B_CONTRACT](proof/bcontract.ml) exposes seven write ranges for
the 1,843-byte constructor call. They cover 80 bytes below the stack
pointer, the argument array with two prefix words, two counters,
the type dictionary, its bucket heads and the type slots. The directory
footprint includes three header words, every operator row and its
name bytes. The proof preserves the directory on both success and
failure. On success it also preserves the meanings of prior IDs.
The caller still has to supply a directory faithful to the signature.

HT_ARENA_REUSE allows writes across a discarded suffix of a word
arena while keeping the live prefix intact. It requires the combined
byte count to fit in the address space. The statement concerns the
surviving cells. A separate liveness proof must rule out surviving
references to the discarded suffix, including hash links and cached
IDs, before a checker can safely reuse those IDs.

[Write region inclusion](proof/write_regions.ml) is defined by the
ranges that stay disjoint. HT_SUBWRITES_PAIRS specializes the caller's
separation facts to a smaller callee write set. HT_SUBWRITES_FRAME
lifts the callee's guarantee back to the caller. The [linked A
check](proof/ajoin_space.ml) uses both directions for a shared stack
and parameter arrays shorter than their capacity.

## The required Fermat declarations

The extended executable has two different lists. The ordered manifest
of names is proposed by the launcher from the trace. Independently,
the externally supplied [26 vectors](tests/anchors.tokens) are computed
from [the FLT specification](proof/fermat_goal.ml) by HOL Light and
checked for exact agreement during proof replay. As with the final goal,
the caller must supply that content and keep the vectors immutable.
The vectors are comparison data. No theorem enters the archive from
either list.

[HT_AN_ROUTE](proof/anchor_route.ml) restricts the extra comparison to
a claim with a pending C or D request and a nonempty vector list. A
failed claim returns failure. Following successful publication of an
exact declaration fact, [HT_ANCHOR_FINISH](proof/anchor_finish.ml)
reads the last archive cell, calls the existing exact comparator and
either leaves the cursor alone or advances it by one 16-byte row. Its
invariant says that each required declaration is already present or
still has a comparison vector waiting. [HT_AN_EOF](proof/anchor_route.ml)
forces failure if any rows remain.

A defining equation exposes its constant and right-hand side. The
representation law of a type definition exposes its predicate,
abstraction and representation constants, parameter list and type
index. Under the checked index convention, indices 1 and 2 identify
prod and num. [HT_ANCHOR_IDENTIFIES](proof/typed_pins.ml) proves
injectivity in precisely the direction needed for this fixed history.
It does not assert that every other type operator is determined by
its index alone across different histories.

[HT_TG_D_MACHINE](proof/typed_d.ml) and [HT_TG_T_MACHINE](proof/typed_t.ml)
start at the extended dispatch gate. The former resolves D or rejects.
The latter requires a pending subset claim, returns the exact requested
law on success and publishes it in the archive. These are local results.
The typed driver proof below supplies the entry conditions and connects
the cursor to checked declaration facts.

## Composition of the typed driver

[HT_TD_ENTRY](proof/typed_entry.ml) starts with the complete typed
section in memory. It quantifies over the input bytes and an invariant
`state_ok`. The x86 manifest guard establishes the uniqueness of
proposed names before initialization. The [driver](proof/typed_drive.ml)
checks the header, calls offset 25737 for a record and 25720 at EOF
relative to the post-manifest entry, and restores the caller's saved
registers. [HT_TD_LOOP](proof/typed_loop.ml) inducts on the number of
remaining input bytes. A successful X consumes its adjacent claim.
[HT_TD_ADVANCE](proof/typed_stream.ml) requires both logical transitions
on those bytes, including the original claim argument.

This intermediate theorem is conditional on `ht_td_prepare` and `ht_td_contract`. Boot must
establish the invariant from the initial memory, the checked names and
the driver's stack writes. The contract must preserve the caller's
saved words, tolerate the driver's frame, handle EOF and either reject
or extend the invariant after a matching full-checker step. The
postcondition states that a nonzero return is 1, `ht_flt_check`
succeeds on the input and the translated history satisfies
`ht_pflt_result`. The final theorem discharges both conditions below.

`make prove-typed` is the isolated 28-bit composition replay. It loads
the shared state and goal-comparison proofs with the actual typed
call displacements. [HT_TD_IDENTICAL](proof/typed_assembly.ml) compares
their drive constant against the first 229 post-manifest bytes. This
matters because the state predicates themselves assert that those code
bytes are in memory. The earlier classical checker calls a different
address. The [EOF proof](proof/typed_eof.ml) uses the common goal
checker after verifying that all three counters are zero, with the
pending ordinary inference checked by the common code. It requires the
actual goal vector, live archive and remaining-declaration invariant at
EOF. The loop invariant supplies these for every reachable state.

[HT_TD_RECORDS](proof/typed_state.ml) specializes the invariant and
reduces the contract to the record clause `ht_td_rows`. It obtains the
shared initial state from [the two seed records](proof/typed_seed.ml),
[reset fields](proof/typed_reset.ml) and actual code and goal bytes.
`ht_td_guard` requires the extra state to survive any writes in the
40 bytes below the caller's stack pointer. This covers both the
initialization and loop frames. The proof checks the initial empty
pending slots and the count of 26, then uses the live archive, pending
request and remaining declarations at EOF. The isolated typed build
removes the code equality using `HT_TD_IDENTICAL` in
`HT_TD_RECORD_MACHINE`. The extra declaration invariant at this stage is
a parameter. The next steps instantiate it, establish it at startup
and prove the record clause. In particular, initializing the
count alone says nothing about the contents of the 26 vectors.

[HT_TD_GATE](proof/typed_dispatch.ml) moves the record premise to the
typed gate at offset 18763. It carries the current [input suffix](proof/input_suffix.ml)
and proves which return address is on the stack. For a monitored claim,
the extra return slot leads to the comparison at offset 25794. Every
other record returns to the ordinary guard at offset 54. On a failure
either path can [return zero](proof/typed_post.ml) without any assumption
that the logical stores survived. On success the final guard checks
user binders for f, F and S.

[HT_TD_REQUIRED_START](proof/typed_vectors.ml) starts with the actual
array of descriptors spelling the independently calculated plan.
HT_TD_WATCH_READ obtains the descriptor at the live cursor for a
monitored claim. HT_TD_VECTOR_FINISH returns a cursor that still covers
every outstanding dependency, given a published declaration theorem,
the indexed history and the comparator's memory preconditions.
Establishing those inputs inside the handlers is still required.

[HT_TD_CONDITIONAL](proof/typed_instance.ml) instantiates the invariant
and discharges startup from the actual entry predicates. The theorem
[HT_TD_CHECKER](proof/typed_assembly.ml) removes the drive byte equality
in the typed process. The adapter supplies the initialized memories,
buffer sizes, layout and independently specified vectors. The machine
checks the proposed manifest for uniqueness. The proof uses that result
only on the branch that passes the guard.

The [extra state](proof/typed_book.ml) records the current operator and
bijection tables, the C-equation index, the manifest suffix, the cursor
for required facts and the pending C equation. [HT_TD_RANGES_A](proof/typed_ranges.ml)
keeps references inside the initial input, the name of ind and the
two growing tables. The [dictionary agreement proof](proof/typed_agree.ml)
recovers the same name and type IDs for the directory and projection
cache from the keys in memory. [HT_TD_XA_HANDLER](proof/typed_axiom.ml)
covers the axiom subroutine with the three required vectors and the
two logical steps for a successful X and t.

At this stage the remaining behavioral premise is `ht_td_handlers`. For every parsed
record it requires the code at the typed gate either to reject safely
or to carry the appropriate updated invariant and record semantics back
to the loop. Each path needs its own buffer separation and capacity
arguments. No result here establishes this premise from a successful
test or from the logical well-formedness of the input.

[HT_TD_PARTIAL](proof/typed_assembly.ml) further narrows the obligation
to [ht_td_open_cases](proof/typed_cases.ml). The excluded branches come
from the proved cases. The final proof splits on the actual byte and
pending request and applies the corresponding theorem. The caller
must supply the static separation conditions of those cases.

The [pending-rule invariant](proof/typed_admissible.ml) records
`ht_admissible ds r` for an ordinary request `r`. The inference may
precede its claim by several declarations of terms and types. The
invariant follows from the empty state and every successful transition,
including the two records consumed by X. HT_TD_CHECKED_HANDLERS transfers
the existing case proofs to this strengthened invariant. This adds no
entry premise and no machine field.

For [D](proof/typed_companion.ml) the write set includes one nested
stack slot and the two words at context offsets 392 and 400. A failed
lookup can return zero. On success the new pending request names the
second law of a type definition. The archive and both dictionaries are
unchanged. The loop resumes on the suffix after the terminating newline.

For [b](proof/typed_type_slot.ml) the gate may add a new public type
slot and intern its representation. The old directory and projection
cache use the same type IDs. [HT_TD_SLOT](proof/typed_growth.ml)
carries this agreement across a successful insertion and reestablishes
the full invariant. The earlier substitution packet, pending type law,
declaration cursor and theorem archive all stay live.

For [A](proof/typed_subset.ml) the initial layout describes the whole
input, initial manifest and possible positions of the operator and
bijection tables. [HT_TD_PROMOTE](proof/typed_subset_space.ml) obtains
the memory conditions for this call using the actual suffixes and
live array bounds. [HT_TD_A_UPDATE](proof/typed_subset_update.ml)
reconstructs the loop state with the new subset type, two consumed
manifest entries and the request to publish its first law.

The [t case for subset laws](proof/typed_law.ml) begins with the pending
request and the current bijection table. On success a singleton fact
enters the archive, the pending state clears and both dictionaries
survive. The first law bypasses the anchor. The second can trigger the
[monitor](proof/typed_monitor.ml), which reads the last proof slot and
uses the actual dictionaries and descriptor to check the required
formula. [HT_TD_MONITOR_RETURN](proof/typed_monitor_return.ml) preserves
the updated loop invariant even when the descriptor cursor moves.
A failed claim can also return through the extra stack frame. Byte 116
uses a separate path for constant equations and ordinary claims.

[HT_TD_PICK](proof/typed_pick.ml) handles dispatch to the shared gate.
It preserves the record arguments, return addresses, stores and archive,
including the pending code when no inference supersedes it. If the typed
gate rejects an attempt to replace a pending subset claim, the proof
follows the zero return.

For [X](proof/typed_x.ml) success consumes two records. The latest term
must match a vector of the fixed three-axiom policy and the next line
must claim that same term, with no hypotheses. The proof derives the
matcher inputs from the live dictionaries, carries the archive across
the comparison stack and checks publication. It advances the input
pointer past both records and restores the invariant with no request
pending. The separate handler premise no longer covers any X record.

For [t after C](proof/typed_defclaim.ml), the last consumed manifest row
is indexed by [the number of names](proof/typed_claim.ml) in the preceding
history. Each subset contributes both bijection names. The latest pending
equation fixes the symbol name and the exact theorem. The
[shared reader](proof/typed_reader.ml) checks the row through the live
symbol and term tables at either stack depth. [HT_OT_PUBLISH](proof/opaque_theorem.ml)
connects the decoded slot to a singleton in the archive. HT_TD_DEF_MACHINE
includes the optional comparison of the new fact against the current FLT
dependency and the return to the loop. The ordinary claim proof follows below.

For [C](proof/typed_c.ml), an empty manifest or a pending ordinary
inference forces rejection. The initial uniqueness scan and
[consumed prefix](proof/typed_c_enter.ml) give freshness of the proposed
name even when the previous history includes type declarations.
[HT_TD_INSTALL](proof/typed_define.ml) ties the stored equation to the
decoded slot and checks the side conditions for extending this theory.
On a successful write, [HT_TD_C_UPDATE](proof/typed_c_update.ml)
reconstructs the type directory and bijection table, advances the
manifest by one name, extends the symbol table and records the equation
as the pending claim. The dependency cursor can advance only when
the corresponding t passes the monitor.

For [d](proof/typed_user.ml), the checked type index gives the proper
type of the new user variable in the current theory. The qualified
decoder interns its name and term. HT_TD_SLOT preserves the earlier
references, the symbol and type directories and any pending inference
or definition. The tag and return frame survive the writes even when
the decoder rejects.

For [a, e and f](proof/typed_decl.ml), the ordinary decoder starts
with the type IDs from both the projection cache and the live type
directory. Each remains valid when a public slot is added. For f the
successful return also requires a user variable as binder. The
[translation of primitive nodes](proof/typed_import.ml) proves that a
well-formed equality or choice type cannot expose the private Ind leaf
of a type constructor. HT_TD_DECL_BODY applies to primitive c at the
export gate too.

[HT_TD_INSERT](proof/typed_constant.ml) covers c from the nested
qualified decoder through the symbol lookup and scheme matcher.
For a definition in the current theory, the proof uses the guard on
the actual substitution computed by the matcher. The weaker conclusion
that some substitution exists would lose the exclusion of raw Ind.
This theorem starts after the branch that handles bijection names.

[HT_TD_CONST_CASE](proof/typed_const.ml) connects all c routes to the
typed driver. The [preflight](proof/typed_croute.ml) recovers the slot
and exact name suffix. When the type directory has entries beyond ind,
[HT_TC_USE](proof/typed_cuse.ml) checks the suffix against the bijection
directory. A successful instance justifies the direct reader. A miss
still requires the ordinary definition check. Primitive names take the
export gate. The [two qualified paths](proof/typed_ccommit.ml) preserve
the same driver invariant, including the pending request, with different
stack frames. The case requires twice the directory capacity to fit
in a 64-bit word. This bounds the number of bijection rows.

[HT_TD_REGULAR](proof/typed_inner.ml) applies the shared ten-rule
machine proof only after excluding all declaration bytes. This matters
for the frame argument. The declaration wrappers can write the type
and term dictionaries. Queue, claim and export paths must leave the
extended directory's references to those dictionaries intact.
[HT_TD_ORDINARY](proof/typed_ordinary.ml) lifts the queue semantics,
including the F and S name checks and T replacement types.
[HT_TD_REQUEUE](proof/typed_requeue.ml) recovers the logical request
from the pending opcode and the definition flag, including the case
where a name record leaves the request unchanged.

[HT_TD_ALL_CASES](proof/typed_normal.ml) exhausts the remaining
byte and request combinations. The final [HT_TYPED_MACHINE](proof/typed_assembly.ml)
states its layout and entry interface explicitly. Neither `ht_td_handlers`
nor `ht_td_open_cases` appears in it. The entry conditions describe the
loaded bytes, input, return slot, register arguments, empty arenas,
seeded type store, capacities, buffer separation and exact descriptor
contents. The manifest may point into the untrusted file. The machine
checks the proposed names. The launcher must still supply well-formed
descriptors and stable, accessible memory. The call theorem covers
the checker section, excluding the adapter's file mapping, allocations,
reporting and exit status. It makes no claim that every valid input fits.

The [optional vector scan](src/hint_scan.h) changes only the search for
proposed names in the adapter. The uniqueness guard and the checks against
actual declarations cover even an arbitrary manifest satisfying the call
contract. A scanner bug can cause rejection or failure to meet the memory
contract. The scanner cannot authorize an extra definition or a different
pinned statement in a call satisfying that contract.

### Testing the caller

`CPU=17 make test-typed-entry` uses Linux, GDB with Python and
`/proc` to stop at `ht_inference` in the linked 28-bit executable.
This is the first instruction of the checked section, at the call from the
16-byte [System V wrapper](src/inference.S) after three register saves. The [test](tests/entry.py) compares the loaded
code and input with the files. It reads all five head arrays and the
symbol array, the two seeded type records, both character tables, the
goal, the three axiom vectors, all 26 anchors and the manifest. HOL
Light independently checks the [target](proof/typed_goals.ml) and
[anchor](proof/typed_pins.ml) token files during proof replay.

The test checks disjoint ranges including 49,688 bytes below the
entry stack pointer and the return slot. It includes a prospective
operator slot below the table for the separation condition in
[ht_td_a_space](proof/typed_subset_space.ml). At capacity the
[code](src/ainsert.S) returns before writing that slot. For the pruned
and unpruned files the test passed with 59 disjoint ranges each and
3,608 and 4,146 name rows respectively.
The test stops before the checker runs and supplies no timing data.
It checks a particular launch. It does not prove that the adapter
establishes the predicates on every system or that the file stays
immutable during the call.

We repeated the two-breakpoint test on `build/checker-fused` with
[the partitioned atomic input](RESULTS.md#partitioned-atomic-proof).
The initializer restored the poisoned destinations. The test read
all 3,113,349,733 input bytes, 3,603 manifest rows and 60 disjoint
regions. Reproduce the test on the timed file with

```sh
taskset -c 18 python3 tests/entry.py --compact --startup --huge-pages \
  build/checker-fused build/fermat-atoms-partitioned.50
```

### Compact filter and startup

The [compact replay](RESULTS.md#compact-machine-proof-replay) uses
[the generated 28-bit specialization](scripts/compact.py). The binary
contains 18 copies of the [77-byte interner](src/compact.S). The
upper half of each bucket records the low five bits of all resident
keys as a bit mask. [HT_FILTER_MISS](proof/chain_mask.ml) justifies
skipping the chain when the corresponding bit is zero. Otherwise the
routine compares exact 64-bit keys. Links count eight-byte words,
IDs count records, and capacities must be below 2^31. Lookup works
at capacity. On a miss at capacity the jump to offset 3 uses three
bytes inside the multiplier as a return-zero sequence. The
[x86 proof](proof/compact.ml) checks that instruction decoding too.

The initial Bool and Ind keys remain 0 and 1. The second record
links to word offset 2. Bucket zero starts with mask 3 and head 4,
giving the packed word `0x300000004`. The ordinary compact and
page-hint launchers must supply those values. The [entry audit](tests/entry.py)
checks them with `--compact`.

The separate [startup build](src/startcall.S) places the
[table and name bytes](proof/startup_data.ml) immediately before the
entry address. The [starter](src/startup.S) reads the three pointers
at context offsets 32, 56 and 456. It writes the two records, bucket
zero, the ind operator row and four context words. [HT_START_FRAME](proof/startup_code.ml)
limits the writes. [The raw entry](proof/startup_entry.ml) requires
neither preset values at these destinations nor a caller-selected
table pointer. The remaining zeroed heads, layout, descriptors and
vectors are still caller obligations. `make prove-compact` now also
checks the bytes of `.ht_start` and the [combined call](proof/startup_machine.ml)
from `ht_startup` to return. See [replay status](STATUS.md).

### Sparse tables and page advice

The current [typed launcher](src/typed_launch.c) uses private, anonymous
Linux mappings for tables of at least 128 MiB. `MAP_NORESERVE` requests
that the kernel skip advance swap reservation. It preserves zero fill,
table sizes and the entry contract. The caller still owes usable memory
throughout the call. A failed mapping gives exit 111 before entry.
See the [small-machine test](SELF_CHECK.md#why-does-the-launcher-reserve-so-much-memory).
With `strace` installed, `make test-checker-memory` checks the flags,
page advice and failure diagnostics on a sparse input.

### Transparent huge pages

`make typed-wide-thp` uses a separate Linux launcher. It requests
`MADV_HUGEPAGE` on private, zero-filled anonymous mappings for arrays
of at least 128 MiB. A failed mapping or advice call gives exit 111.
Linux can accept the hint and still use base pages. This changes neither
the logical layout requirements nor the entry assumptions. The build
requires the extracted checker bytes and character table to match
`typed-wide` byte for byte. The launcher remains outside the proof.

`make typed-compact-thp` makes the analogous comparison with the
compact interner and its different type seeds.
`CPU=17 make test-thp-entry` checks both launchers on the pruned input
and exercises the altered declaration histories. `CPU=17 make bench-thp`
times both launchers alongside C with the [six-order procedure](RESULTS.md#all-six-orders-on-one-core).

### Parameterizing the typed call

[HT_TASK_MACHINE](proof/typed_assembly.ml) carries one [task](proof/typed_task.ml)
through the loop. Its goal and three axiom descriptors encode closed
Boolean terms. The plan has fewer than 2^64 entries. The entry
conditions require the corresponding cursor count, descriptor words
and axiom vectors. On success [HT_TASK_PLAIN](proof/typed_requirements.ml)
gives a checked theory, its required declarations, the well-formed closed
statement and a direct derivation with empty hypotheses. Only axioms
authorized by this task are permitted. A caller selecting arbitrary
axioms is responsible for what those axioms mean.

An empty plan requests the conclusion in the trace's checked theory.
To associate a familiar mathematical meaning with the symbols, supply
their defining equations and subset specifications. The machine checks
a subset's operator number, representation predicate, parameter list and
both conversion functions. The second bijection law omits the external
type name. `ht_entry_shape` erases just this field. Constants match
exactly. The reserved index policy also recovers `prod` and `num` at
indices 1 and 2, which suffices to recover the entire [Fermat plan](proof/typed_pins.ml).
Other operators take their introduction number plus two. No trace
producer gets to choose different definitions for the pinned entries.

The [replay script](scripts/prove.sh) universally quantifies the shared
task variable of intermediate lemmas before checking closure. It checks
the exported general and Fermat call theorems directly for free variables
and undischarged hypotheses. Both theorems concern the same instructions.

### What about claims before the last one?

The separate [`build/requests` checker](REQUESTS.md) starts with
the original files. [`HT_CHECK_GOALS`](proof/two_files.ml)
proves that every nonstandard `X` in the goals file is derivable with
empty hypotheses in a checked theory agreeing on shared definitions.
`HT_CHECK_REQUESTS` permits imports from earlier checked proof files.
The [comparison of declarations](proof/request_names.ml), the
[request reader](proof/request_reader.ml) and the [matching rule](proof/request_match.ml)
are all part of this HOL function. No C++ verdict is a premise.
The [history theorem](proof/request_history.ml) covers every proof
claim even with zero requests. The [count theorem](proof/request_count.ml)
counts qualifying record positions, so duplicates count separately.

[`HT_GOALS_MACHINE`](proof/rq_machine.ml) lifts this result to a returning
x86 call. `HT_REQUESTS_MACHINE_HISTORY` covers the whole series, including
the count and the existence of matching proof claims. The caller supplies
the [program and original file mappings](proof/rq_layout.ml), the stack,
arena and budget. A positive result in `RAX` is one plus the count. Zero
makes no logical claim. These theorems use their own [native runtime](src/requests.S)
and [instruction table](src/requests.inc). The [C loader](src/request_launch.c)
is outside the theorem and does no parsing of HOLTrace data.

### How does the streaming call use both original files?

[`HT_STREAM_GOALS_MACHINE`](proof/scale_machine.ml) has the same
[`ht_requests_proved`](proof/request_answer.ml) conclusion. Its
`ht_scale_call` precondition takes two byte lists. It quantifies
existentially over memory layout and candidate words. No equation in the
precondition identifies a word vector with an intended theorem, axiom
or definition. The caller must expose two views of the same memory,
as byte arrays for the [request program](proof/scale_program.ml) and
word arrays for the published engine. [`HT_SCALE_VIEWS`](proof/scale_views.ml)
relates these views.

[`ht_scale_gate`](proof/scale_gate.ml) reads the goals and checks the
candidate words. The [memory contract](proof/scale_layout.ml) requires
the proof bytes, startup image and initial tables to remain available
under writes confined to the front end's arena and two saved words.
[`HT_SCALE_BRIDGE`](proof/scale_bridge.ml) proves that a failure returns
zero and success transfers control to the published starter with the
checked data. [`HT_SCALE_LAYOUT` and `HT_SCALE_START`](proof/scale_layout.ml)
establish the hypotheses of [`HT_START_TASK_MACHINE`](proof/startup_machine.ml).

On success `RAX` is one and `R12` holds the request count plus one.
The [stronger postcondition](proof/scale_sound.ml) includes derivability
of all claims in the proof and a hypothesis-free claim in the file
that answers every request. The [input restrictions](STREAM.md#which-files-work-here)
matter for acceptance. The theorem covers return and soundness on
arbitrary bytes under the call contract.

The [adapter](src/scale_call.S), [loader](src/scale_launch.c) and
reporting remain outside the proof. A bad proposal can cost time or
cause rejection. The program still has to check every comparison word.
Neither the optional [proposer](src/scale_propose.cpp) nor a diagnostic
replay can grant an axiom or change a rejection into acceptance.

### Where does automatic search run?

The default `build/holtrace-goals` now links the proved components to
a C loader. For automatic streaming, [the launcher](src/echo_spawn.h)
starts `holtrace-goals-search` using [`exec`](https://man7.org/linux/man-pages/man2/execve.2.html).
Only the companion links the C++ proposer. It maps the two input
descriptors read-only. Its standard output and error point to one pipe
to the parent. The parent requires a normal exit with status zero and
decodes the reply as a saved hint file. No child addresses, result count
or verdict are used to set the answer. General mode and `--hints`
start no companion.

This is a property of the [tested launcher](benchmark/holtrace-goals-v3.txt).
The machine theorem starts at the [entry snapshot](ENTRY.md) in the
parent. It allows arbitrary proposals within the layout. The C code
that maps the files, decodes the lengths, scans for name slices,
constructs the call, handles failures and reports the result remains
outside the proof. The historical v2 launcher used an in-process search.

In v3 and v4 the [companion](src/echo_search.c) closes the input descriptors,
sets `no_new_privs` and installs a [seccomp filter](src/echo_filter.h)
before the C++ parser sees the first byte. Search uses the existing
read-only mappings. The filter checks the x86-64 architecture and
allows only the following calls.

* `write`, `writev` and `close` on descriptors 1 and 2, both pipe writers.
* `mmap` with `PROT_READ | PROT_WRITE` and `MAP_PRIVATE | MAP_ANONYMOUS`,
  plus `brk`, `munmap`, `mremap`, `madvise` and `futex`.
* `rt_sigreturn`, `exit` and `exit_group`.

The [Linux filter](https://docs.kernel.org/userspace-api/seccomp_filter.html)
requests `SECCOMP_RET_KILL_PROCESS` for anything else. The parent
reports exit 111 on setup failure or a child killed by a signal.
[Tests](tests/goals-filter.c) exercise the production startup with a
stand-in for the parser. This restriction applies only to the companion
after setup. The loader, executable startup, filter and OS remain
outside the theorem. Keep files immutable and use separate resource
limits if needed. Neither process has a time or memory limit imposed by
the filter.

### Can one call cover either checker?

Yes. [`HT_GOALS_FLAT_MACHINE`](proof/goals_flat.ml) quantifies over
the mode and original bytes. Its premise `ht_goals_flat` reads only
the initial state. [The checklist](ENTRY.md) gives the registers,
input buffers, code, disjoint ranges and required zeros.
`HT_GOALS_FLAT_ENTRY` proves the nested precondition of
[`HT_GOALS_CHECKER`](proof/goals_machine.ml) from this premise.

[`HT_GOALS_ENTRY_EXISTS`](proof/goals_example.ml) constructs a state
meeting both preconditions and proves return for either choice of
mode, arbitrary return address, up to 1 GiB of goals bytes and one
proof shorter than 8 GiB. It obtains [realizable instruction tables](proof/goals_table.ml)
from their defining equations, then [places the bytes and sets the
registers](proof/goals_memory.ml). The size bounds apply to these
examples. They establish that the call conditions can hold. A return
can still be a rejection.

In the [default
specialization](scripts/catalog.patch) general mode starts at `rq_check`.
The [general table](src/intro_general.inc) implements the ordered file
checker. Streaming starts at `ht_deck_start`, followed by `ht_sheet_start`
and `rq_check`. For the [tagged v1 code](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v1)
the streaming entry was the earlier 89-byte `ht_sheet_start`.
The [streaming table](src/sheet.inc) checks a short
specification and witness appendix before returning to the assembly
builder. The launcher can pick either valid entry layout for a single
proof. That choice affects completeness. A nonzero answer in either
mode gives [`ht_requests_proved`](proof/request_answer.ml). The count
plus one is in `RAX` for general calls and `R12` for streaming calls.

[`HT_DECK_CODE`](proof/deck.ml) covers 173 bytes. Starting with the
original and combined lengths, the engine's vector block and a pointer
to the goals descriptor, the builder computes the count, the appendix
view, the scratch pointer and byte views of the comparison vectors.
`HT_DECK_LOOP` covers the variable-length part. The caller must bound and
separate the buffers, including room for the descriptors and scratch.
The internal [builder contract](proof/deck_entry.ml) requires the next
stage's layout for every state satisfying this output and the write
bounds. [`HT_FLAT_AFTER_BUILD` and `HT_FLAT_VIEW`](proof/goals_flat.ml)
discharge these obligations using the [memory frame](proof/goals_frame.ml).
The old contents of the output slots may be arbitrary.

The [scan contract](proof/sheet_entry.ml) requires a scratch buffer
large enough for the proof, the original byte count and a layout that
works for arbitrary contents of the scratch output with their matching
length. [`HT_SHEET_CODE`](proof/sheet_code.ml) proves the scan returns
at the first byte of the runtime with exactly [`ht_sheet val 2 bs`](proof/sheet.ml)
and its length in the designated places. This step assumes no syntax
and reads no proposed name list. Mode 2 inspects the first byte of a
line. Modes 1 and 0 copy or skip until the next LF. The 183-byte
implementation may advance by 16 in skip mode. `HT_SHEET_WINDOW`
proves that two overlapping 128-bit reads exclude every LF immediately
followed by `A` or `C` across the 16 boundaries when the probe misses.
It also accounts for the byte at position 16, which the next step
still has to process. `HT_SHEET_PROBE` proves the instruction behavior,
including the guard on remaining length. A partial record cannot
bypass the complete-file check. On hardware the caller must select
the vector path only with AVX available and enabled. The adapter's
CPU feature check and OS support are outside the theorem.

For a separate hardware check on the Xeon Platinum 8173M,
`make test-sheet-cosim` passed [four comparisons](tests/cosim-sheet-results.txt)
with the pinned s2n-bignum simulator. The [test](tests/sheet-probe.py)
checks the assembled scan against the HOL byte list and takes bytes
92 through 158 inclusive. These are the 14 instructions from the first
`mov eax` through `vptest`. The [harness](tests/cosim-sheet.ml) points
`R10` into the simulator's memory buffer, runs the sequence unchanged
and clears the temporary address while preserving flags. It uses
seeded random data, then cases with LF and `A` at offset 0, LF and
`C` at offset 1 and LF and `A` at offset 15. The last case reads
the tag at offset 16. The simulator compared the defined outputs
and reported no skips. This samples the model on one processor.

[`HT_SHEET_LINES` and `HT_SHEET_ALL`](proof/sheet_rows.ml) relate those
bytes to the reference parser. For a successful check every installed
constant name and every type operator occurs in the corresponding list
from the scan. The [reader](proof/sheet_test.ml) selects each goals
definition with any such name in its namespace. It checks the signature
of this selection, the meanings of standard symbols, and that every
request is expressible using the selection. The engine has to retain
the selected entries. [`HT_SHEET_AGREE`](proof/sheet_transfer.ml)
uses coverage in one direction and retention in the other to recover
exactly the shared definitions in the conclusion. This includes a
type name reused with two different conversion names. The manifest
remains a checked proposal for the proof engine alone.

The [combined streaming postcondition](proof/goals_sound.ml) requires a claim
without hypotheses in the original file for each request. The [boundary
proof](proof/echo_prefix.ml) excludes a partial last line. The [copy
proof](proof/echo_copy.ml) follows empty substitutions back into the
original archive. Even the fixed reflexivity used to finish the check
cannot serve as a witness. A [copied equation](proof/goals_basis.ml)
can suggest a different spelling of a constant body or subset predicate.
`HT_SPELL` requires the same declaration fields and the same locally
nameless body. The guard checks the standard meanings modulo alpha and
coverage of every selected declaration. The engine checks the exact
equations in the proof's spelling.

For a subset type the pinned second bijection equation omits the
operator name. The engine recovers `prod` and `num` from their reserved
indices. For every other subset the [guard](proof/echo_probe.ml)
requires three consecutive syntax records in the appendix. They apply
the operator by name, construct a function type with that domain and
cite the representation constant at that type. [`HT_PROBE_SCAN`](proof/echo_identify.ml)
connects those bytes to the operator and constant lookups performed by
the proof checker. Type substitution preserves the head operator of the
representation function's domain. Uniqueness of symbol and operator
owners therefore forces the name and index to identify the same entry.
`HT_PROBE_IDENTIFIES` and `HT_PROBE_INCLUSION` recover exact retention
of the declarations before the copy argument uses them. No assumption
about the proposer's name lookup enters the theorem.

The two files can number subset operators differently. The proposer
writes suggested swaps as ordinary type-variable rows in the appendix.
The [goals program](proof/sheet_test.ml) applies the resulting permutation
to the goals declarations and request terms before checking retention
and witnesses. It requires the permutation to fix 0 (`ind`) and checks
language membership on both sides. A swap sequence always has an inverse,
even if numbers repeat. Name checks and exact equation comparisons still
apply to every selected spelling. No matching of names by the launcher
is assumed.

Why does this give the original agreement theorem? In
[`ht_binder_match`](proof/binder_entry.ml) the only replaceable field
is the body. Projecting it at the empty environment retains the types,
free names and which binder binds each occurrence. `ht_rebinding` also
requires every replacement binder to be a user variable. This matters
because constants and user variables use distinct prefixes in the same
term datatype. `HT_BINDER_DECLARE` preserves well-formedness, schemes
and operators. `HT_REBIND_PROOF` preserves a derivation with its original
hypotheses and conclusion. For a subset introduction, `HT_REBIND_WITNESS`
reuses the witness term and proves the renamed nonemptiness fact by an
empty instantiation and alpha comparison. `HT_REBIND_THEORY` then
transports the entire history.

In [general mode](proof/binder_general.ml) `HT_BINDER_HISTORY` applies
this to the final history of the series before the original exact
comparison, including the policy on generated type variables. In
[streaming mode](proof/binder_stream.ml) `HT_BINDER_INVERSE` uses
uniqueness of declaration owners to invert the spelling choice on
shared entries. [`HT_SHEET_TRANSPORT`](proof/sheet_transfer.ml) recovers
a checked history containing the moved selection literally. This history supplies
the answer proofs. The original history still accounts for every
claim in the proof file.

[`HT_OP_DERIVES` and `HT_OP_THEORY`](proof/operator_plain.ml) show that
renumbering in the direct calculus preserves derivations and theory
extensions, including the nonemptiness proofs at type definitions, when
the permutation preserves the axiom policy. [`HT_MOVE_TYPE`](proof/operator_transfer.ml)
relates the operation on encoded types to the direct one. `HT_MOVE_POLICY`
checks the three standard axioms. `HT_MOVE_AGREE`, `HT_MOVE_THEORY`
and `HT_MOVE_PROOF` apply the swaps in reverse order to the **whole**
checked theory and each answer. Thus `ht_echo_result` retains witnesses
in the original proof's numbering, while `ht_requests_proved`
uses the original goals and a theory in their numbering. No specification
bytes are rewritten before the call.

### Does the faster reader change the meaning of the file?

Both tables use [blocks of 64 entries](proof/reader_table.ml) for the
type, term and theorem archives. `ht_unblock` interprets a table as a
newest-first list. `HT_UNBLOCK_PUSH` proves that insertion becomes
`CONS`, including at a block boundary. `HT_UNBLOCK_LENGTH` and
`HT_UNBLOCK_EL` recover the list operations. The
[compiler](proof/rq_source.ml) passes the table to a specialized
procedure whose conclusion still refers to that list. The code need
never construct the list for an indexed read.

`HT_BLOCK_READER` gives an equality for `ht_read_spec` on **all**
inputs. [`HT_BLOCK_INITIAL`](proof/reader_series.ml) covers each proof
in a series. [`HT_ECHO_BLOCK_START`](proof/reader_echo.ml) covers the
local syntax in the appendix. The [direct symbol and operator
tests](proof/reader_scope.ml) and [sharing of closed axiom data](proof/binder_rules.ml)
also use proved equations. The assembler discharges the procedure
proofs against the generated rows of each table. There is no assumption
that a C++ index or a suggested declaration is correct.

### How are the two machines connected?

The [streaming entry conditions](proof/arena_layout.ml) concern only
the initial state. `HT_ARENA_VM` translates the VM's byte preservation
into the same memory frame used for the assembly builder. `HT_ARENA_FILES`
shows that preservation of the 16-bit words preserves the file views
read as bytes. [`HT_RESERVE_SETUP`](proof/reserve_code.ml) fills the
512-byte context from the mapping address, byte length and 96 bytes of
external descriptors. [`HT_RESERVE_STORE`](proof/reserve_store.ml)
establishes the required initial store. [`HT_ARENA_BOUNDS`](proof/reserve_bounds.ml)
proves that the listed internal ranges are disjoint and contained
in the mapping. [`HT_MAPPED_ENTRY`](proof/arena_layout.ml) now derives
the detailed layout of the internal stores from this result. The public
entry uses `ht_arena_external` for the mapping and stack, and
`ht_vm_external` for the earlier request pass. The proof checks the
downward-growing operator and bijection tables for every admissible
count. The caller must supply initially zero table
heads, unchanged input bytes, a suitable stack and disjoint buffers.
The [launcher](src/echo_launch.c) remains responsible for allocation,
copying the proof and attaching the appendix at the actual boundary,
providing the same buffers to both stages, and reporting the result.

The [live entry test](tests/goals-entry.py) stops inside the linked
binary at `rq_check`. It reads back both kinds of input descriptors,
the original bytes, the comparison program and the return stack. On
the streaming path it also checks the proof boundary, shared pointers,
permissions on the proof copy, all five initial head arrays and the
other required zeros. After startup it repeats the [engine layout
audit](tests/entry.py), then checks the return registers and the
printed count. This tests individual launches. Correct file loading
and operating system behaviour remain assumptions of the result.

### How does the fast goals launcher use the published image?

The [two-file launcher](GOALS.md) passes a proof with a generated suffix
and one closed task to the published Fermat image. Each request appears in the
suffix as an explicit claim with empty hypotheses, including requests
with free variables. For zero requests the suffix proves a reflexive
equation. [HT_TASK_ACCEPT](proof/typed_requirements.ml) gives
`ht_full_check` on these bytes. [HT_FULL_EVERY_CLAIM](proof/goals.ml)
then gives `ht_xproof` and `ht_pderives` for every claim parsed by
`ht_has_claim`, with that claim's own hypotheses, in the final checked
theory. It uses preservation of membership in the theorem database.

The C++ interpretation of the goals file, the association of type names
with operator numbers, the choice of pins and the mapping of reported
positions to requests are caller responsibilities. The checks of shared
unpinned definitions, labels and `--expect` also run in the launcher.
Any type-variable renaming used to prove a requested goal appears as a
`T` inference that the machine checks.

For each required declaration the [launcher](src/goals.hpp) can match
generated type names (`?` followed by digits) bijectively and encode
the goals file's equation in the proof's spelling. This comparison is
outside the proof. The image still checks each supplied equation exactly.
For an axiom-only symbol defined in the goals file but omitted by a
pruned proof, the [caller](src/typed_launch.c) checks absence from the
declaration list passed to the image. This guard applies even with zero
requests. A zero-request specification leaves axiom symbols it does
not define unconstrained unless another required pin depends on them.

The HOL Light result about intermediate claims refers to the actual
parsed bytes. The two host HOL identities about pairing and abstraction
explain the closing construction. There is no proof of the C++
transformation.

### Library instances

[HT_PRIME_MACHINE and HT_JORDAN_MACHINE](proof/typed_assembly.ml)
are applications of HT_TASK_MACHINE. The [statement definitions](proof/typed_libraries.ml)
and decoding proofs use direct HOL syntax for ONE_OR_PRIME and
JORDAN_SCHOENFLIES_S2. Both select the same three axioms as FLT
and an empty requirement list. The derived theorem therefore concerns
the definitions actually checked in each trace. In particular, changing
the interpretation of `prime` or `sphere` by supplying a different
legal definition could change the mathematical meaning. These tasks
cannot serve as a check of the conventional meaning without additional
declaration requirements.

For Jordan, `HT_JORDAN_TOKENS` computes the expected vector in
literal chunks joined by list append. The replay compares their 20,594
words with [the token file](tests/multi.tokens). The build separately
checks [the launcher generator](scripts/multi-goal.py) against those
words. For prime, `HT_TYPED_TARGETS` covers the corresponding row of
[the original tokens](tests/typed.tokens). `CPU=17 make test-library-entry`
compared the loaded data and code at the first instruction. It checked
32 disjoint ranges per file, 94 manifest entries on prime and 889 on
multi. Both executables contained the wide 25,981-byte section.

[HT_START_PRIME_MACHINE and HT_START_JORDAN_MACHINE](proof/startup_machine.ml)
apply the same derivation results from the linked startup. Both
passed a [clean replay](RESULTS.md#linked-startup-trial) at `7dbcb77`, including the closure audit. `make typed-library`
builds a single launcher with both target vectors. It checks that its
entire `.ht_start` matches `typed-start`. The image is independent of
the choice of task. `CPU=17 make test-library-start` checks both
entries with the initialization destinations poisoned. Both tests checked 33 disjoint ranges. They found 94 manifest entries
on prime and 889 on multi.
`CPU=17 make bench-library` alternates the new launcher with unmodified
C without page advice in either program. See [measurements](RESULTS.md#two-library-tasks-with-the-linked-starter).
