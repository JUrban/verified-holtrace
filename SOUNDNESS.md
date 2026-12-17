# What a successful check establishes

## Machine boundary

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

The metatheory is HOL Light with its standard ETA_AX, SELECT_AX and INFINITY_AX. The proof driver runs check_axioms() and checks for open hypotheses on exported results. `make audit` also scans the project proof sources for admissions and unsafe shortcuts. The kernel, definitions and inference primitive implementation, OCaml runtime, processor model and its correspondence to hardware remain trusted. This result gives no consistency proof for HOL Light with all its own axioms. A semantic argument for infinite individuals and conservative extensions is outstanding.

## Outside the theorem

[src/launch.c](src/launch.c) is unverified. It must snapshot every byte through EOF, provide the exact length and table, enter at state 2, and report success only on a return of exactly 1. Its growth policy rejects streams reaching 8 GiB. Handled allocation failures, failed reads and output errors exit 111. Callers must inspect the exit status, since a write failure can leave partial output. The theorem covers the machine return channel. It does not cover libc, the OS, dynamic loader, process termination, output text, decompression or memory exhaustion in the launcher. No external logical operations occur inside the verified subroutine.

The native C benchmark, FLT tracer, segmented replay, pruner and linker scripts are separate experiments. No precomputed theorem, segment import, trace hash or external checker verdict is a premise of the slice theorem. The current program rejects the FLT inputs. Full coverage, machine-level memory management and success reporting for a general checker are open.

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

HT_FETCH_CONTRACT allows any relation R representing logical entries by words. Given the pointwise representation invariant, RAX represents the specified logical entry under R and RDX gives the exact remaining length. RDX is all ones precisely on failure. This permits many representations for one object. Establishing and maintaining an adequate relation for the eventual DAG, and handling equality and interning, remain separate obligations. The routines are building blocks for the general checker. The fixed executable does not call them.

## Named definitions at reference level

[HT_NAMED_SEMANTIC](proof/semantic.ml) starts from `ht_named_goal bs defs p`. The user supplies an exact list of definitions and a syntactic goal. The list includes both the tagged and the unfolded right hand sides. Success requires this exact context, final conclusion and empty hypotheses. It implies a well-formed named context and a pure HOL term q with `ht_erase (ht_flatten_ctx defs) p = SOME q`, `[] |- q` and `[] |= q`. For general sequents HT_NAMED_SOUND gives derivability after unfolding the hypotheses and conclusion.

[HT_DEFINE](proof/context.ml) checks the left variable, name, freshness, free variables, type, and visibility of all type variables. HT_RHS_VISIBLE says that two substitutions agreeing on the declared type agree on each type variable in the body. HT_TYPE_INSTANCE proves type matching sound and complete. HT_ERASE_TYPE proves preservation of well-typing and type. HT_NAMED_STABLE proves that in the final environment each earlier definition still unfolds to its recorded body. The names of exported theorems do not determine the target.

The semantics here gives meaning by transparent unfolding in pure HOL. The proofs do not establish completeness for HOL Light, equality with upstream syntax on every input, support for type definitions, or any result for newly postulated axioms. The named checker is a HOL reference function and has no general machine-code refinement yet.
