# Library targets and context extensions

This file follows the development from early library prefixes through subset types and model construction. For the current executable see [instruction coverage](DESIGN.md#file-semantics) and the [complete call proof](SOUNDNESS.md#composition-of-the-typed-driver).

## First named target

After `make reference`, `make core` copies the first 9,465 lines of
`prime.50` unchanged through `/!MONO_EXISTS`. [The extractor](scripts/core.py)
pins the bytes and checks the counts and C result. With the HOL Light
dependencies installed, `make replay` checks theorem 2723 (zero-based),
the named export, HOL Light's MONO_EXISTS and this separately written goal
for exact agreement, with no hypotheses.

```
(!x:A. P x ==> Q x) ==> ((?x. P x) ==> (?x. Q x))
```

Here P and Q have type A → bool. The term has free variables as is customary
for a HOL theorem. The checker must require empty hypotheses, while retaining
the exact identities of these free variables.

| Input | Bytes | Claims | S | T | Definitions | Names |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| prime through MONO_EXISTS | 59,336 | 2,724 | 980 | 14 | 9 | 17 |
| prime through EXCLUDED_MIDDLE | 80,125 | 3,666 | 1,229 | 21 | 9 | 21 |
| prime through PAIR_EXISTS_THM | 243,033 | 9,963 | 2,610 | 89 | 12 | 30 |
| Fermat first cut through EXISTS_UNIQUE | 188,709 | 9,379 | 2,843 | 22 | 10 | 0 |
| Fermat first cut before first X | 194,232 | 9,640 | 2,919 | 25 | 10 | 0 |

With the first Fermat segment available, `make core-fermat` extracts and
C-checks both Fermat rows. No name records occur in that interval.
All six adapters share the exact checker section. After `make reference`
run `make test-core` for all three prime prefixes. With segment 1 available, run
`make test-prex` for both Fermat cuts and `make replay-prex` for
[independent HOL Light replay](scripts/replay.sh).

The substantive target is [HT_EXISTS_UNIQUE_SEMANTIC](proof/exists_unique.ml)
in `build/exists-unique`. The unmodified prefix ends at line 30,425.
The independent statement is the usual characterization of unique
existence, for arbitrary P of type A → bool.

```
|- !P:A->bool. (?!x. P x) <=> (?x. P x /\ !y. P y ==> (y = x))
```

The check compares slot 9,378 (zero-based) against that exact term with
no hypotheses. The host theorem EXISTS_UNIQUE identifies the intended
statement. Its proof supplies no premise for the machine theorem.
The same ten definitions apply to both cuts. Each executable rejects
the other's input. Tests also replace a later name with T and insert
a second declaration of T.

The longer cut ends immediately before the first X at line 31,325.
It preserves the boundary test, including rejection when the first
axiom record is appended. Reaching the first A (line 51,785) requires
two X steps.

[HT_PREX_MACHINE](proof/prex.ml) uses the same nine definitions plus
HOL Light's `_FALSITY_ = F`. Replay identifies the last claim at slot
9,639 as `|- (!p:bool. p ==> p) <=> (!p:bool. p ==> p)`. Nine term or
type declarations follow the last claim. The machine comparison checks
the last statement independently of these trailing declarations. This
reflexive goal exercises the full scan without showing that every checked
claim was necessary for the conclusion.

### Eta and choice

`build/excluded-middle` and `build/pair-exists` check the unchanged
prime prefixes ending at the two [independent goals](proof/classical_goal.ml).

```
|- !t. t \/ ~t
|- ?x. ?(a:A) (b:B). x = mk_pair a b
```

The second prefix ends at line 38,771. The first A is on line 38,800.
`make replay` checks eta and choice at theorem slots 3,118 and 3,193 and
the named results at 3,665 and 9,962 using independent HOL Light replay.
The first target retains the nine core equations. The second additionally
fixes the definition of mk_pair. The intervening COND and I descriptors
fix only the names. The checker validates both bodies and claims.

The [reference check](proof/axiom_stream.ml) pairs X with an immediately
following t that has the same payload. It requires a single well-typed
Boolean conclusion, empty hypotheses, no pending inference and an allowed
statement. The [machine path](proof/axiom_handler.ml) accepts the encoding
`X!\nt!\n`, with ! denoting the latest term. It consumes both records and
publishes one theorem. Other valid encodings can be rejected. Labels have
no authority to introduce axioms. A [regression](tests/classical.py)
constructs the exact target in the latest slot and requests it as an
axiom in place of its final inference. The C checker accepts that trace
under its general X policy. The two-statement policy rejects it.

[HT_AX_MACHINE](proof/outer_machine.ml) derives a reference result and
`ht_from` derivation in the actual declaration history for any well-typed
policy given by three statement vectors. It assumes no external validator.
[HT_FOUNDATION_MACHINE](proof/classical_machine.ml) additionally requires
a well-formed retained history and a proof that every enabled statement
is foundational there. It derives the result under the foundational
policy in the final history. HT_MIDDLE_MACHINE and HT_PAIR_MACHINE
discharge those requirements for the exact target and policy vectors.
Their conclusions are syntactic. The [axiom-free case](proof/flex_semantic.ml)
uses HT_AX_EMPTY and HT_FROM_EMPTY to recover the prior semantic results.

### Independent statement and definitions

[core_history.ml](proof/core_history.ml) translates the nine definition
equations in HOL Light's bool.ml, starting with T_DEF and ending with
EXISTS_UNIQUE_DEF, and a separately written goal checked against
MONO_EXISTS. This translation reads no trace. HT_CORE_HISTORY proves
freshness, well-typedness, scope, closure and type variable inclusion in
the object calculus. HT_CORE_GOAL proves that the target is well typed,
Boolean and in scope. This does not assume a proof of the target.

HT_CORE_TARGET evaluates the expected token vectors. The machine proof
build compares them with [mono.tokens](tests/mono.tokens). Its first row
encodes the goal. Each subsequent triple holds the name bytes and the
two complete equations with a variable and a constant on the left,
respectively. [pins.py](scripts/pins.py) converts these rows into the
C adapter's read-only data. The adapter and memory setup remain external.

For fully pinned inputs the [extension gate](src/opaquegate.S) consumes the next pin only when C
matches both the name and the exact equation. Its symbol table maps the
interned name suffix to the original equation slot. A use checks the name
again and calls the [type scheme matcher](proof/scheme_return.ml).
A definition claim must contain one conclusion matching the second equation.
A new inference can supersede an omitted claim. EOF requires a consumed
history, no pending proof and the exact target with no hypotheses. The
target is the last statement. The final export label can be absent.
The machine comparison of the definition equations requires exact names
even for binders, which can reject alpha-equivalent presentations.

`build/mono` checks a fixed history supplied by the adapter. The program
does not accept arbitrary new definitions, type definitions, axioms or
imported results.

### Extension code proofs

The following are local contracts on parts of the [extension](src/opaquegate.S).
The caller has to establish the corresponding memory and graph invariants.
Offsets count from the start of the 3,578-byte extension, which follows a 114-byte manifest check and the 15,185-byte supplied-goal checker.

| Entry | What successful execution establishes |
| --- | --- |
| 0 | [Dispatch](proof/outer_select.ml) distinguishes EOF and new records, saves the tag and updates the pending-definition flag. |
| 5 | The [post-checks](proof/opaque_post_state.ml) enforce user-variable restrictions on f, F and S when importing an ordinary step. |
| 82 | [EOF](proof/outer_finish.ml) requires every descriptor consumed and no pending definition, then hands off to the typed goal comparator. |
| 115 | The [user-variable path](proof/outer_var.ml) enters the qualified wrapper with the variable prefix and appends the checked term on success. |
| 126 | [Constants](proof/outer_defined.ml) use the ordinary equality and choice checks or the qualified name and instance checks. |
| 218 | [Resolution](proof/opaque_lookup.ml) finds a declaration with the right name and a type scheme that specializes to the requested type. The [index invariant](proof/opaque_table.ml) allows misses. |
| 422 | [Definition](proof/opaque_origin.ml) compares the name and introduction equation, installs the slot and takes the corresponding reference step. |
| 445 | The [suffix loop](proof/opaque_name.ml) matches the complete name following the slot reference. |
| 554 | The [index write](proof/opaque_insert.ml) records the slot and advances the declaration cursor. Installation preserves the index invariant given the checked equation and freshness. |
| 607 | [Pending definition claim](proof/opaque_theorem.ml) checks the expected theorem and publishes its slot. |
| 626 | The [claim decoder](proof/opaque_decode.ml) accepts exactly one reference. The same file relates checked slots to the C and t steps of the reference checker. |
| 655 | [Publication](proof/opaque_publish.ml) checks both capacities and appends a hypothesis-free theorem to the archive. This step assumes that the caller supplied the correct term slot. |
| 740 | The [equation comparison](proof/opaque_match.ml) checks every token using the exact goal comparator and preserves the driver registers. |
| 2497 | The [mixed comparison](proof/flex_match.ml) selects a pinned equation or checks an auxiliary body. |
| 2752 | The [equation decoder](proof/defhead_equation.ml) checks typed equality and identifies the body. |
| 2983 | The [body check](proof/seal_return.ml) establishes closure and type variable coverage. |
| 3400 | The [axiom handler](proof/axiom_handler.ml) checks the opcode, paired claim and typed statement against the three supplied patterns. |

[HT_FLEX_MACHINE](proof/outer_machine.ml) covers the whole call.
[HT_FLEX_PASS](proof/flex_entry.ml) transfers memory and register facts
from the manifest to the body. HT_OUTER_MACHINE and HT_MONO_MACHINE
specialize this theorem to fully pinned histories. The [guard](proof/outer_guard.ml) rejects an
outstanding inference or an exhausted descriptor list. The [C path](proof/outer_install.ml)
and [definition claim](proof/outer_claim.ml) establish their local contracts
from the driver invariant. They [restore the invariant](proof/outer_publish.ml)
on success. This discharges the last two premises of
[HT_OUTER_DECLARATIONS](proof/outer_declarations.ml).

For any supplied well-formed history and exact goal, a return of one implies
that `ht_opaque_check` on the original input bytes yields that history,
no hypotheses and that goal. It also implies `ht_proves` in the same history.
The MONO_EXISTS specialization discharges the history check in HOL Light.
The [audit](scripts/prove.sh) checks closure, axioms and equality of all
18,877 bytes in the linked checker section. The caller must provide
`ht_outer_layout` at pc + 114, `ht_flex_entry` at pc and the matching descriptor and goal
encodings. Reading the file, allocating and initializing memory and
reporting the result remain outside the verified call.

## Target judgment

The primary result is **syntactic derivability** relative to an
explicit ordered context. A successful call must identify a well-formed
extension history and derive the independent target with empty hypotheses
in that history. Each step may use only earlier declarations and proved
sequents. [Weakening](proof/opaque_rules.ml) preserves previously published
sequents under fresh extensions. A name resolves to a checked
slot. The final statement, the transitive definitions of all symbols
in it and the permitted axioms must match the independent specification.
An input which also supplies a goal only proves the theorem for that
particular goal. A fixed benchmark needs its own pinned specification.

## Constant definitions

1. Start with the primitive types, equality and choice. Keep user
   variables and constants in disjoint namespaces even if their printed
   names agree. Abstraction and S may bind or replace only user variables.
2. For C check the fresh left variable, the equation type, closure of the
   right side in the old context and inclusion of its type variables in
   the declared type. Install the symbol before reading further declarations.
   Publish the definition theorem only after checking its claim. The
   optional omitted claim creates no theorem slot.
3. At each use check that the entire requested type is an instance of the
   declared scheme, including repeated type parameters. T also acts on
   the instance type of a constant. It must preserve its symbol.
4. Keep opaque symbols and definition DAGs during replay. Expansion
   is a mathematical interpretation in the soundness proof. It need
   never be materialized by the checker.

## Implemented constant rules

The [streaming definition checker](proof/opaque_stream.ml) returns the
complete ordered history, hypotheses and conclusion. History entries
are pairs of a name and a typed right-hand side, newest first. The
[soundness theorem](proof/opaque_stream.ml) is syntactic. If the result
is `SOME(env,h,p)`, then `ht_history env` and `ht_proves env h p` hold
and every term in the sequent has type bool. With an empty history
`HT_OPAQUE_PURE` recovers the pure calculus. A client must identify the
expected theorem and the definitions that give the statement its meaning.

* [Scope and type schemes](proof/opaque.ml) restrict constant uses to
  instances of earlier declarations. Instantiating a symbol with scheme
  `A -> A` at `bool -> ind` fails.
* [The calculus](proof/opaque_rules.ml) admits a definition equation
  from a checked history entry. Ordinary steps use the same ten rules
  and alpha-aware sequent comparison as before. The F and S operands
  are restricted to user variables. A fresh extension preserves
  derivability, including for previously archived theorems.
* [The reader](proof/opaque_step.ml) can supersede an unclaimed C with
  a new inference. A following t publishes the definition equation
  only if it matches the newest entry. The checker rejects an unfinished
  pending record at EOF.
* [HOL evaluations](proof/opaque_examples.ml) cover truth, conjunction,
  an omitted claim, substitutions, hypothesis order and malformed inputs.
  In omitted.50 the variable T and constant T have the same type.
  Substituting for the former passes. Substituting for the latter fails.

The [ordinary-step lemma](proof/opaque_bridge.ml) states the extra checks
needed when reusing the pure handler. It covers successful steps and
requires explicit guards for binders, S and F. The [namespace
routine](proof/qualify.ml) interns a leading byte for a nonempty symbol,
with 118 for variables and 99 for constants. The [qualified wrapper](proof/qualify_layout.ml)
and [type instance proof](proof/scheme_return.ml) handle the two
namespaces and repeated type parameters.

## Conservativity and target dependencies

[HT_CONSERVATIVE](proof/expansion_sound.ml) proves that a checked
hypothesis-free derivation in any constant history expands to a derivation
in Model's pure calculus. HOL_IS_SOUND then gives Model validity.
[HT_OUTER_SEMANTIC](proof/outer_semantic.ml) transfers both results to
a successful machine return, with HT_MONO_SEMANTIC and HT_PREX_SEMANTIC
for the two launchers.

* [Interpretation](proof/expansion_history.ml) constructs each closed body
  using earlier definitions. [Type variables](proof/expansion_types.ml) in
  a body are determined by the instance of its declared scheme.
* [Type instantiation](proof/expansion.ml) and [term substitution](proof/expansion_subst.ml)
  commute with expansion modulo alpha. A definition equation expands to
  reflexivity modulo alpha.
* Two distinct constants may have identical bodies. The [dependency proof](proof/expansion_deps.ml)
  permits the expanded derivation to use fewer hypotheses. This handles
  deletion of assumptions that become equal after expansion. The
  [ten rule proofs](proof/expansion_rules.ml) use Model's own inference rules.

[HT_SLICE_CHECK](proof/expansion_slice.ml) permits an independent, smaller
history if it is well formed, the goal is in scope there, and every entry
also occurs in the checked history with the same typed body. Extra fresh
definitions may be interleaved. The two expanded goals are literally equal.
For [MONO_EXISTS](proof/outer_basis.ml), T, conjunction, implication,
universal quantification and existence suffice. The specialized theorem
HT_MONO_BASIS_MACHINE identifies the pure goal using only those five.
This specialization uses all nine descriptors from `build/mono`.
The [five-equation specialization](proof/flex_semantic.ml) also accepts
fresh auxiliaries whose bodies are absent from its descriptors.

## Checking a definition body

[HT_SEAL_SUBROUTINE](proof/seal_return.ml) covers the exact 417 bytes
of [ht_seal](src/seal.S) from entry through return. The caller supplies
an immutable typed graph and 48 KiB of disjoint scratch below the return
address. RDX, RDI and RSI point to names, types and terms. R8 denotes the
candidate body and RCX must denote its actual type. The routine returns
zero on failure. One implies both

* every occurrence of a free user variable is excluded, and
* every type variable in the body occurs in the type of the body.

The [logical work list](proof/seal_logic.ml) visits the result type first.
The upper stack holds its type variables, including repetitions. The
lower stack holds work to do. Each abstraction pushes a marker below its
body and its binder. Searching the remaining markers tests membership
in the current scope by exact variable ID. The [lookup proof](proof/seal_checks.ml)
uses injectivity of the graph encodings. Each stack holds 3,072 entries.
The [loop proof](proof/seal_visit.ml) works for any visit limit. This
routine permits 16,777,216 visits. Exhaustion can reject a valid input.

Run `make test` for the [differential and limit tests](tests/seal.py)
and `make prove-outer` for the proof and ELF byte check.

### Auxiliary declarations

The MONO_EXISTS target `build/basis` uses the same checker as `build/mono`. Its
[adapter](src/flex_hints.h) fixes only the first five definitions
and proposes the remaining names from the input, with both equation
lengths set to zero. It allows up to 8,192 descriptors in total.
[The manifest guard](proof/manifest_return.ml) checks all names for
duplicates, empty names and reserved primitives in 114 bytes. Each C
record must match the next name exactly, and EOF requires exhaustion.
[HT_MANIFEST_FRESH](proof/manifest_fresh.ml) derives freshness from the
checked list and the consumed prefix. This avoids inferring freshness
from a zero in the [symbol table](proof/opaque_table.ml), whose invariant
only explains nonzero entries.

[HT_DEFEQ](proof/defhead_equation.ml) covers 231 bytes decoding a typed
equation. It checks the namespace and name on the left and identifies
the right operand and its type. The [new paths](src/flex.S) use this
on C before the body test and on t before reopening the original
declaration. They compare both the suffix ID and the right operand ID.
The checks require exact terms, so an alpha-renamed claim can fail.
Run `make test-core` for [integration tests](tests/basis.py), including
an extra definition with the same name as a dependency and another
whose name hashes to the same bucket.

[HT_FLEX_MACHINE](proof/outer_machine.ml) quantifies over a plan of
arbitrarily interleaved exact and name-only rows. On success it gives
an actual history matching the plan, the reference checker's complete
result and a derivation of the exact goal. No premise requires the
suggested names to be fresh or gives the bodies of name-only rows.
[HT_FLEX_SEMANTIC](proof/flex_semantic.ml) requires the retained
equations to form a valid history covering the goal. The [slice
proof](proof/flex_slice.ml) removes all auxiliary bodies from the
expansion of the goal. HT_BASIS_SEMANTIC instantiates this theorem with
the five equations and any list of auxiliary names. The proof checks
the first 16 lines of the adapter fixture against HT_BASIS_TARGET.
The adapter can cause a false rejection through its proposed rows.
An accepted history must agree with the trace and the supplied patterns.

## Type definitions, axioms and semantics

### Type operators and proper types

The [extended syntax](proof/type_stamp.ml) leaves HOL Light's Model
datatypes intact. A type application has the internal form
`Fun Ind (Fun (ht_stamp k) (ht_tyargs xs))`. The index k identifies
the operator. The syntax reserves 0 for the individual type, 1 for
prod and 2 for num. The other constructors get fresh indices. Their
arities and names are checked in the [ordered signature](proof/type_context.ml).
The raw Ind leaf is reserved for the encoding. In particular,
`ht_tyapp 0 []` represents the object type ind.

This encoding uses Model as syntax. Its arrows do not prescribe a
set-theoretic interpretation of an abstract type. HT_TYAPP_INJ proves
exact identity of the index and arguments, HT_TYAPP_SUBST proves that
substitution acts componentwise and HT_LANGUAGE_APPLICATION rules out
applying a value of an abstract type as a function. HT_TYPE_OK_SCHEME
shows how to check type instances. Matching must exclude the raw Ind
leaf as a substitution for a polymorphic variable. HT_TYPE_SENTINEL_TEST
gives a counterexample to using the earlier matcher unmodified.

[HT_SCHEME_PROPER](proof/scheme_proper.ml) covers the guarded
300-byte x86 matcher. When both input types are well formed, every
successful match gives a proper type instance. HT_SCHEME_STORES
preserves the theorem store on success and failure. The [tests](tests/scheme.py)
include the marker and a genuine constructor application. The earlier
driver still maps `b0ind` to the raw leaf, so an otherwise valid
polymorphic use that binds a variable to this leaf can now fail.
Neither classical prefix uses it. The extended b path interns
the encoded individual type.

[HT_FULL_TYPE_PROPER](proof/type_slots.ml) proves that a successful
type read preserves the invariant `ALL (ht_type_ok (ht_arity ds)) tys`.
This covers variables and all constructors. HT_TYPE_SLOTS_STEP also
derives it after any successful record from a live reference state.

The machine representation separates **trace slots** from **internal
records**. The graph deliberately contains the raw marker and temporary
spines. [HT_MARKER_HIDDEN](proof/type_store.ml) proves that no live
slot can contain the marker ID, down to the physical word in the slot
array. HT_B_PROPER lifts the extended b subroutine to a reference
`ht_full_record` step, preserving the invariant and extending the
directory's graph relation. These results still require a valid entry
state. The x86 proof for the complete stream is open.

### Direct type syntax

[HT_ENCODE_BIJECTION](proof/type_translation.ml) gives each proper
encoded type a unique well-formed direct type. The four constructors
are `HBoolT`, `HVarT`, `HFunT` and `HAppT k args`. The last carries an
operator index and a list of types. Formation checks its arity against
the signature. Encoding preserves variable occurrences in order and
commutes with type substitution, including repeated bindings.

[HT_PLAIN_INSTANCE](proof/type_instance.ml) proves both directions
of the instance test for well-formed direct types. The reverse direction
decodes only substitutions for variables occurring in the pattern.
[HT_SCHEME_PLAIN](proof/scheme_plain.ml) gives the machine matcher a
postcondition expressed directly over these types.

[HT_ENCODE_TYPING](proof/term_translation.ml) gives both directions
of the typing judgment on terms with direct types. It includes a
reflection lemma for application. A well-typed argument can never have
the raw marker as its type, so an operator application cannot act as
an arrow. [HT_PLAIN_JUDGMENT](proof/plain_language.ml) recovers a
unique direct term, well-typed in the direct signature, for every
well-typed term in the encoded language of a valid signature.

[HT_PLAIN_ALPHA and HT_PLAIN_SUBSTITUTIONS](proof/plain_view.ml)
translate alpha comparison, term substitution and type instantiation
to locally nameless terms carrying direct types. Bound variables keep
their indices through substitution. The results agree with Model's
capture-avoiding operations modulo alpha, independently of its fresh
names.

[HT_XPROOF_DIRECT](proof/plain_derivation.ml) translates a derivation
to the [direct inference rules](proof/plain_rules.ml). Its conclusion
uses the set of translated hypotheses and the translated conclusion.
[HT_LIFT_STEP](proof/plain_subrules.ml) covers all ten inferences. Each
published premise has a well-formed representative in the signature.
The immediate result of an inference only needs a matching alpha class,
so fresh names introduced by Model need no special namespace assumption.
[HT_XPROOF_PLAIN](proof/plain_context.ml) discharges the `ht_grants`
premise with direct axiom statements, defining equations, and both
bijection laws. The independently defined direct signature maps
each declared name to a direct scheme and each type operator to its
arity. [HT_TRANSLATE_THEORY](proof/plain_theory.ml) proves the
translated history meets its own update rules for freshness, typing,
closure and type variables. Every subset introduction includes a
direct derivation of a witness in the earlier theory. Interpreting new
operators in a model is a separate obligation.

[HT_FLT_CHECK_PLAIN](proof/plain_fermat.ml) specializes the translation
to arbitrary bytes accepted by `ht_flt_check`. The direct specification
reflects the host FLT statement, three axioms and 26 pinned declarations
straight into `HAppT` syntax. Theorems `HT_PFLT_GOAL`, `HT_PFLT_AXIOMS`
and `HT_PFLT_PLAN` compare the entire translated specification with these
terms. The conclusion `ht_pflt_result` gives a checked direct history
containing the pinned entries, a closed Boolean goal and its derivation
with no hypotheses. This implication does not assert acceptance of the
large input. It applies to the functional reference.

### Machine type applications

The extended type path uses the existing 31-bit ID space and the same
intern table as ordinary function types. Its current local contracts are

* [HT_TYBUILD_KNOWN](proof/tybuild.ml) covers 110 bytes that intern a
  validated internal key without allocating a trace slot. Existing type
  and term IDs retain their meanings. The design keeps raw constructor
  markers out of the list of addressable types.
* [HT_TYARITY](proof/tyarity.ml) checks a digit-led unsigned count.
  HT_TYCOUNT relates the 348-byte routine's result to `ht_read_mag`
  with bounds from the scratch allocation and remaining input length.
  A short or negative index cannot serve as an arity.
* [HT_TYPARAM_MACHINE](proof/typaram.ml) covers the 372-byte loop that
  decodes the requested number of references against earlier type slots.
  Its output is a scratch array of canonical IDs in input order and a
  pointer and length for the remaining operator name. HT_TP_CONSTRUCTOR
  describes the array after prefixing it with the marker and stamp.
* [HT_TYREAD_MACHINE](proof/tyread.ml) links the arity and argument
  readers. On success the 767-byte routine returns the exact suffix
  pointer and length together with the argument IDs.
* [HT_TYLOOKUP_LOOP](proof/tylookup.ml) searches newest-first 32-byte
  rows containing a name slice, arity and stamp ID. Success in the
  61-byte routine identifies an entry with exactly those name bytes
  and arity. HT_TLU_FULL_TYPE uses the signature and the decoded
  operands to identify the resulting reference type. The entry
  precondition requires a faithful table of earlier operators.
* [HT_STAMP_MACHINE and HT_TYAPP_MACHINE](proof/tychain.ml) cover
  the same 156 bytes, including the 110-byte interner. Each iteration
  builds an arrow around the previous tail. Folding k copies of the
  Boolean type over Bool yields the operator stamp. Folding the marker,
  that stamp and the arguments yields the type application. This works
  for arbitrary arity within the list and address bounds. Exhaustion
  returns zero and the caller must stop.

[HT_TYRESOLVE_MACHINE](proof/tyresolve.ml) covers all 1,062 bytes of
the linked resolver from entry to return. For an introduced operator
or ind, supply the payload after b, a checked signature, a faithful
directory of operators and stamps, known slot IDs, the private marker
and disjoint scratch. Success returns a nonzero ID for the exact
`ht_full_type` result. The enlarged dictionary preserves earlier IDs
and the type and term slot lists. On zero the caller must stop.
The [directory footprint](proof/op_footprint.ml) includes the rows
and the name slices they reference. The call proof also shows that
writing the two prefix words preserves every argument ID.

[HT_TYEXTEND_MACHINE](proof/tyextend.ml) covers the 1,101-byte
resolver and slot writer together. The [writer](proof/tycommit.ml)
accepts a previously interned ID or a newly allocated one, and requires
a free slot in either case. A zero result skips publication even when
construction stopped partway through and the dictionary cannot be
used again. Success extends the type slots by exactly the resolved
type and preserves the term history.

[HT_BKEY](proof/bkey.ml) shows that the legacy decoder's keys other
than one and the failure sentinel agree with `ht_full_type` and can
be interned directly. One was the old key for ind. The new
[dispatch code](src/bfull.S) sends it through the operator directory
alongside all introduced types. [HT_BFULL_MACHINE](proof/bfull.ml)
proves both branches through publication in the 1,843-byte sequence.
Every nonzero result appends the type decoded by `ht_full_type` to the
type history and preserves prior IDs. This is a soundness guarantee.
For example the direct bool path requires the exact spelling `0bool`.
[HT_B_CONTRACT](proof/bcontract.ml) discharges the slot-map assumptions
from the declaration store. It checks the nested memory obligations
against a single caller layout and preserves the operator directory.
[Tests on the full type streams](RESULTS.md#type-ids-on-real-traces)
use this code with an unverified caller. Operator installation and
driver integration remain open.

### Declarations and witnesses

The [extended calculus](proof/type_rules.ml) separates the signature
from the theory. `ht_signature` checks the ordered declarations and
the side conditions on each definition. `ht_theory` additionally
requires a checked witness at each subset introduction. A must supply
a theorem without hypotheses of the form P w. P must be closed in the
old context. Its type variables determine the sorted, distinct list
of parameters. The new operator and both bijection names must be
fresh. Its two theorems are `abs (rep a) = a` and
`P r = (rep (abs r) = r)`. D selects a previous A entry. Each claim
must match the corresponding result. HT_SUBSET_BEFORE recovers the
earlier derivation for every such entry.

The 555-byte [x86 A routine](src/ahead.S) starts at the payload after
the opcode. [HT_AHEAD_MACHINE](proof/ahead_store.ml) covers reading a
type slot, a predicate slot and an earlier theorem slot against their
respective bounds. On success it identifies the remaining bytes and
proves that the theorem has no hypotheses and conclusion `Comb p w`
for the supplied predicate p. The call uses the [named frame](SOUNDNESS.md#named-regions)
to preserve both stores during parsing. HT_AH_SUBSET relates success
to the functional reader and inhabitation check given a valid database,
the decoded descriptor and the type equation `typeof p = Fun ty Bool`.
[Tests](tests/witness.py) exercise this boundary.

[HT_DESCRIPTOR_MACHINE](proof/descriptor.ml) covers a separate 108 bytes.
Given the suffix, the routine checks both outer delimiters, nonempty
fields, a minimum of three names and the output capacity. It records
a pointer and length per name. [HT_DS_DESCRIPTOR](proof/drows.ml) proves
that these slices account for the entire suffix and yield the reference
reader's names.

[HT_AREAD_MACHINE](proof/aread.ml) links the two operations in 692 bytes.
The theorem supplies the operand slots, the earlier closed sequent
and the exact descriptor rows for the remaining input. It allows
88 bytes below the stack pointer and a caller-supplied row buffer.

[HT_AINTRO_MACHINE](proof/aintro.ml) covers the 805-byte [combined routine](src/aintro.S).
It also checks that the predicate has type `Fun ty Bool` using the
canonical IDs in the term store. Its stack footprint grows to 96 bytes.
[HT_DS_ROWS_FOOTPRINT](proof/dframe.ml) preserves the decoded slices
across this final check. With a valid theorem database, a successful
return implies that `ht_full_subset` decodes the same entry and witness
index and that `ht_subset_test` and `ht_inhabited` both hold.

Two further calls check the predicate's free variables. For example,
in `\z:bool. (\x:A. z) c` with constant `c:A` the variable A is hidden
from the predicate type `bool -> bool`. [HT_ASEAL_MACHINE](proof/aseal.ml)
applies the existing 417-byte [closure walk](src/seal.S) to the predicate
and the abstract type carrying the declared parameters. Success means
that the predicate has no free user variables and that every type
variable inside it is declared. This includes unused binders.
[HT_MENTION_MACHINE](proof/mention.ml) proves the reverse check for
one supplied parameter. The [153-byte walk](src/mention.S) only succeeds
when its canonical type ID is reached while traversing a type.

[HT_ACOVER_MACHINE](proof/acover.ml) proves the complete 659-byte
[coverage check](src/acover.S). Its input is a canonical type ID for
`Tyvar v1 -> ... -> Tyvar vn -> Bool` and the predicate ID. It calls
the closure walk with that type, then checks each arrow's domain
against the predicate. Both traversals reuse the same 48 KiB, with
40 extra bytes for call and saved state. [Tests](tests/seal.py) include
40,000 comparisons of the combined routine with an independent traversal.

[HT_ORDERED_MACHINE](proof/ordered.ml) checks the parameter rows of the
descriptor in 73 bytes of [x86](src/ordered.S). The unsigned comparison
handles equal names and strict prefixes. The loop compares each pair
of neighbors. Transitivity yields the reference condition against
every later name.

[HT_TVFIND_MACHINE](proof/tvfind.ml) resolves a single parameter name
against the canonical type graph. The 92-byte [lookup](src/tvfind.S)
visits the oldest keys first, scans name suffixes only on type-variable
keys and reads no input slot hints. A nonzero result identifies
`Tyvar v` for exactly the requested name. [Tests](tests/parameters.py)
include IDs at the count limit and names with shared suffixes.

[HT_TVARGS_MACHINE](proof/tvargs_loop.ml) iterates this lookup over
the decoded rows. A successful call supplies the complete canonical ID
vector in wire order and the registers for HT_TYARGS_MACHINE. The
[frame proof](proof/tvargs_frame.ml) uses the descriptor and arena
footprints to preserve unread rows and already written IDs.

[HT_AVECTOR_MACHINE](proof/avector.ml) links the order check, lookup
and type builder in [412 bytes](src/avector.S). It takes the original
descriptor rows and live tables. On success the returned ID denotes
`Tyvar v1 -> ... -> Tyvar vn -> Bool`, with the names in strictly
increasing order. HT_VA_CONTRACT recovers the physical graph at entry
so the caller need only supply its known subset. The postcondition
preserves that subset and adds the result. A failed allocation can
leave a partially built type in memory, so the caller must reject.
[Tests](tests/parameters.py) compare the IDs, links and bucket heads
against a separate reconstruction, including partial exhaustion.

[HT_APCHECK_MACHINE](proof/apcheck.ml) proves the [slot lookup and
coverage check](src/apcheck.S) from this postcondition and a valid
predicate slot. The proof fixes the same physical graph across all
visits while the scratch stack changes.

[HT_APARAM_MACHINE](proof/aparam.ml) links the two calls in
[1,129 bytes](src/aparam.S). Starting from the decoded parameter rows
and a predicate slot, success establishes `ht_parameters vs p` and
`ht_closed_rhs p`. The proof returns the interned parameter type in R11
and restores both input slots. The stack extends 49,224 bytes below
the incoming return word. In addition the caller supplies one temporary
word per parameter. Tests vary the slot, infer hidden variables from
the predicate body and check missing and surplus names.

[HT_AJOIN_MACHINE](proof/ajoin.ml) covers the linked [1,965-byte
subroutine](src/ajoin.S) from an A payload to the witness, predicate
and exact parameter result. It preserves the proof archive and the
descriptor rows needed for the name checks. The caller supplies one
16-byte row and one 8-byte ID per available field, plus 49,232 bytes
of stack below the return word. [Tests](tests/witness.py) use the payload
and reconstructed graph of `box.50`, including an independently interned
extra variable and a mutation that removes a binder.

[HT_AJ_EXTEND](proof/ajoin_fact.ml) derives the extended `ht_theory`
from the old theory, the successful result's `ht_aj_fact` and the
remaining name and index freshness tests. The earlier theorem supplies
typing and language membership of the predicate.

[HT_OPINDEX_MACHINE](proof/opindex.ml) checks 128 bytes that reject
the empty name, bool, fun and ind, assign prod and num indices 1 and
2 in either order, and otherwise add two to the live operator count
including ind. HT_INDEXED_SUBSET preserves the bound and the two
reserved indices. [HT_OPFRESH_MACHINE](proof/opfresh.ml) checks a
56-byte scan of the existing operator table, rejecting duplicates
even at different arities. Its inner byte loop shares the proof for
application lookup, strengthened to prove that a mismatch really
means unequal strings.

[HT_AJ_INSTALL](proof/subset_names.ml) combines these results at the
reference level. The existing constant manifest must contain the two
names in order, abstraction then representation, interleaved with
ordinary definitions. This rules out aliases with earlier constants
and with one another. The theorem gives the extended theory and exact
record transition. [HT_APINS_DESCRIPTOR](proof/apins.ml) proves the
70-byte x86 comparison checks both entries against the decoded
descriptor and rejects a short manifest. [Tests](tests/apins.py)
include swapped rows and byte differences after a long common prefix.

[HT_ANAMES_MACHINE](proof/anames.ml) links the three name and index
checks in a 328-byte [subroutine](src/anames.S). It reads the live
directory and pin cursor from the context and writes one stack word.
HT_NM_INSTALL derives the reference transition from the two successful
subroutine results, the earlier history and manifest invariants, and a
replaceable pending request. It also recovers the exact residual pin
list after the two names. The [linked tests](tests/anames.py) cover
the first four type names in the single-file trace and preservation of
the parameter ID.

[HT_ACHECK_RECORD](proof/acheck.ml) covers the entire 2,304-byte
[guard](src/acheck.S), including the call from the payload checker
to the name guard. It takes the A payload without the opcode and line
feed. The caller provides a live theory, indexed directory, validated
constant manifest prefix, replaceable request and the memory layout
including 49,240 stack bytes below the return word. A nonzero return
gives the new operator index, the extended theory and the exact
`ht_full_record` transition for opcode 65. It preserves the theorem
store and both cursors. The stronger [frame rule](proof/decl_footprint.ml)
carries all previously known IDs, including directory stamps, through
the parameter-type allocation. [Linked tests](tests/witness.py) cover
the box declaration and mutations that reach the name checks.
The transition describes what the installer must write. The classical
driver still rejects A.

[HT_TYSTAMP_MACHINE](proof/tystamp.ml) constructs the new operator's
stamp from its index and the live Bool ID. Each iteration calls
[HT_TYFUN_MACHINE](proof/tyfun.ml) to intern one arrow without taking
a wire slot. The 152-byte routine accepts any existing Bool ID. It
needs no array of repeated arguments. The [tests](tests/tybuild.py)
compare against the general fold, including collisions, saturation
and an index of 2^64 − 1 with no free records.

[HT_ASCHEME_MACHINE](proof/ascheme.ml) checks the 196 bytes that
build `Fun stamp params`, the application `Fun Ind (Fun stamp params)`
and the two opposite arrows between the application and the
representation type. The routine preserves the live predicate slot,
arity, input descriptor and earlier IDs. Tests force each of the four
calls in turn to run out of capacity. The operator and constant
directories are still unchanged at this stage.

[HT_ATYPES_MACHINE](proof/atypes.ml) covers the [406-byte
composition](src/atypes.S) including the lookups on both sides
of the stamp call. It recovers the Bool ID from the last row of
the live operator directory, which the proof identifies with ind.
It reads the representation ID from the wire type table and uses
the private Ind marker only to build the new type. The [box test](tests/witness.py)
passes the guard's output registers directly into this routine,
checks all seven new keys, and repeats with a full dictionary.
It checks that no wire slot or manifest cursor moves.

[HT_AINSERT_MACHINE](proof/ainsert.ml) covers the 168-byte
[publication routine](src/ainsert.S) on its own. Given the descriptor,
validated predicate slot, previous tables and the four type IDs,
it checks directory capacity before writing. Success prepends one
32-byte operator row, one [64-byte companion](proof/bijection_store.ml)
for the two functions, consumes two manifest entries and sets the
pending request to 2. The capacity includes the initial ind row, which
has no companion. Each companion holds input slices for the two names,
the two scheme IDs, the new type ID and a stable physical predicate
slot. HT_BIJ_EL gives indexed access in D order even after later
constant declarations. HT_BIJ_SCHEMES places both types in the
symbol list. The frame covers both rows and their name slices even
when the scratch descriptor is overwritten.

[HT_AINSTALL_MACHINE](proof/ainstall.ml) combines these stages
for the exact [2,899-byte routine](src/ainstall.S), from entry to
return. Its input is the payload of an A line. The caller must supply
the current live tables, a checked earlier archive, a replaceable
request, a valid indexed theory, a manifest satisfying `ht_names_ready`
and the memory layout. A successful return entails both the exact
[reference transition](proof/ainstall_finish.ml) and the [updated
stores](proof/ainstall_write.ml). All earlier type and term IDs and the
theorem archive survive. The new request is for the first bijection.
Rejection may consume type dictionary space, so the caller should
stop the stream on a zero result.

The [fixture](tests/witness.py) calls this routine, clears scratch,
then uses the actual b scanner to resolve `1$box` to the installed ID.
It checks malformed input, a full directory and failure on each of
the seven allocations.

[HT_BIJLOOKUP_MACHINE](proof/bijlookup.ml) checks the 55 bytes that
search the companion rows. The [396-byte caller](src/bijuse.S)
skips the initial ind entry in the count and tail-calls the type
matcher on a hit. [HT_BIJUSE_MACHINE](proof/bijuse.ml) assumes a
proper requested type, the live companion table and a valid signature.
Success gives the exact raw name and a valid instance of a declared
scheme in that signature. The proof uses HT_SIGNATURE_SCHEMES from
the direct language development. Only the matcher's 48 KiB of stack
scratch may change in memory. The fixture checks both directions of
`box` at the original scheme and at `bool`, repeated-variable
disagreement, the reserved marker and an empty directory.

[HT_BIJLAW_MACHINE](proof/bijlaw.ml) takes the packed root of an
equation and checks `f (g x) = x` in [415 bytes](src/bijlaw.S).
This covers the whole A equation and the inner D equation given
the two selected rows and a one-byte variable name. It uses
[HT_BIJAPP_MACHINE](proof/bijapp.ml) twice for full name comparison
and checks both type IDs against the original schemes. The exact
variable type follows from well-typedness of the decoded equality.
A nonzero argument ID must match the right operand. D needs this
check because the same variable also occurs under the predicate.
[Tests](tests/bijections.py) exercise both directions and include
wrong types, encodings, namespaces, long shared suffixes and
substitution of selection for equality.

[HT_BIJCLAIM_MACHINE](proof/bijclaim.ml) verifies the enclosing
[651-byte routine](src/bijclaim.S) for either direction. Given a term
slot and an installed companion for a declaration in the history,
success implies exact equality to that declaration's A or D fact and
the reference `ht_full_claim` judgment with empty hypotheses. The
two literal variable names are bytes of the verified text. In the D
direction the code decodes the outer equality, fetches the saved
predicate slot and checks the application head and argument ID. An
alias slot containing the same predicate is safe. The 40-byte stack
frame is disjoint from the [live graph](proof/decl_footprint.ml) and
the companion's inputs.

[HT_DREAD_MACHINE](proof/dread.ml) verifies the [339-byte D
decoder](src/dread.S). It subtracts one from the operator count for
the initial ind row and requires the complete payload to be a valid
reference. Zero and one in `HT_FRESH` keep their ordinary and C
meanings. A installs two, for the first law of the newest declaration.
D installs three plus the newest-first distance, for the second law
of a selected subset. Constant entries do not count. A successful D
transition gives exactly the pending request of `ht_full_record`.

[HT_BIJSELECT_MACHINE](proof/bijselect.ml) recovers the right companion
and direction from the pending request. Given a singleton term slot,
[HT_BIJPUBLISH_MACHINE](proof/bijpublish.ml) proves that success of
the [793-byte call](src/bijpublish.S) implies the reference claim
with empty hypotheses, extends the physical archive by that theorem
and clears the pending value. It uses the same [85-byte publisher](src/fact.inc)
as constant definitions. [Tests](tests/bijections.py) exercise all
34 by 34 combinations of requested and matching row plus capacity
failures.

[HT_BIJTHEOREM_MACHINE](proof/bijtheorem.ml) covers the entire
[1,130-byte claim handler](src/bijtheorem.S) from the native payload
through return. It decodes the term reference and requires an empty
suffix after the reference. Numeric indices may consume one separating
space. Extra hypotheses fail. Given the pending state and live tables,
success implies exactly the corresponding `ht_full_record` transition,
including the change to HIdle and the archived theorem. Stream dispatch
and preservation across intervening records remain open.

The [independent FLT specification](proof/fermat_goal.ml) writes out
the expected conclusion, three axioms and two type predicates and
reflects 24 defining equations from HOL Light. These are the 22 under
the statement and ONE_ONE and ONTO. It reads no input trace or linker
output. HT_FLT_SIGNATURE establishes formation of this signature.
It does not assert existence of a witness or a proof of FLT.
[HT_FLT_SLICE](proof/fermat_slice.ml) allows auxiliary definitions.
Retaining each entry fixes the entire declaration, including a type's
predicate and bijection names. Neither a name collision nor a repeated
type index can reinterpret it.

The [single-file reference](proof/full_stream.ml) reads native records
from the empty context. A successful [FLT check](proof/full_fermat.ml)
entails syntactic derivability with empty hypotheses in an actual
theory retaining the independent specification. Every type definition
needs its own checked witness, including types outside the goal.
This result concerns the HOL function. The subsequent
[typed machine proof](SOUNDNESS.md#composition-of-the-typed-driver)
covers both A and D, including both bijection claims.

`make semantic` [evaluates](proof/full_examples.ml) the 260 bytes of
[box.50](tests/box.50). This introduces a polymorphic type from the
predicate of equality to the identity function. Reflexivity supplies
the witness. HT_BOX_RESULT checks the exact new declaration and the
second bijection theorem without postulates. Twelve rejection tests
change witness and parameter references, freshness, arity, the D
index, the final result and related syntax. The same checker also
evaluates the pure ten-rule and truth fixtures.

### Model extension

The model construction follows Kumar, Arthan, Myreen and Owens,
[HOL with definitions](https://doi.org/10.1007/978-3-319-08970-6_20)
and [Self-Formalisation of Higher-Order Logic](https://doi.org/10.1007/s10817-015-9357-x).
The [HOL4 theory](https://github.com/CakeML/cakeml/blob/7babc3d091ea644e651f0b3835c7a2d336ac306c/candle/standard/semantics/holExtensionScript.sml#L389-L398)
handles a type definition using a closed predicate, an earlier
inhabitation proof and freshness. A constructor takes interpretations
of its parameters to the subset satisfying the predicate. The semantic
obligation is to extend each old model while preserving all old
interpretations. This complements the syntactic slice theorem.

That [extension theorem](https://github.com/CakeML/cakeml/blob/7babc3d091ea644e651f0b3835c7a2d336ac306c/candle/standard/semantics/holExtensionScript.sml#L812-L836)
excludes arbitrary additional axioms. The [infinity model](https://github.com/CakeML/cakeml/blob/7babc3d091ea644e651f0b3835c7a2d336ac306c/candle/standard/semantics/holAxiomsScript.sml#L689-L711)
requires a set theory containing an infinite set. No HOL4 theorem is used as a premise.

The HOL Light proof in [interpret_history.ml](proof/interpret_history.ml)
constructs models relative to an explicit [universe](proof/universe.ml).
Each [sort](proof/sorts.ml) retains its constructor and arguments even
when two types have identical domains. [HT_MEAN_DEPENDENCE](proof/mean.ml)
shows that a term depends only on the operators and symbols of its
signature and the assignments to its own type variables. This lets a
polymorphic definition assign one value to each instance, independently
of how the instance was obtained. A subset operator uses the earlier
witness derivation to obtain an inhabited domain for every argument
tuple that can occur. The [update proof](proof/interpret_entry.ml)
installs the operator and its two conversions together.

* HT_REALIZES_UPDATE preserves all old symbol and operator assignments
  when adding a checked definition to a model in this construction.
* HT_AXIOM_FREE_MODEL gives an inhabited model for every checked
  axiom-free history, assuming ht_universe_ok.
* HT_INHABITED_MODEL also allows axioms, provided they are true whenever
  expressible in each prefix's interpretation. This condition matters
  when checking an earlier witness for a type definition.

[HT_PFLT_PREFIX_AXIOMS](proof/fermat_existence.ml) discharges the
last premise for FLT. [HT_PPREFIX](proof/prior.ml) shows that a name
already introduced in an earlier context has its final pinned declaration
when the plan requires one. The proof follows the dependencies of each
axiom as soon as the statement is expressible. For instance, at that
point infinity requires the pinned meanings of `ONE_ONE` and `ONTO`.
The [evaluation](proof/pin_eval.ml) and [logical operations](proof/pin_logic.ml)
prove the meanings of those dependencies from their exact definitions.
[Eta and choice](proof/axiom_eval.ml) follow from extensionality and the
interpretation of choice. For [infinity](proof/infinity_codes.ml), take
a countable sequence of distinct individuals, shift it by one position
and fix the other individuals. The resulting map misses the first
individual and is injective.

### Foundation policy

The FLT machine theorem states **syntactic derivability from the
three permitted HOL axioms** in the checked extension context. A request
to use an axiom must match the complete typed statement and the definitions
on which it depends. [foundations.ml](proof/foundations.ml) independently
reflects ETA_AX, SELECT_AX and INFINITY_AX from HOL Light. HT_X_CORE and
HT_X_INFINITY check their types, scopes and definition histories.
HT_X_IDENTITY proves that expanding a permitted statement in an extended
history gives the same term as expanding it in the pinned history.
In particular, changing the meaning of ONE_ONE or ONTO is forbidden.
The [classical targets](#eta-and-choice) exercise the first two statements.
The earlier classical launchers disable the third slot. The typed Fermat launcher supplies all three statements.

### Segmented reference checker

[HT_CUT_CHECK_SOUND](proof/cut_link.ml) starts with empty declarations
and exports. Induction over the list of byte files maintains a checked
theory and a derivation with empty hypotheses for every exported term.
An `X` record can use the permitted axioms or a conclusion exported by a
strictly earlier file. The [stream checker](proof/cut_stream.ml) reads
each `/` against the theorem archive at that record and requires a closed
sequent. Labels are local to the file. The requested goal must occur
among the exported statements, with all required declarations present.

Each file builds its own local history. A shared function proposes
type operator numbers by name. The [merge](proof/cut_context.ml) reuses
identical entries, checks freshness for new ones, and rejects conflicting
symbols and operator numbers. HT_CUT_TRANSPORT replaces imported grants
with their earlier proofs, including in witnesses for new subset types.
The result depends on no digest or externally asserted import.

HT_CUT_FERMAT specializes this argument to the 26 required declarations,
three permitted axioms and exact Fermat statement. HT_CUT_ARITH adds
the same universe premise as in the single-file path. These are
functional HOL Light theorems. The published machine check uses one
self-contained trace. A segmented machine implementation remains open.

### Earlier finite model

The earlier pure-fragment theorems use the default finite carrier in
`Model/modelset.ml`. HT_FINITE_INDIVIDUALS and HT_NO_FINITE_INFINITY
prove that this carrier admits no injective, nonsurjective self-map.
The latter statement concerns `ind_model`, distinct from the host type
`ind`. The default proof build keeps the upstream finite model and
does not enable its commented universe axiom. We retain Model validity
for the present axiom-free fragment, including expanded constants.

The [universe interface](proof/universe.ml) makes the carrier, family
of small nonempty domains, Boolean injection and codes for extensional
functions explicit parameters. It uses a distinguished value outside
all domains for invalid applications. [Evaluation on alpha classes](proof/view_semantics.ml)
interprets binder closure by updating the typed valuation. Term and
type substitution commute with evaluation. In a [family of valuations](proof/worlds.ml)
closed under arbitrary assignments of user variables and type
instantiation, well-typed terms denote elements of their domains.
The name assignment condition keeps constant interpretations fixed.
These results introduce no host axiom and do not assume any trace.

[HT_PLAIN_SOUND](proof/entails.ml) proves the semantic inference rules
for all ten operations on alpha classes. It requires the supplied facts
to be true throughout the family. [HT_MODEL_SOUND](proof/subset_model.ml)
discharges that condition for the primitive declaration facts. A
constant denotes its defining body. The subset interpretation uses
inclusion for representation, and identity with a chosen fallback
on the complement for abstraction. HT_MODEL_WITNESS uses the earlier
derivation to prove that the new domain is small and nonempty.
[HT_FLT_CHECK_VALID](proof/fermat_model.ml) concludes truth of the
fixed formula in every valuation of every such model of the translated
history and three axiom statements.

[HT_FLT_CHECK_MODEL](proof/fermat_existence.ml) supplies an inhabited
model for each such history given `ht_universe_ok u` and a small
infinite domain `i`. No model of the declarations needs to be supplied.
[The universe constructions](SOUNDNESS.md#what-can-be-constructed-inside-hol-light)
give finite small sets outright and a small infinite domain under
Harrison’s proposed cardinal assumptions. Only the second construction
supplies the premise needed here.

### Reading the statement in host arithmetic

[HT_FLT_CHECK_ARITH](proof/host_fermat.ml) takes the same assumptions.
It chooses a countable subset of `i` for the individuals and applies
HT_FLT_CHECK_MODEL there. The goal can then be evaluated in the default
valuation. The following steps justify that evaluation in HOL Light.

1. [Embeddings](proof/host_embedding.ml) identify each host type with a
   small domain. The function embedding covers the entire function space,
   which permits quantification over predicates. The [logical operations](proof/host_logic.ml)
   include a choice operation transported from the model. The proof
   uses its witness property, allowing arbitrary choices of witness.
2. The pinned [IND_SUC and IND_0](proof/host_ind.ml) select an injection
   and an individual outside its range. The iterates of this injection
   are distinct. Their image is exactly the least closed subset defined
   by NUM_REP. The [actual subset declaration](proof/host_num.ml) gives
   the interpretation of zero and successor on this image.
3. [Binary numerals](proof/host_bits.ml) and [the four arithmetic operations](proof/host_arithmetic.ml)
   satisfy their host recursion equations. The trace selects a family
   of functions by choice and applies it to a tag. [Uniqueness](proof/host_family.ml)
   gives the same function for every tag. The proof needs no particular
   enumeration of the tag domain.
4. HT_HOST_GOAL evaluates the exact reflected formula to the Boolean
   encoding of the literal HOL Light proposition. HT_HOST_VALID uses
   truth in the model and injectivity of that encoding. The
   [x86 corollaries](SOUNDNESS.md#fermat-in-host-arithmetic) preserve
   the universe assumption on this extra implication.
