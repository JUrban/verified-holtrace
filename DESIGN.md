# Checker design

## Verification route

Route H targets System V x86-64 on this host. [s2n-bignum](https://github.com/awslabs/s2n-bignum/tree/662afc22c16f59e8c75d58b126958dc07be496a3/x86/proofs) can import the actual assembled bytes, reason about register and memory effects, and prove a complete call through RET. The same prover ships a formalized pure HOL syntax and semantics. Both worked with the installed OCaml and a local Zarith build. [Pancake](https://cakeml.org/pancake) offers manual memory management and CakeML's backend, with an additional source and compiler refinement surface. HOL4 was absent from PATH. This project selected the working direct byte-proof path and did not evaluate a second toolchain.

## File semantics

[The upstream version 1 format](https://holtrace.cr.yp.to/format.html) requires the literal header `HOLTrace 1` and printable ASCII lines, each including the last terminated by byte 10. EOF ends the stream. Type, term, inference, theorem, typedef and ProofTrace counters are independent, zero-based and advance on declaration. A reference must resolve strictly before the current declaration. Equal objects can have different IDs.

Numbers are uppercase base 32 through V. The first ten backward distances use `!@#$%^&*()` in order. Other IDs use negative distances unless the absolute ID is shorter. Adjacent digits require separation, as does a digit before a space in a text argument. The C reader also accepts several alternate spellings. The [reference relation](proof/numbers.ml), with an [equivalent functional decoder](proof/read.ml), accepts either absolute or negative forms with nonempty, unpadded magnitude below 2^64 and optional one space after a numeral. It enforces backward references and returns zero-based distances from the newest entry. It does not enforce shortest encoding. The pure grammar spells the bool and ind declarations literally and reads the arity of fun as a magnitude equal to two. Its `ht_octets` enforces header, line structure and final LF, with printable content required separately. A `t` consumes a pending inference. Declarations may intervene. The pure grammar rejects dangling and overwritten inferences, and repeated names. C stores the last inference tag and treats names as informational.

| Tag | Meaning and checks | Current coverage |
|---|---|---|
| a, b | Type variable or application with declared arity and earlier type arguments | Pure reader supports variables, bool, ind, fun. Slice fixes bool and two fun instances |
| c, d | Constant instance or named variable of given type | Pure equality and choice constants plus variables. Named reader also handles defined constants. Slice fixes equality and p |
| e, f | Application or lambda. Verify exact result type, function domain or variable binder | Pure reader and fixed slice declarations |
| t, / | Claimed hypotheses then conclusion, or a name for a previous sequent | Pure reader checks full sequent and names. Slice checks fixed claims and rejects names |
| R, U | Reflexivity of a well-typed term, assumption of a Boolean | Pure kernel and slice |
| B | Primitive beta on an abstraction applied to its own variable | Pure kernel and slice |
| E, F | Combination with compatible types, abstraction with binder absent from free hypothesis variables | Pure kernel |
| P, V | Equality modus ponens, transitivity. Match intermediate terms up to alpha conversion | Pure kernel, V also in slice |
| Z | Deduction antisymmetry, excluding the opposite conclusion from each hypothesis set | Pure kernel and slice |
| S, T | Simultaneous capture-avoiding term and type instantiation | Pure kernel. Reverse old,new wire pairs before Model substitutions |
| X | New axiom | Reject in both checkers |
| C | Fresh constant defined by a closed RHS with no extra type variables | Named reference only, including optional omission of its claim |
| A, D | Fresh type and abstraction/representation constants, then the second type bijection theorem | Pending, reject |
| comma, semicolon | ProofTrace reconstruction metadata | Unsupported, reject |

The object model uses structural type equality, named variables, simultaneous substitution, and an inductive alpha-conversion predicate. Its hypothesis unions and fresh-name choices need not reproduce the producer's exact sorted order and binder spelling. The pure checker compares claimed lists and syntax exactly, which limits completeness. The [native relation](proof/native.ml) specifies the successful parses. [The functional checker](proof/calculate.ml) computes a unique sequent or rejects. It uses no pre-resolved lemmas. Its semantics depends on Model's abstract choice of fresh names in the capture-avoidance cases.

## Functional reference

[Framing](proof/lines.ml) scans from the right, rejecting bytes after the last LF, nonprintable data and any header mismatch. [Symbol and type decoding](proof/types.ml) inverts the eight ASCII bits, checks the round trip, checks arities and resolves type references. [Term decoding](proof/terms.ml) constructs each candidate and checks its type, including the required instances of equality and choice. [Variable-length operands](proof/streams.ml) use an iteration bound given by the available byte count. Successful iterations strictly decrease this count. A claim requires a final conclusion, and substitutions require pairs.

[Inference decoding](proof/inference.ml) selects the relevant arena for each argument. [The record loop](proof/parser.ml) threads the reversed arenas, theorem counter, names and pending instruction. The byte parser produces a list of resolved instructions with the claimed sequents. The pure evaluator computes the result of each inference. It checks equality with the claim before making it available to subsequent steps, and returns the last claim. The two-pass reference is deliberately simple. A practical machine implementation should fuse the passes and avoid revisiting complete term trees when a proved arena invariant already gives their types.

## Transparent definitions

[The expansion reader](proof/context.ml) installs a fresh, closed definition immediately and stores its meaning as a pure HOL term. The optional theorem for C becomes reflexivity after unfolding. Only this pending instruction may be superseded without a claim. Instances are resolved by matching the declaration type against the requested type, checking the substitution on the entire pattern, then applying capture-avoiding type instantiation to the closed expansion.

[The named reader](proof/named.ml) protects syntactic identity in a second pass. User variables have an internal v prefix and defined constants a c prefix. These are disjoint even when the input spellings match. A defined constant cannot be abstracted or replaced as a variable. Each context entry contains the original name, the tagged definition and its checked expansion. Named theorem claims are checked against the exact calculated sequents. The final projected context and expanded sequent must also agree with the independent expansion reader on the same bytes. This duplication is useful as a reference, but inlining may grow exponentially in definition depth. A deployed checker needs sharing and an efficient means of checking the same invariant.

## Standalone ID decoder

[ht_index32](src/index.S) takes the byte pointer, available length, a pair of 256-byte classification tables and the declaration count. An unsigned length below UINT64_MAX reserves a distinct rejection value. The shortcut path reads one byte and returns a checked distance. The numeric path saves the original count, pointer and length in R9–R11. It optionally advances over a minus and runs the same scanner code as [ht_scan32](src/scan.S). An overflowing scan or an empty absolute magnitude cannot pass the remaining-length check. An empty negative magnitude yields zero, which must fail the next range check. Only a nonzero negative magnitude reaches the read at input offset 1. This protects the last byte even for a lone minus. Both paths reject padded magnitudes and return a zero-based distance. Numeric arguments consume one optional trailing space.

The two routines are separate entry points, each with a memory-preserving machine proof. The checker below handles a fixed grammar and has no need to call the general ID decoder. [The combined fetch](proof/fetch.ml) calls this decoder and loads a word only on success.

## Canonical type and term records

Wire distances count declarations. Internal IDs count distinct objects. An ID is the one-based index of a two-word record containing a key and a collision-chain link. The term and type dictionaries have separate storage. [The hash](src/bind.S) selects bits 32 through 55 of a 64-bit product and masks them with the low 24 bits of the pool capacity. The [runtime choice](SOUNDNESS.md#adaptive-bucket-selection) uses 12 to 24 bits and reserves 2^24 initialized 8-byte heads. Equality always compares all 64 key bits. Each dictionary uses 128 MiB of head space plus 16 bytes per distinct record. The current capacity limit is 2^31 − 1 records per dictionary, and initialization and allocation must be supplied by a caller.

[Each key](proof/dag.ml) has two tag bits, followed by two 31-bit unsigned fields. The following table gives the two operands.

| Tag | Type key | Term key |
|---|---|---|
| 0 | (0, 0) for Bool or (0, 1) for Ind | Symbol and type IDs for Var |
| 1 | Symbol ID and 0 for Tyvar | 0 for Equal or 1 for Select, then the parameter type ID |
| 2 | Domain and range type IDs for Fun | Function and argument term IDs for Comb |
| 3 | Unused | Variable and body term IDs for Abs |

A term declaration slot holds a 64-bit reference, with term ID in the high 32 bits and type ID in the low 32 bits. To check a combination, [ht_app](src/app.S) compares the type record of the function against a Fun key made from the argument type and the claimed result type. A match produces the Comb key. [ht_apply](src/apply.S) passes that key to the interner.

The [application payload handler](src/comb.S) takes all bytes between an e opcode and LF. [ht_args32](src/args.S) loads a type reference, then uses [ht_pair32](src/pair.S) for the function and argument. Each fetch validates its own ID against the appropriate prefix length and returns the length of the suffix. Unconsumed data after the third operand causes rejection. ht_comb32 calls ht_apply with resolved values and returns a pair of IDs. The [abstraction handler](src/abs.S) uses the same three operands for f. It checks that the result type record is Fun of the variable type and the body type. A read of the first term record verifies the Var tag. Only pure variables can satisfy that check in the pure syntax.

[The caller](src/extend.S) checks reference capacity before entering either payload handler. A [shared continuation](src/finish.S) then restores the caller's stack and [appends the reference](src/emit.S). The dictionary count on success is the greater of the old count and the returned ID. On a hit this is the old count. A new ID is exactly one greater than the old count. This lets the caller update its count without writing a mutable size field on every insertion. The reference array grows by one in both cases. Line framing, opcode dispatch, atomic declarations and prefix initialization remain outside these routines. The current fixed checker uses its own small environment.

## Exact symbol identity

[The name routine](src/name.S) starts at the end of the input and builds one nonempty suffix per step. The empty suffix has ID zero. Each key is 256 times the tail ID plus the next octet. The table stores and compares the entire key. The 31-bit ID bound leaves ample space for this encoding in a single word. A hit reuses both the suffix and its ID. On a miss the new record is permanent. A symbol of length n therefore needs at most n fresh records. Shorter suffixes may have been stored before an allocation failure, so this is a stop-on-error interface.

A name ID can be used as the variable-name field of a type or term key. The [type publication routine](src/publish.S) takes a validated key and appends its canonical ID to the wire slots. It handles the all-zero Bool key as ordinary data. A nonzero result carries both the type ID and the distinct count. A type parser must still justify each supplied key.

## Exact machine slice

The parser uses a deterministic finite automaton. This specialization is possible because there are three types, eight fixed terms and at most two live theorems needed by the supported grammar. Its state records a partial record position or a boundary with a known shape of the theorem stack. The zero state traps on every byte. The only accepting state is 1, which also transitions to the trap on any extra byte. The entry state is 2. The table stores one byte per state and input byte. It contains parsing transitions only.

The exact prefix is the first 12 lines of [derive.50](tests/derive.50), through `e#!^`. It declares the terms below in order. Here p is a Boolean variable and a abbreviates the redex.

| ID | Term |
|---|---|
| 0 | equality on bool |
| 1 | p |
| 2 | equality partially applied to p |
| 3 | p = p |
| 4 | λp. p |
| 5 | a, the application of term 4 to p |
| 6 | equality partially applied to a |
| 7 | a = p |

The prefix is followed by either `R&` and `t%`, or `U&`, `t&&`, `Z!!`, `t%`. Either path produces the assumption-free equation p = p. Any number of `V!!`, `t%` pairs may then compose that equality with itself. Finally `B#`, `t!`, `V!@`, `t!` derive a = p and compose it with the preceding p = p. Every item here is a separate LF-terminated line. [refl.50](tests/refl.50) uses the first path. The slice compares every byte, including the precise target term and absence of assumptions. The machine proof constructs a corresponding list of resolved instructions for the proven kernel. The [refinement proof](proof/bridge.ml) reconstructs the general native parse for those same resolved instructions. The converse fails since the general grammar accepts other declarations, targets and instruction choices.

## Context extension policy

The current initial object context has only the pure type and constant constructors and zero object axioms. The intended full context permits only exact eta, choice and infinity axioms, with matching definitions for symbols used in their statements. Compare terms and types structurally and bind definitions to the expected meanings of the target symbols. For C check freshness and the variable-to-constant equation. For A require a closed predicate and an assumption-free witness, sorted distinct type parameters, and fresh type, abstraction and representation names. The abstraction maps representation to abstract type as in the upstream example and verifier. D must reference the matching earlier A. Keep derivations valid across these conservative extensions. A later segment may import only a statement already established in the verified prior context. Neither segment hashes nor theorem names carry logical evidence.
