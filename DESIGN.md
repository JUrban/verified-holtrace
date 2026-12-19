# Checker design

## Verification route

Route H targets System V x86-64 on this host. [s2n-bignum](https://github.com/awslabs/s2n-bignum/tree/662afc22c16f59e8c75d58b126958dc07be496a3/x86/proofs) can import the actual assembled bytes, reason about register and memory effects, and prove a complete call through RET. The same prover ships a formalized pure HOL syntax and semantics. Both worked with the installed OCaml and a local Zarith build. [Pancake](https://cakeml.org/pancake) offers manual memory management and CakeML's backend, with an additional source and compiler refinement surface. HOL4 was absent from PATH. The project selected the direct byte proof for control over instruction choice and data layout. A later [Candle replay](benchmark/candle/README.md) provides an independent kernel comparison.

## Current implementation

`make checker` builds `build/verified-holtrace`. The [fused variant](RESULTS.md#fusing-the-application-handler) combines reference decoding, type checking and publication for application nodes. Both implement the same [task specification](proof/typed_requirements.ml) and have separate fresh replays of [HT_START_TASK_MACHINE](proof/startup_machine.ml). The theorem relates the linked bytes at entry to the result in `RAX` at return. See the [caller contract](SOUNDNESS.md#fermat-trust-boundary) for the launcher, memory layout and external I/O.

1. The caller supplies immutable file bytes, writable storage, the task vectors, and a proposed list of names for definitions. The initializer installs the type seeds and character table pointer. The checker validates the proposed names and checks their correspondence with declarations as it goes.
2. The [driver](proof/typed_assembly.ml) consumes records in order. The [reference state](proof/full_stream.ml) holds the checked theory, type and term slots, theorem archive, labels and pending request. In machine memory, a wire reference selects an earlier slot, which can share a canonical object with other slots.
3. [Claims](proof/full_claim.ml) make a sequent available only after validation. The checker retains the producer’s named terms and uses [locally nameless projections](proof/local.ml) for alpha conversion. Ordinary claims must match with hypotheses treated as sets modulo alpha. Some machine paths use stricter tests, including exact named matches for portions of an abstraction. These can reject additional inputs.
4. EOF requires a completed claim, no pending request, empty hypotheses, exact agreement with the goal, and completion of the required declarations. The task determines the permitted axioms. The [FLT instance](proof/typed_task.ml) uses eta, choice and infinity and [26 declaration requirements](SOUNDNESS.md#the-required-fermat-declarations).

The [composition proof](SOUNDNESS.md#composition-of-the-typed-driver) connects every machine handler to its record transition. The final statement uses [direct type applications](proof/plain_language.ml) and [derivations](proof/plain_derivation.ml). The [model theorem](SOUNDNESS.md#semantic-corollaries) makes the extra assumption for an infinite domain explicit.

## File semantics

[The upstream version 1 format](https://holtrace.cr.yp.to/format.html) requires the literal header `HOLTrace 1` and printable ASCII lines, each terminated by byte 10 including the last. EOF ends the stream. Wire references use separate zero-based indices for types, terms, theorems and type definitions. A reference must resolve strictly before the current declaration. Equal objects can have different IDs.

Numbers are uppercase base 32 through V. The first ten backward distances use `!@#$%^&*()` in order. Other IDs use negative distances unless the absolute ID is shorter. Adjacent digits require separation, as does a digit before a space in a text argument. The C reader also accepts several alternate spellings. The [reference relation](proof/numbers.ml), with an [equivalent functional decoder](proof/read.ml), accepts either absolute or negative forms with nonempty, unpadded magnitude below 2^64 and optional one space after a numeral. It enforces backward references and returns zero-based distances from the newest entry. It does not enforce shortest encoding. [The typed reader](proof/full_parse.ml) resolves types against declared operators and keeps user variables and defined constants in separate namespaces.

| Tag | Check in the single-file driver |
|---|---|
| `a`, `b` | Declare a type variable or apply a known operator at its declared arity to earlier types. |
| `c`, `d` | Check a constant instance or declare a named user variable at an earlier type. |
| `e`, `f` | Check an application or abstraction, including the result type, argument type or user binder. |
| `t`, `/` | Check a pending sequent, or give an earlier theorem a fresh label. A label never establishes the goal. |
| `R`, `U` | Prove reflexivity of a term or assume a Boolean proposition. |
| `B` | Check primitive beta on an abstraction applied to its own binder variable. |
| `E`, `F` | Check application congruence or abstraction, including absence of the binder from free hypothesis variables. |
| `P`, `V` | Check equality modus ponens or transitivity, matching intermediate terms modulo alpha. |
| `Z` | Check deduction antisymmetry, excluding the opposite conclusion from each hypothesis set. |
| `S`, `T` | Check simultaneous capture-avoiding term substitution or type instantiation. |
| `X` | Match one of the three allowed statements and consume its adjacent, assumption-free claim. |
| `C` | Check freshness, the defining equation, closure of its right side and absence of hidden type variables. |
| `A`, `D` | Check the subset predicate, earlier witness, parameters and fresh names. Publish the first bijection law on its claim. `D` selects a checked type definition for the second law. |
| `,`, `;` | Reject ProofTrace reconstruction metadata. |

Type and term declarations may intervene between an ordinary inference and its `t`. The machine [rejects overlapping requests](SOUNDNESS.md#one-inference-per-claim). An unclaimed constant definition may be superseded, but a pending subset law must be claimed. [The X handler](proof/typed_x.ml) checks a more restrictive two-line form. Valid proofs can also exceed the [visit and storage limits](SOUNDNESS.md#the-ten-rule-call).

## Context and representation

The checker starts with an empty history. It installs opaque definitions and validates theorems about them without expanding every occurrence. [Subset types](proof/typed_subset.ml) require an earlier assumption-free witness. Each new operator has an internal index. [The encoding](proof/type_stamp.ml) puts the index and arguments under a reserved constructor shape. Public types must satisfy the arity and language invariants. This keeps private encoding nodes out of ordinary function types. The [semantic construction](EXTENSIONS.md#model-extension) interprets a new operator as a nonempty subset at every allowed instance.

A single-file proof has no import mechanism. The [joiner](benchmark/join-fermat.cpp) can turn the twenty cuts into one such file by resolving dependencies to earlier claims. [Proof shortening](benchmark/REDUCTIONS.md) can generate smaller files by redirecting references, synthesizing substitutions and pruning again. The verified checker checks each proposed file from the beginning. [Cross-file verification](EXTENSIONS.md#segmented-reference-checker) has a separate reference-level proof.

## Earlier functional reference

The following sections describe the pure reference checker, component interfaces and initial fixed slice. Their limitations apply to those stages. The current driver uses the typed state and instruction coverage above.

[Framing](proof/lines.ml) scans from the right, rejecting bytes after the last LF, nonprintable data and any header mismatch. [Symbol and type decoding](proof/types.ml) inverts the eight ASCII bits, checks the round trip, checks arities and resolves type references. [Term decoding](proof/terms.ml) constructs each candidate and checks its type, including the required instances of equality and choice. [Variable-length operands](proof/streams.ml) use an iteration bound given by the available byte count. Successful iterations strictly decrease this count. A claim requires a final conclusion, and substitutions require pairs.

[Inference decoding](proof/inference.ml) selects the relevant arena for each argument. [The record loop](proof/parser.ml) threads the reversed arenas, theorem counter, names and pending instruction. The byte parser produces a list of resolved instructions with the claimed sequents. The pure evaluator computes the result of each inference. It checks equality with the claim before making it available to subsequent steps, and returns the last claim. The two-pass reference is deliberately simple. The typed driver fuses these passes and uses an arena invariant to recover types without revisiting complete term trees.

## Transparent definitions

[The expansion reader](proof/context.ml) installs a fresh, closed definition immediately and stores its meaning as a pure HOL term. The optional theorem for C becomes reflexivity after unfolding. Only this pending instruction may be superseded without a claim. Instances are resolved by matching the declaration type against the requested type, checking the substitution on the entire pattern, then applying capture-avoiding type instantiation to the closed expansion.

[The named reader](proof/named.ml) protects syntactic identity in a second pass. User variables have an internal v prefix and defined constants a c prefix. These are disjoint even when the input spellings match. A defined constant cannot be abstracted or replaced as a variable. Each context entry contains the original name, the tagged definition and its checked expansion. Named theorem claims are checked against the exact calculated sequents. The final projected context and expanded sequent must also agree with the independent expansion reader on the same bytes. This duplication is useful as a reference, but inlining may grow exponentially in definition depth. The typed driver uses the opaque representation above.

## Standalone ID decoder

[ht_index32](src/index.S) takes the byte pointer, available length, a pair of 256-byte classification tables and the declaration count. An unsigned length below UINT64_MAX reserves a distinct rejection value. The shortcut path reads one byte and returns a checked distance. The numeric path saves the original count, pointer and length in R9–R11. It optionally advances over a minus and runs the same scanner code as [ht_scan32](src/scan.S). An overflowing scan or an empty absolute magnitude cannot pass the remaining-length check. An empty negative magnitude yields zero, which must fail the next range check. Only a nonzero negative magnitude reaches the read at input offset 1. This protects the last byte even for a lone minus. Both paths reject padded magnitudes and return a zero-based distance. Numeric arguments consume one optional trailing space.

The two routines are separate entry points, each with a memory-preserving machine proof. The checker below handles a fixed grammar and has no need to call the general ID decoder. [The combined fetch](proof/fetch.ml) calls this decoder and loads a word only on success.

## Canonical type and term records

Wire distances count declarations. Internal IDs count distinct objects. An ID is the one-based index of a two-word record containing a key and a collision-chain link. The term and type dictionaries have separate storage. [The initial hash](src/bind.S) used up to 24 bucket bits. The [current launcher](src/typed_launch.c) chooses 12 to 28 bits for the large pools by file size. It reserves 2^28 zero-initialized eight-byte heads per dictionary in virtual memory. The [compact interner](src/compact.S) packs the head and a 32-bit filter into each word. A clear bit rules out a match. Every hit requires exact equality on all 64 key bits. The [locality variant](scripts/neighbor.py) places a bucket near the larger child ID in the application, abstraction and projection paths.

[Each key](proof/dag.ml) has two tag bits, followed by two 31-bit unsigned fields. The following table gives the two operands.

| Tag | Type key | Term key |
|---|---|---|
| 0 | (0, 0) for Bool or (0, 1) for the internal Ind leaf | Symbol and type IDs for Var, including qualified names for defined constants |
| 1 | Symbol ID and 0 for Tyvar | 0 for Equal or 1 for Select, then the parameter type ID |
| 2 | Domain and range type IDs for Fun | Function and argument term IDs for Comb |
| 3 | Unused | Variable and body term IDs for Abs |

A term declaration slot holds a 64-bit reference, with term ID in the high 32 bits and type ID in the low 32 bits. To check a combination, [ht_app](src/app.S) compares the type record of the function against a Fun key made from the argument type and the claimed result type. A match produces the Comb key. [ht_apply](src/apply.S) passes that key to the interner.

The [application payload handler](src/comb.S) takes all bytes between an e opcode and LF. [ht_args32](src/args.S) loads a type reference, then uses [ht_pair32](src/pair.S) for the function and argument. Each fetch validates its own ID against the appropriate prefix length and returns the length of the suffix. Unconsumed data after the third operand causes rejection. ht_comb32 calls ht_apply with resolved values and returns a pair of IDs. The [abstraction handler](src/abs.S) uses the same three operands for f. It checks that the result type record is Fun of the variable type and the body type. A read of the first term record verifies the Var tag. Only pure variables can satisfy that check in the pure syntax.

[The caller](src/extend.S) checks reference capacity before entering either payload handler. A [shared continuation](src/finish.S) then restores the caller's stack and [appends the reference](src/emit.S). The dictionary count on success is the greater of the old count and the returned ID. On a hit this is the old count. A new ID is exactly one greater than the old count. This lets the caller update its count without writing a mutable size field on every insertion. The reference array grows by one in both cases. Line framing, opcode dispatch, atomic declarations and prefix initialization remain outside these routines. The initial fixed checker used its own small environment.

## Exact symbol identity

[The name routine](src/name.S) starts at the end of the input and builds one nonempty suffix per step. The empty suffix has ID zero. Each key is 256 times the tail ID plus the next octet. The table stores and compares the entire key. The 31-bit ID bound leaves ample space for this encoding in a single word. A hit reuses both the suffix and its ID. On a miss the new record is permanent. A symbol of length n therefore needs at most n fresh records. Shorter suffixes may have been stored before an allocation failure, so this is a stop-on-error interface.

A name ID can be used as the variable-name field of a type or term key. The [type publication routine](src/publish.S) takes a validated key and appends its canonical ID to the wire slots. It handles the all-zero Bool key as ordinary data. A nonzero result carries both the type ID and the distinct count. A type parser must still justify each supplied key.

## Original fixed machine slice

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
