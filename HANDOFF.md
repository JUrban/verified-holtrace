# HANDOFF — Build a machine-code-verified HOLTrace checker

## Mission

Implement, formally verify, and benchmark a high-performance standalone checker for HOLTrace certificates (the proof-log format for HOL Light). Aim for the assurance of Candle and the performance of Daniel J. Bernstein's native C `holtrace-verify`. Choose **one primary implementation route**: Harrison's HOL Light machine-code verification framework (s2n-bignum), or Pancake, the low-level verified language built on the CakeML compiler backend.

Deliver running code, mechanized correctness proofs, a reproducible build, and measured comparisons. Do not merely produce a proposal, a plausible-looking checker, or a test suite. Achieving sub-second FLT verification is the aspirational long-term challenge, **not** a condition for reporting genuine incremental progress. Do not trade soundness for speed.

This handoff is a task specification, not a claim that any of the proposed checker or proofs already exist. Work from the actual upstream source and current tooling; source versions and hardware used below must be pinned in your deliverables.

## Starting evidence and sources

- [HOLTrace official site and releases](https://holtrace.cr.yp.to/) — obtain format documentation, C implementation, tooling, and test traces.
- [HOLTrace installation instructions](https://holtrace.cr.yp.to/install.html).
- [HOL Light FLT formalization](https://github.com/hol-light-family/Fermat) — target theorem and trace-generation instructions.
- [Original HOL Light Zulip benchmark](https://hol-light.zulipchat.com/#narrow/channel/473085-Math-challenges/topic/FLT/with/650529115) — D. J. Bernstein reported a 3,654,033,997-byte pruned FLT trace, verified in 140.47 s elapsed, 135.73 s user and 4.53 s system, approximately 22,510,204 KiB peak RSS, on a non-overclocked 2.245 GHz Zen 2 core. Unpruned trace: 6,270,312,393 bytes, 242.91 s elapsed. Treat these as historical, reported measurements, not your measured baseline.
- [Candle](https://www.cakeml.org/candle/) and [Candle extended paper](https://doi.org/10.1007/s10817-025-09743-8) — the assurance target.
- [Abrahamsson, A verified proof checker for higher-order logic](https://doi.org/10.1016/j.jlamp.2020.100530) — a mechanized OpenTheory checker using the Candle kernel and verified compilation; inspect its soundness interfaces and HOL definition machinery.
- [CakeML verified proof checking](https://cakeml.org/checkers.html) — precedent for certificate verification all the way to machine code.
- [Pancake](https://cakeml.org/pancake), [CakeML repository](https://github.com/CakeML/cakeml), [Pancake paper](https://cakeml.org/plos23.pdf) — verified low-level compilation, explicit word-addressable memory, no automatic garbage collection.
- [s2n-bignum](https://github.com/awslabs/s2n-bignum) — direct HOL Light verification of x86-64/AArch64 object code against mathematical specifications, plus build/proof conventions.
- [Relational Hoare Logic for Realistically Modelled Machine Code (CAV 2025)](https://doi.org/10.1007/978-3-031-98668-0_19) — equivalence proofs for optimized and simpler assembly routines.
- [AWS post-quantum optimization/verification workflow](https://www.amazon.science/blog/verifying-and-optimizing-post-quantum-cryptography-at-amazon) — SLOTHY, HOL Light and s2n-bignum as a model for optimize-then-verify.
- [Myreen: decompilation into logic](https://www.cl.cam.ac.uk/~mom22/decompilation/) — an alternative tool for proof-producing post-hoc binary verification.
- [Harrison: Towards self-verification of HOL Light](https://www.cl.cam.ac.uk/~jrh13/papers/holhol.html) — relevant distinctions between logical soundness and implementation refinement.

Do not assume the OpenTheory checker accepts native HOLTrace files, nor that an existing C checker has already been formally verified. Inspect current upstream versions and document anything newer you find.

## A. Start by establishing facts and selecting a route

1. Read the upstream HOLTrace format, logical semantics, accepted commands and reference verifier. Pin the exact release/commit and license. Locate or generate representative public traces, including pruned and unpruned cases. Do not silently substitute a different trace format.
2. Get the independent C checker working. Save the exact build commands, compiler version, flags, input hashes, outputs, wall times and memory usage. If the full FLT trace is unavailable or too large for the environment, start with small traces and record the precise missing dependency; do not report an invented FLT benchmark.
3. Identify the supported platforms and resource constraints. Determine which HOL4/CakeML/Pancake or HOL Light/s2n-bignum tools can actually be built and executed. Pin compatible commits and document setup.
4. Profile representative native checks (including at least one sufficiently long trace) before selecting optimizations. Separate I/O, parsing, interning, substitution, theorem representation, reclamation and other costs. Record profiling method and caveats.
5. In `DESIGN.md`, select one route with reasons:
   - **Route P (preferred starting point if tooling works): Pancake.** Verify a low-level source implementation, including its memory representation invariants, then use the verified Pancake compiler to transport the proof to the actual compiled machine code. Reuse HOL4/CakeML definitions for HOL syntax, contexts and inference rules where they match. Pancake is not an automatic verifier of arbitrary C, and compiler correctness alone is not checker soundness.
   - **Route H: Harrison's framework.** Define a simple reference checker in HOL, implement fast assembly or verification-friendly low-level routines, and use s2n-bignum-style AArch64 or x86-64 semantics and Hoare/relational proofs to establish the behavior of actual object-code bytes. Compose all routines, including parsing, allocation, dispatch, failure and output paths, into the final checker theorem. If using a compiler or optimizer to produce code, verify its emitted code (or use a proven compilation/linking chain); do not assume GCC/Clang, SLOTHY, or generated assembly is sound by fiat.
6. If neither full toolchain is viable in the environment, deliver a verified, reproducible subset and an exact blocker report with commands and the next step. Do not abandon the project after the first error. No need to build both routes in the first implementation. A hybrid only qualifies if the interfaces and final machine-code composition are covered by proof, not merely by separate claims about source routines.

## B. Formal specification and required soundness theorem

Separate the following layers in the design:

1. **HOL object logic:** well-formed types and terms, binders, capture-avoiding substitution and instantiation, hypotheses, inference rules, definition/type-definition rules, and permitted axiom/context extensions.
2. **HOLTrace byte semantics:** a parser from bytes to instructions, references and declarations; define malformed/truncated input and unsupported operations precisely. Include file header, format versions, any end-of-stream marker, symbol/name encoding, ID bounds, and documented extensions actually used.
3. **Reference checker:** a simple total (or resource-bounded) specification that yields an accepted, fully specified theorem and logical context, or rejection. Require that every successful step preserves well-formedness and derivability. Prove its soundness, including allowed initial axioms and justified definitions.
4. **Optimized implementation:** prove the relation between the concrete state (machine words, indexed tables, arenas, buffers, lifetimes, etc.) and the reference state. Prove parsing, checking, state transitions and resource-failure behavior.
5. **Machine-code interface:** prove that a successful output from the identified checker executable corresponds to the reference checker accepting precisely the intended theorem and context, for arbitrary inputs under explicit machine/environment assumptions.

A suitable top-level statement, written schematically rather than in a specific proof-assistant syntax:

```text
For every input byte sequence b, specified initial context A, expected target t,
and execution of the identified machine-code program under its stated
environment assumptions:

    successful_output(b, A, t)
      ==> derivable_HOL(A, t)

Additionally, the output corresponds to the exact parsed theorem and context,
all non-foundational definitions are justified, and no disallowed extra axiom
or unproved lemma is introduced.
```

This must not merely show that a successful run of the C program agrees with another unverified checker. A schema that assumes the proof itself is valid is vacuous.

Clarify the distinction between syntactic derivability and semantic validity. Prove the relevant bridge to HOL semantics with the appropriate foundational assumptions, or reuse a verified existing soundness theorem. In Route H, do not claim that HOL Light has unconditionally proved its own consistency: a proof of refinement to HOL derivability is valuable, and the semantic result must be justified in the appropriate metatheory. Explicitly document the theorem prover and axioms used to verify the checker, its machine model, and residual trust assumptions. The trusted base need not be identical to Candle's, but the result must be comparable in rigor.

### Security/robustness conditions

- Treat all certificate bytes as untrusted, including malformed IDs, arity, offsets, types, forward references, repeated identifiers, arithmetic overflows, and binder/substitution edge cases.
- Ensure bounds checks, safe lifetimes, valid aliasing assumptions, and memory safety for the implementation under clearly specified allocation/environment preconditions.
- Out-of-memory, truncated input, exhausted resources, and invalid input must never be reported as proof success. Where the machine theorem permits resource failure, state exactly what the executable may do.
- Verify theorem identity and allowed axioms/context rather than trusting a producer's name, summary, comments, or a cached theorem. Hashes may identify benchmark artifacts; a digest alone is not a logical proof that arbitrary content is correct.
- Do not give preprocessed input, decompressed input, or externally supplied lookup tables unchecked semantic authority. It is acceptable for an untrusted preprocessor to generate a candidate certificate if the verified checker checks it from scratch against the intended theorem and foundations. For claims about checking a specific compressed byte stream, specify whether decompression is verified or a separate assumption.
- The final theorem must cover all logically relevant foreign calls and the success-output channel, or specify concrete FFI contracts and justify their implementations. Do not quietly call the old unverified C checker for logical operations.
- The exact binary proved correct must be the one benchmarked; record the executable hash and the build/proof that identifies its machine-code bytes. Document any unverified launcher, OS, hardware, ELF loading, linking or I/O assumptions.

## C. Implementation milestones

### Milestone 1 — Reproducible reference and specification

- Build native C verifier and collect baseline.
- Publish format-to-inference-rule inventory, reference semantics and explicit permitted axiom policy.
- Formalize and prove a reference checker's soundness for a minimal but nontrivial subset of HOLTrace. Provide example certificates demonstrating acceptance and rejection.

### Milestone 2 — Machine-code-verified vertical slice

- Implement parsing, state initialization, at least a useful core of inference instructions, target validation, and safe success/failure reporting in the selected framework.
- Prove the vertical slice's soundness down to its concrete executable. Demonstrate at least one accepted nontrivial proof and malformed input rejection.
- Unsupported opcodes must reject; label the coverage clearly. A subset checker is not a full HOLTrace verifier.

### Milestone 3 — Full coverage

- Extend to all relevant upstream HOLTrace operations used by actual FLT traces (and ideally full documented format coverage).
- Prove each added operation, including definition handling, contexts and theorem identity.
- Compare accepted conclusions and contexts with the native C verifier on real traces.
- Document recognized format versions and any genuinely unsupported features.

### Milestone 4 — Performance engineering

After the soundness path is established, optimize based on measured bottlenecks. Candidate techniques:

- Buffered/memory-mapped input where the formal environment contract permits it; native word operations and packed IDs.
- Arena allocation, reusable theorem slots, and verified last-use reclamation.
- Compact arrays and cache-aware layout for terms, types, hypotheses and theorems.
- Interning/hash-consing with a verified invariant: equal IDs imply structural equality, and collisions never justify incorrect equality.
- Efficient binder representation and substitution/instantiation, without changing their semantics.
- Batching, fused instructions and proven compound inference rules; keep format extensions versioned and distinguish them from baseline HOLTrace.
- Vectorization or hand-optimized assembly only where the actual instruction semantics are covered by proof.
- Parallelization only with a proof of correct dependency handling and a separately identified benchmark class.

Apply the Harrison-inspired loop: suggest an optimization (AI or human), benchmark candidate performance, establish refinement/equivalence using mechanized proof, retain only the verified faster version. Use a simple verified reference version as an oracle for development and regression testing, not as a substitute for correctness proof. Do not assume that timing results of separate optimizations multiply.

## D. Test plan

- Run valid microtraces that exercise each supported opcode and boundary condition.
- Run differential tests against upstream `holtrace-verify` and, where practical, an independent trusted HOL replay path. Compare actual theorem/context, not exit code alone.
- Create adversarial negative tests: malformed and truncated streams, invalid unbound terms/types, wrong theorem target, out-of-range references, duplicate/cyclic definitions, unauthorized axioms, invalid substitutions, overflow, and excessive memory demands.
- Fuzz the untrusted byte parser and checker in a resource-isolated environment. Tests provide useful engineering evidence but are not the soundness proof.
- Run the mechanized proof build from scratch. Explicitly audit for admitted lemmas, sorry-like placeholders, newly introduced assumptions/axioms, or unproved steps in any proposed final theorem.
- Where applicable, check the exact object bytes or compiled machine code against the theorem in the build. Include hashes and a reproducible command for regeneration.

## E. Benchmark protocol and scientific target

Compare the existing C binary and verified binary on **identical hardware, OS, trace bytes and conditions**. Include at least:

- Input size/hash and proof instruction count, if available.
- CPU model, clock/turbo settings, physical cores/SMT, RAM, OS, compiler and exact commits/flags.
- Wall-clock time (fresh process, from launch through confirmed success), CPU time, peak RSS and repetitions (at least five if practical), median and range.
- Separately report decoded RAM-resident input, local storage input and compressed input (including decompression when part of the task); never compare different input conditions as if equal.
- A single-core baseline, plus separately labeled parallel tests if explored.
- Measured cycles/inference and throughput where meaningful, profiling breakdown, and a verified/unverified parity comparison.
- A clear result matrix: C and verified checker; small examples, representative library traces, unpruned/pruned FLT when available; accepted theorem, timing, memory, success/failure.
- Results for the existing trace format before introducing changes. If a smaller certificate or a different calculus is used, report that as a separate benchmark with its own soundness justification.

Reported FLT baseline of about 140 s is a starting point, not measured here. Matching or exceeding C performance is a primary research goal; sub-second verification, on fixed hardware and with **all dependencies checked rather than trusted caches**, is the longer-term challenge. Consider ingestion and memory bandwidth (the reported pruned trace is around 3.65 GB) as well as instruction execution. More compact certificates or a stronger verified calculus are potential routes to much larger gains.

## F. Deliverables and acceptance criteria

Produce a coherent, self-contained project tree (adapt names to the existing repository rather than creating duplicate projects):

```text
README.md                 Setup, reproducible commands, actual status
DESIGN.md                 Route choice, semantics, invariants, design decisions
SOUNDNESS.md              Main theorem(s), exact scope, trust assumptions, gaps
src/                     Implementation, selected language / machine code
proof/                   Mechanized definitions, proofs, machine-code connection
tests/                   Positive, adversarial and differential tests
benchmark/               Harness, inputs or fetch instructions, pinned hashes
RESULTS.md                Measured results, hardware and caveats
NEXT_STEPS.md             Outstanding work, blockers, and prioritized optimizations
```

A strong final delivery includes:

- A working machine-code-verified checker accepting actual HOLTrace certificates.
- A checker soundness theorem for arbitrary untrusted input, with no admissions, linked to the exact benchmarked binary and approved foundations.
- Demonstrated checking of the full FLT trace if feasible with the available environment.
- Reproducible proof and executable builds; meaningful positive and negative tests; a same-hardware comparison to C.
- Transparent statement of all gaps, e.g. unsupported operations, external I/O assumptions, incomplete proofs, resource limits or unmeasured performance. A measured speed gain without a proof, or a proof for a reference function without a connection to the deployed binary, is an intermediate milestone only.

Do not claim performance parity, Candle-level soundness, full trace coverage, or sub-second performance until the corresponding evidence exists. If proof scripts do not check, state that explicitly. Keep actual progress in version control and checkpoints, with instructions sufficient for another worker to continue.

## G. Suggested first sprint

The highest-value first deliverable is a verified vertical slice: choose Pancake or Harrison's framework, reproduce the native baseline on accessible traces, implement a small native HOLTrace parser and checker with explicit allowed axioms and goal checking, and obtain a real machine-code soundness theorem. Then extend the supported instruction inventory, profiling and optimizing as you go, toward the full FLT benchmark.

The associated conversation transcript explains the motivation and discussion of prediction markets, but the research and software deliverable above is the task. Do not create markets or initiate external contacts unless the project owner separately requests those actions.
