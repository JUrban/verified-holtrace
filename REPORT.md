# Checking a HOLTrace proof of Fermat’s Last Theorem with verified x86-64 code

Technical report on [verified-holtrace at d36fbde](https://github.com/JUrban/verified-holtrace/tree/d36fbdea4fd734fb7b7f836330fcadb82345d958).
The executable is `build/typed-wide` in `fermat` mode. The associated
HOL Light theorem is [HT_TYPED_MACHINE](proof/typed_assembly.ml).

## Result

A single x86-64 core checked a native, pruned HOLTrace certificate of
109,639,392 claims in a median of **136.70 seconds** over six runs.
The checker also accepted the unpruned file with 207,386,250 claims.
A proof in HOL Light covers the 25,981 bytes of machine code from
entry at `ht_inference` to return. For any input satisfying the memory
contract, a return value of 1 implies a derivation with no hypotheses
of this [fixed statement](proof/plain_fermat.ml).

```ocaml
!(n:num) (x:num) (y:num) (z:num).
  3 <= n /\ ~(x = 0) /\ ~(y = 0) /\ ~(z = 0)
  ==> ~(x EXP n + y EXP n = z EXP n)
```

The result is syntactic derivability in an explicitly defined HOL calculus.
The allowed axioms are eta, choice and infinity. The development does
not establish model existence for the extended theory. The C launcher
and the operating system remain outside the machine theorem.

## From bytes to a derivation

[HT_TYPED_MACHINE](proof/typed_assembly.ml) has the following form, with
layout parameters and saved registers abbreviated. The quantifiers
include the actual input bytes `bs`. The two alternatives cover rejection
and acceptance.

```text
ht_typed_layout ...
==> hoare x86 (ht_td_startup ... bs ...)
      (\s. ht_drive_return ... (read RAX s) s /\
           (read RAX s = word 0 \/
            read RAX s = word 1 /\
            ?ds. ht_flt_check (MAP val bs) = SOME ds /\
                 ht_pflt_result (MAP ht_translate ds)))
```

The [reference checker](proof/full_fermat.ml) returns the history `ds`.
[HT_FLT_CHECK_PLAIN](proof/plain_fermat.ml) relates it to a calculus with
explicit type applications. The result requires a well-formed theory,
all 26 prescribed declarations, a closed Boolean goal and a derivation
of that goal in the theory. The [independent specification](proof/fermat_goal.ml)
fixes 22 constant equations and the types `prod` and `num` for the
statement, plus `ONE_ONE` and `ONTO` for the axiom policy. Fresh auxiliary
definitions and subset types must pass the theory rules. A subset type
needs a checked nonemptiness witness. The trace cannot select its own
axioms by naming a theorem.

The machine proof maintains a correspondence between consumed records
and the reference state. ID decoding checks bounds before lookup. The
checker interns named terms and uses locally nameless projections for
alpha-equivalence, including capture-avoiding comparisons for term and
type substitution. It checks hypothesis sets in both directions. Sharing
uses exact keys even when hashes collide. The checker validates each
claim before making it available to later inferences. At EOF it checks
that no request remains, all required declarations have been matched
and the final sequent has the specified conclusion and no hypotheses.
[The composition proof](SOUNDNESS.md#composition-of-the-typed-driver)
covers all handlers. Neither a producer verdict nor a segment import
is a premise.

The theorem permits rejection. Exact names in the declaration checks,
finite capacities and a limit of 2^26 visits in the type-instantiation
matcher can exclude valid traces. Other launcher modes have different
targets. The theorem here concerns the Fermat call.

## What must be trusted

The proof relies on HOL Light, OCaml and the correspondence of the
pinned s2n-bignum x86 model with the processor. The caller must load
the verified bytes and supply the specified stack, memory regions,
initial tables, goal, axioms and declaration vectors. The file must
remain accessible and unchanged. The caller proposes names for the
declaration manifest. The machine code validates those proposals.
Reporting the returned bit and handling OS failures are external.

A [GDB regression](tests/entry.py) stopped the linked executable at
the first checked instruction. It compared code, input, tables and
vectors and checked 59 disjoint ranges on both files. This is evidence
about two launches. See the [trust boundary](SOUNDNESS.md#fermat-trust-boundary)
for the remaining obligations. Artifact hashes identify the builds
and play no role in the logical derivation.

## Experiment

The [20 upstream segments](benchmark/segments-20.json) were joined
into one native file by resolving references to earlier claims. Pruning
retained the proof of the requested target. Neither transformation
needs to be trusted for soundness. A [separate HOL Light replay](RESULTS.md#independent-kernel-replay-of-the-pruned-file)
checked every pruned claim without imports and confirmed the same
closed goal and unchanged axioms.

The [six-order experiment](benchmark/triples.json) used one logical CPU
(17) of an Intel Xeon Platinum 8173M. Each group ran three fresh processes
in one of the six possible orders on the same warm 3,915,837,298-byte
file. Elapsed time includes startup, input access and exit. Long proof
jobs were paused. The C reference reads stdin and accepts supplied
axiom lines. The two x86 checkers also enforce the fixed goal, axioms and
declaration policy. All 18 processes accepted.

| Checker | Median wall time | Range in seconds | Peak RSS in KiB | Machine proof for this call |
|---|---:|---:|---:|---|
| Bernstein’s `holtrace-verify`, 20261122 | 127.227 s | 126.277–129.222 | 23,052,332 | No |
| `typed-wide` | 136.700 s | 136.172–140.015 | 22,097,236 | Yes |
| Experimental `typed-filter` | 110.457 s | 109.731–110.832 | 22,097,236 | No |

Taking the median of within-group time ratios, the verified section
took **7.59% longer** than C. The experimental version took 13.18% less
time than C by avoiding some unnecessary hash-chain reads. Its different
instructions require a separate proof. The data support no claim of
a speed record across machines.

## Reproduction

Use the [tested toolchain](README.md#reproduce) and [locked sources](README.md#source-lock).
Choose available CPUs, keep timing runs on one core, and allow space
for the [full trace pipeline](README.md#fermat). Proof generation and
HOL replay are separate from timed checking.

```bash
set -e
git clone https://github.com/JUrban/verified-holtrace.git
cd verified-holtrace
git checkout --detach d36fbdea4fd734fb7b7f836330fcadb82345d958
make setup
make prove-typed
objcopy -O binary -j .ht_inference build/typed-wide build/extracted.bin
cmp build/extracted.bin build/typed-wide.bin
sha256sum build/typed-wide{,.bin,.classes}
make fermat > build/fermat.log 2>&1
CPU=18 make join-fermat
CPU=18 make prune-fermat
sha256sum build/fermat-pruned.50
taskset -c 17 python3 tests/entry.py build/typed-wide build/fermat-pruned.50
taskset -c 17 build/typed-wide fermat build/fermat-pruned.50
CPU=17 make bench-triples
```

Require successful commands, `TYPED_CHECKED` in the fresh proof log,
`ENTRY_CHECKED` for the launcher test, and `accepted fermat statement
with 26 declaration checks` for the checker. The [proof script](scripts/prove.sh)
rejects load failures and checks the axioms, theorem closure and checker
bytes. For the independent kernel replay run `make replay` followed by
`CPU=18 make replay-single`. No checkpoint is required.
[Two clean replays](RESULTS.md#clean-machine-proof-replay) passed on the
same host, including one from a fresh public clone at this revision.
All three program artifacts below matched byte for byte.

| Artifact | SHA-256 |
|---|---|
| Pruned input | `6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36` |
| `.ht_inference` | `7ea120b8a9addc1c5ee13081eeecec077ba4452849c371617237c17ccf86639a` |
| `.ht_classes` | `201f78132d1c709950194015c2cd47a0a29baa065579700f5a030cb8937b02b6` |
| ELF including launcher | `e35ad007df1b40aa66ea23068e595521696d37fa50605e9bbb4f920cb440bfd5` |
