# How the verified checker works

There are two proofs here. The **Fermat certificate** gives a sequence of
logical steps. The **checker proof** explains why a successful run of
particular x86-64 instructions establishes the requested theorem. You
can [run the first check](README.md#try-it-yourself) without rebuilding
the second proof.

## A proof you can read in full

Here is a complete HOLTrace 1 file for the claim that a Boolean variable
`p` equals itself. It uses just one inference, reflexivity.

```text
HOLTrace 1
b0bool
b2!!fun
b2@!fun
c!=
d#p
e@@!
e#!@
R#
t!
/!EXAMPLE
```

Read references backwards within each table. `!` means the most recent
entry, `@` the second most recent, and `#` the third. The type, term and
theorem tables each have their own count.

| Lines | What the reader learns |
|---|---|
| `b0bool`, `b2!!fun`, `b2@!fun` | The types `bool`, `bool → bool` and `bool → (bool → bool)`. |
| `c!=`, `d#p` | Equality at the last type, then a variable `p` of type `bool`. |
| `e@@!`, `e#!@` | Apply equality to `p`, then apply that function to `p`. The newest term is now `p = p`. |
| `R#` | Request reflexivity on `p`. It is now three terms back. |
| `t!` | Claim the newest term with no assumptions. The checker compares it with the requested inference before saving it. |
| `/!EXAMPLE` | Give the newest theorem a name. |

Bernstein’s C checker accepts these 68 bytes, including the final newline.
Run the same proof with `fermat` and the result is rejection. Even renaming
`EXAMPLE` to `FERMAT_LAST_THEOREM` cannot change what was proved.

For a small positive test of the x86 program, run
`build/verified-holtrace box tests/box.50` after `make checker`. This
[fixture](tests/box.50) also defines a new type and proves the two laws
relating it to its representation. The [format guide](DESIGN.md#file-semantics)
explains all the record tags.

## How the caller specifies Fermat

A [task](proof/typed_task.ml) gives the checker a closed Boolean statement,
three permitted axiom statements and a list of declarations to require.
The proof file cannot select its own task. For `fermat` the caller asks
for the following [statement](proof/plain_fermat.ml#L37).

> For natural numbers n, x, y and z, if n is at least 3 and x, y and z
> are nonzero, then xⁿ + yⁿ ≠ zⁿ.

Recognizing the spelling of `+` would leave open what addition means.
The task therefore fixes the definitions the statement and axioms
depend on. Its [26 requirements](SOUNDNESS.md#the-required-fermat-declarations)
cover 22 constant definitions under the statement, the types `prod` and
`num`, and `ONE_ONE` and `ONTO` for the axiom of infinity. The three
allowed axioms are eta, choice and infinity.

The file can introduce other fresh constants and types. Each must pass
the [theory rules](proof/plain_theory.ml). For example, to make a new
type out of the values satisfying a predicate, the proof must first
establish a witness with no assumptions. The checker also validates
the proposed abstraction and representation laws. A declaration supplied
by the caller for comparison never becomes a theorem just by being there.

For a statement of your own, a [second file](GOALS.md) lists the goals and
their definitions, and the caller builds the task from it.

## The machine theorem, line by line

[HT_START_TASK_MACHINE](proof/startup_machine.ml#L14) is the result for
the published image. Here it is with the address, storage and register
arguments abbreviated. `job` is a task, `bs` is a list of input bytes,
`s` is a processor state and `ds` is the history of checked declarations.

```text
!job ... bs ...
  ht_start_layout job ... bs ...
  ==> hoare x86 (ht_start_entry job ... bs ...)
       (\s. ht_drive_return ... (read RAX s) s /\
            (read RAX s = word 0 \/
             read RAX s = word 1 /\
             ?ds. ht_task_check job (MAP val bs) = SOME ds /\
                  ht_task_result job (MAP ht_translate ds)))
```

1. **`!job ... bs`** quantifies over every task and input, including
   malformed data. It requires no proof that an input parses.
2. **`ht_start_layout` and [`ht_start_entry`](proof/startup_entry.ml#L51)**
   describe a valid call. The right bytes and task vectors must be in
   memory. The caller must supply the stack, return address, zeroed
   dictionary heads, capacities and separate memory areas.
3. **[`hoare`](https://github.com/awslabs/s2n-bignum/blob/662afc22c16f59e8c75d58b126958dc07be496a3/common/relational.ml#L1210-L1211)**
   uses [`eventually`](https://github.com/awslabs/s2n-bignum/blob/662afc22c16f59e8c75d58b126958dc07be496a3/common/relational.ml#L1070-L1077).
   Until the return condition holds, a next step must exist and every
   possible next state must itself eventually reach that condition.
   This inductive definition rules out a stuck state or an infinite path
   before return. It gives termination in the model, with no time bound.
4. **[`ht_drive_return`](proof/drive.ml#L152)** sets the instruction
   pointer to the caller’s return address, advances the stack pointer
   past the return slot and restores RBX, R12 and R13.
5. **`RAX = 0`** leaves the mathematical question open. A valid proof
   can exceed a limit. **`RAX = 1`** requires both remaining clauses.
6. **[`ht_task_check`](proof/typed_requirements.ml#L51)** says that the
   functional checker accepted these bytes and obtained history `ds`.
   The final claim has empty hypotheses and equals the requested goal.
7. **[`ht_task_result`](proof/typed_requirements.ml#L69)** says the
   translated history is a well-formed theory with the required
   declarations, and the closed Boolean goal has a derivation there
   from the allowed axioms with no outstanding assumptions. For general
   type definitions the comparison omits the display name. The
   [Fermat instance](proof/typed_pins.ml) also recovers the names of the
   two required types from their reserved indices.

[HT_START_MACHINE](proof/startup_machine.ml#L29) gives the specific
Fermat result. This is a derivation in a formal calculus. A
[separate corollary](SOUNDNESS.md#fermat-in-host-arithmetic) connects
that calculus to HOL Light’s own natural numbers. It assumes a suitable
universe containing a small infinite domain. The derivation result
and the check you run need no such extra assumption.

## How the proof fits together

For a guided tour of the proof files, with links to each definition and
theorem, read the companion guide in Appendix A of the
[extended paper](paper/itp/extended/paper.pdf).

* **Logic.** The [direct calculus](proof/plain_derivation.ml) defines what
  counts as a derivation. The [translation](proof/type_translation.ml)
  connects the internal encoding of type operators to this calculus.
  [HT_TASK_PLAIN](proof/typed_requirements.ml) derives the logical result
  from successful functional checking.
* **File processing.** The [reference state](proof/full_stream.ml) holds
  the checked theory, tables, theorem archive, labels and a pending
  inference. A [claim](proof/full_claim.ml) can enter the archive only
  once the required check succeeds. At end of file the machine verifies
  that the last claim matches the goal, the declaration list is complete
  and no request remains.
* **Memory and instructions.** The [driver proof](SOUNDNESS.md#composition-of-the-typed-driver)
  relates the machine state after each record to the reference state.
  Each handler rejects or preserves that relationship as it advances.
  The loop proof counts down the remaining bytes. The
  [assembly proof](proof/typed_assembly.ml#L128) discharges the handler
  obligations, and the [startup proof](proof/startup_machine.ml) adds
  initialization and checks the linked image.

The proof covers 515 bytes of data, a 125-byte initializer and a
25,981-byte checker body. It starts at the initializer. The external
[launcher](src/typed_launch.c) maps the file, prepares memory, proposes
declaration names and reports the result. The checker validates the
proposals. See [what the caller must get right](SOUNDNESS.md#fermat-trust-boundary).

## Where the time goes

A proof can use the same expression thousands of times. The checker
stores each distinct key once and lets many references point to it.
A [dictionary lookup](proof/compact.ml) can quickly rule out impossible
matches. It still compares full keys on a potential hit. A hash collision
cannot turn one expression into another.

Bound variable names complicate equality. For example, `λx. x` and
`λy. y` have the same meaning. The checker retains the original named
terms and also builds [comparison forms](proof/local.ml) that identify
bound variables by their distance from a binder. Those forms let it
compare hypotheses as sets up to renaming and check substitutions
without choosing fresh names for the result. Some paths, including
the final goal check, require exact agreement.

The checker also keeps a 32-bit summary of which free variables could
occur inside an expression. A clear bit lets a binder skip the whole
expression. Two variables sharing a bit can force extra work. By
[placing frequently conflicting variables in different slots](CHALLENGE.md#variable-placement),
the producer cut visits inside that routine from 225.6 million to
159.3 million at the same claim count. That **29.4%** measures visits.

## Why the shorter proof works

[Sharing and pruning](benchmark/REDUCTIONS.md) remove repeated work.
A mathematical change saved another 16.55 million claims. In
[62 norm calculations](CHALLENGE.md#reproving-the-cyclotomic-norms),
the proof already had enough information to derive `x¹³ = 1`. Reducing
powers after each multiplication kept intermediate polynomials small.
The resulting proof includes the steps justifying those reductions.

The producer then [learned and reused lemmas](CHALLENGE.md#learning-lemmas-from-repeated-proofs)
and pruned the result again. All told, the number of claims fell from
109,639,392 to 52,629,113. The [timing study](CHALLENGE.md#the-30-second-run)
measures the combined effect of shortening the proof and changing
variable placement. Both files go through the same verified instructions.
