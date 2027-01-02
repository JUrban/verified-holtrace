# Suggestions for a verified version

For Astra, and for discussion. Nothing here has been started, and no part of the
checker in this directory has been proved. `FORMAT.md` has the format and the
informal argument. The proofs, and the choices, are Astra's.

**State on 2 January 2027.** The rules and the file format have not changed since
d2be544, and the holes found after that were not in the rules. So the proof can start,
best with layer 1. The newest code (ac1df24, how the file is read) was
reviewed, and nothing was found. A proof is about its own program, so a later repair of the C code costs proof work only if it
changes the rules, the format or the layout that the proof uses.

Eight holes were found and fixed, listed in `REPORT-2.md`. What they say for a proof:

| Hole | Where a proof meets it |
|---|---|
| a result of a comparison was not used; a constant kept its type; steps after the end; a type operator without definition | layer 1: each is a missing premise of a rule |
| a 32-bit counter of binders wrapped; names beyond 27 bits looked the same | layer 2: numbers must fit |
| a file could name node 0, which means "no right side" | layer 2: how values are represented |
| the file changed while it was read | outside: the theorem is about one sequence of bytes |

A third reader wrote a checker of their own for single steps (`oracle/`), with the plain HOL rules on
terms without bound names, and found every step right that the kernel accepted from a file
that stays as it is. So the rules seem right, but
that is testing and not a proof.

## What could be the theorem

The same kind as [HT_TYPED_MACHINE](../proof/typed_assembly.ml): for all bytes of the
file and the goals file, the machine code returns, and if it returns 1 then the
requested sequent has a derivation from the three axioms, over the definitions of
the goals file. The translation of terms, types, sequents and histories of
definitions can stay as it is. The layer below it changes.

## What gets easier, and what is new

| Gone | New |
|---|---|
| hash tables, probing and their invariants | a partial map from numbers to terms, with two areas |
| reading text | fixed-width words |
| the comparison with claims | none in the file: the kernel computes every result |
| one inference at a time | the lemma step: INST, several PROVE_HYP and an EQ_MP at once |
| | recursion over terms, so a stack |
| | filters: sets of bits that include the free variables |

## Three layers

**1. An abstract kernel in HOL.** The state maps node numbers to terms and theorem
numbers to sequents. Each step is a partial function on states, and keeps "each
sequent is derivable". Here the filters are just some superset and the hints an
arbitrary stream, so the difficult mathematics is free of bits and addresses:

* *Substitution.* A walk fixes values for variables and never changes them. If no
  binder that was passed is replaced or is free in another value, then replacing
  without renaming gives the instance, up to bound names. This is the centre of the
  proof. `walkin` and `buildin` are two uses of the same lemma: compare and construct.
* *The mask.* A variable with its bit outside the mask stays; two variables with the
  same bit are both in it or both outside. So the replaced set is a union of classes,
  and a variable in the mask without a value gets itself.
* *Filters.* Keeping a bit is always right. Removing it at a binder needs "no other
  free variable has it", or "an instance has only free variables of the pattern and
  the values".
* *Reset.* Something persistent refers only to persistent things. So a reset is the
  restriction of both maps.
* *Order.* Strictly increasing tables have no entry twice. Hence different numbers of
  types and variables are different types and variables, the only place where
  "different" is used to accept.

**2. The data layout.** Nodes of 16 bytes, types in a separate array, theorems of 16
bytes, sets of hypotheses. Each array only grows, apart from the reset. *This layer is not
routine: three holes were here.* It needs one more invariant, "every stored number
fits": a name in 27 bits, a node in 27, twice a name in 32, each place inside its array.
`FORMAT.md` has the list under "Limits". Suggestions:

* Let the abstract kernel use unbounded numbers, and a plain set for the binders that were
  passed. Then the limits appear only in the step from layer 1 to 2, where each one
  becomes a proof obligation that cannot be forgotten.
* Terms share subterms, so **the number of visits is not bounded by the size of the file**:
  2 KB can give 2^32 visits. Any counter of visits must stop at a limit or refuse. The same
  holds for a step counter in the proof that the program returns: use the order in which
  nodes are made, not their number.
* Do not use a value as a mark that a file can also write, such as 0 for "no right side".
  In the abstract kernel a theorem is `t` or `l = r`, two constructors.
* Refuse at the limit, where the number is made, rather than test for it later. One
  hole was a later test of a number that had wrapped by then.

**3. The machine code.** As now, with the s2n-bignum model.

## What the machine version must do and this one does not

* **Bound the recursion.** Here a term that is too deep crashes the program at a guard
  page below the stack, which was missing until 934d5c8. A proof needs a depth counter with
  a refusal, or a stack of its own with a bound.
* **Return instead of ending the process** when it refuses.
* **Say what memory it needs.** The sizes are in the header of the file, but the number
  of nodes is only known at the end. A limit in the header, checked when a node is
  made, would do.
* **Work on bytes that nobody else can change.** The theorem should say that the bytes are in
  memory of the program, and the C program around it must read them there, not `mmap` the
  file. Here each byte is read once, and the steps go through a window, as copying
  everything costs 5 to 8%. A proof is simpler with the whole file in memory.
* Check the section bounds before each read. Here a step may read up to 64 words behind the
  end, in memory of the program, and is refused after it.

## What can be left out at first

Each is an optimization with no effect on what is accepted, except where noted. The
costs were measured on the FLT proof at the time each was added.

| Part | Time without it |
|---|---|
| prefetch lists | about 5% more |
| one copy of the lemma step for each shape | about 3.5% more |
| the quick walk for type instances (`twalk`) | 1.5 to 2% more |
| the flag that keeps a filter bit | about 3.5% more |
| huge pages | about 6% more |
| the window for the steps, if the whole file is copied | 3 to 6% more, and 0.2 GB of memory |
| TDEF2 kind 1 (`abs` after `rep`), if a proof does not use it | none |

The slow lemma step (LEMS) is needed: 65,000 steps of FLT rename a bound variable. It
could be replaced by a plain INST with all results given, and separate EQ_MP and
PROVE_HYP steps, which may be easier to prove first.

## A possible order

1. The abstract kernel and its soundness, for all steps but the two lemma steps.
2. The substitution lemma, then LEM and LEMS.
3. Run the abstract kernel on `prime.ls`, to see that it accepts a real proof.
4. The layout, and then the code, one step at a time. `attack.py` and the damaged
   copies (`tests.py`) can test each version before it is proved. `attack.py` has a
   small file for each hole except the last, and `model/race.py` has that one. `model/fuzz.c`
   evaluates theorems in finite models after random steps, and can be used for a new kernel. Random damage found none of the holes
   in the kernel, so it is no replacement for a reading.

## Questions

* Is recursion acceptable in the machine proofs, or is a work list better? On the Xeon
  a work list took 7.5 G cycles where recursion took 5.8 G.
* Should the goals file be read in the binary format too, by the same code, as the
  other readers do with text?
* Could the abstract kernel be shared with Hanno, who plans to verify a checker for a
  compact format on AArch64?
