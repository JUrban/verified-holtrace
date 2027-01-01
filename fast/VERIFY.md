# Suggestions for a verified version

For Astra, and for discussion. Nothing here has been started, and no part of the
checker in this directory has been proved. `FORMAT.md` has the format and the
informal argument. The proofs, and the choices, are Astra's.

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
bytes, sets of hypotheses. Each array only grows, apart from the reset.

**3. The machine code.** As now, with the s2n-bignum model.

## What the machine version must do and this one does not

* **Bound the recursion.** Here a term that is too deep crashes the program. A proof
  needs a depth counter with a refusal, or a stack of its own with a bound.
* **Return instead of ending the process** when it refuses.
* **Say what memory it needs.** The sizes are in the header of the file, but the number
  of nodes is only known at the end. A limit in the header, checked when a node is
  made, would do.
* Check the section bounds before each read, or keep the 16 spare words at the end as
  a condition that is checked once, as here.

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
| TDEF2 kind 1 (`abs` after `rep`), if a proof does not use it | none |

The slow lemma step (LEMS) is needed: 65,000 steps of FLT rename a bound variable. It
could be replaced by a plain INST with all results given, and separate EQ_MP and
PROVE_HYP steps, which may be easier to prove first.

## A possible order

1. The abstract kernel and its soundness, for all steps but the two lemma steps.
2. The substitution lemma, then LEM and LEMS.
3. Run the abstract kernel on `prime.ls`, to see that it accepts a real proof.
4. The layout, and then the code, one step at a time. `attack.py` and the damaged
   copies (`tests.py`) can test each version before it is proved.

## Questions

* Is recursion acceptable in the machine proofs, or is a work list better? On the Xeon
  a work list took 7.5 G cycles where recursion took 5.8 G.
* Should the goals file be read in the binary format too, by the same code, as the
  other readers do with text?
* Could the abstract kernel be shared with Hanno, who plans to verify a checker for a
  compact format on AArch64?
