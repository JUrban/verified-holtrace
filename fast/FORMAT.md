# The binary proof format and why the kernel is sound

Nothing here has been proved in HOL Light. This is the argument I checked the
code against (`kern.h` the steps, `kdefs.h` rare steps and tables, `goal.h` the
statement). The format may still change.

## The idea

The converter may be wrong in any way. It tells the kernel where things are;
the kernel only compares. So there is no hash table and no search.

## The file

Sixteen 32-bit words, then eight sections, each padded to 64 bits:

| Section | Content |
|---|---|
| names | length, number of arguments + 1 if it is a type operator, number of its definition |
| types | operator (2 × name, + 1 for a type variable) and arguments |
| variables | name, type, filter bit |
| strings | the texts of the names |
| steps | 32-bit words; the low 5 bits of the first word of a step are its kind |
| references | nodes that results already have, in the order the kernel needs them |
| hints | 2 bits for each node of a result: 0 new, 1 new and persistent, 2 or 3 existing |
| prefetch | lists of cache lines; no effect on the verdict |

## State

* **Node**: kind, two children, type, and `bl`, a set of up to 64 filter bits.
* **Theorem**: `l`, `r`, hypotheses. It means `H |- l = r`, or `H |- l` if `r` is 0.
* **Nursery and persistent area**, both for nodes, theorems and sets of
  hypotheses. `RESET` empties the nursery.

## Invariants

1. Each node that can be named (below the current ends) is a well-typed term
   built from earlier nodes. A node is never changed while it can be named.
2. A persistent node, set or theorem refers only to persistent ones. So after
   `RESET` nothing that can be named refers to the nursery. Checked in `mk`,
   `newthm`, `wend`, `psets`.
3. Two types with different numbers are different, and two variables with
   different nodes are different (in name or type). The names are strictly
   increasing as strings, after six fixed ones; the types are strictly
   increasing by (greatest argument, operator, arguments), which puts arguments
   first; the variables by (number of the last definition their type needs,
   type, name). So no entry can come twice.
4. Equal node numbers mean equal terms. *Different* numbers may also mean
   equal terms (a compound term or a constant can be stored twice). The kernel
   uses "different" only to refuse, except for variables, where 3 holds.
5. `bl` of a node has the bits of all its free variables, and maybe more.
   A bit may always stay. At a binder it is taken away only if a walk found no
   other free variable with it (`kother`), or if the instantiated pattern and the
   values do not have it (`buildin`: free variables of an instance are free in the
   pattern or in a value). Several variables can share a bit; nothing depends on
   which ones do.
6. Every stored theorem follows from the axioms of HOL Light's logic, the
   axioms in `KAX`, and the definitions.

## Steps

Node 0 does not exist: a theorem has 0 as its right side if it is no equation. So each
reference to a node that comes from the file is tested to be one that exists, and not 0.

`COMB ABS CONST` store a node after checking its type; a constant must be
defined and its type an instance of its generic type. `VARS` stores the next
variables. `REFL ASM BETA EQ FUN TRANS DED` are REFL, ASSUME, BETA, MK_COMB, ABS,
TRANS and DEDUCT_ANTISYM_RULE. In DED the kernel removes a hypothesis only if it
is the other conclusion, up to bound names if the file asks for that.

**LEM**: take a theorem `h1, .., hn |- c`, a substitution s, for some of the hi a
theorem `Gi |- ti`, and maybe a theorem `D |- t`.

* ti must be s(hi) up to bound names. The result has the hypotheses Gi, and
  s(hj) for the others, and the conclusion s(c): this is INST, and then
  PROVE_HYP for each i.
* With t: c must be an equation a = b after s, t must be s(a) up to bound
  names, and the conclusion is s(b): EQ_MP.

*The substitution.* The file gives a mask `BV` and some pairs. s(x) for a
variable x whose bit is in `BV` is the value in `VM`; a variable without a value
gets one when it is met first: the term it is compared with, or itself. It
never changes during the step, and the types must agree. A variable with its
bit outside `BV` stays. So s is one fixed substitution at the end of the step,
and every comparison was with respect to it.

*Skipping.* If `bl` and `BV` have no common bit, no free variable of the subterm
is replaced, and the subterm must be the same term.

*Binders.* `walkin` and `buildin` pass a binder v without renaming it. This is the
right instance if v itself is not replaced and v is not free in the value of
another variable. At the end of the step, either no binder that was passed
has a bit in `BV` or in the filter of a value, or `nocapture` checks each binder
against each value. `gwalk` has the binders that differ in a list and checks
there.

**LEMS** is the same step with all results given in full and compared by
`gwalk`. **TINST** is INST_TYPE, also with full results: each leaf of the
pattern must have its type mapped, and a variable that became equal to a
binder that it did not belong to is refused.

**DEF**: new name, closed body, no type variable that the type of the body does
not show. The body was stored before the constant exists, so it cannot
mention it. **TDEF**: a theorem `|- P w` without hypotheses, P closed, the new
type operator applied to exactly the type variables of P in increasing order,
new names. Types that need the operator cannot occur before: each type has the
number of the last definition it needs, and leaves with a greater number than
the current one are refused. **END** must be the last step, and every type
operator must be defined then.

### Words of each step

The first word is `kind + 32 x`. `t^` is a word with bit 31 set if the result is
persistent; its other bits are t. Nodes and theorems with numbers from 2^22 on
are persistent ones. Types and names are places in their tables.

| Kind | x | Further words |
|---|---|---|
| 0 COMB | n | n + 1 times: function, argument^ |
| 1 ABS | variable | body^, type (bit 31: leave the filter bit) |
| 2 CONST | name | type^ |
| 3 LEM | theorem | flags^, [mask, 2 words], pairs, hypotheses, [theorem for EQ_MP] |
| 4 LEMS | theorem | flags^, pairs, for each hypothesis: node + bit 31 if it stays, or theorem (and its conclusion as a node if it is an equation), [EQ_MP, see below], results |
| 5 EQ | theorem | theorem^ |
| 6 FUN | theorem | variable^, type (bit 31: leave the filter bits) |
| 7 TRANS | theorem | theorem^ |
| 8 DED | theorem | theorem^, first conclusion as a node, second one (bit 31: compare up to bound names) |
| 9 REFL, 10 ASM, 11 BETA | node | 0^ |
| 12 TINST | theorem | number of pairs^, pairs (type variable, type), each hypothesis, left side or conclusion, right side |
| 13 AX | node | 0^ |
| 14 DEF | name | right side |
| 15 TDEF | theorem | operator, abstraction, representation (names), new type, types of the two functions |
| 16 TDEF2 | type definition | 0 or 1 for the two theorems^, left and right side |
| 17 RESET | 0 | |
| 18 VARS | number | |
| 19 END | theorem | |

*Flags of LEM*: bits 0 to 15 the number of pairs; bits 16 to 20 the shape: 1 if
there is an EQ_MP, + 2 if there are a mask and pairs, + 4 times 0 for no
hypothesis, 1 for one that stays, 2 for one with a premise (one word, its
theorem), 3 for any number, with a word for each, all ones if it stays. The
result's nodes come from the hints and references, left side first, each
term's function before its argument.

*Flags of LEMS*: bits 0 to 15 the number of pairs, bit 29 if there is an EQ_MP.
Its words are then the theorem, and its conclusion as a node if it is an
equation. If the lemma's conclusion is an equation only after the
substitution: the theorem, the whole instance and the theorem's conclusion as nodes,
and no results.

## The statement

With `-g FILE` the kernel's result is compared with a goals file, which was made
without the proof: each definition of a constant or type in it must be the
same term in the proof, the theorem must be its last `X` and have no
hypotheses; any other `X` must be an axiom of the proof. Every axiom of the proof must be one of the three of HOL Light,
which `goal.h` contains, over constants whose definitions were compared
(`ONE_ONE` and `ONTO` with definitions in `goal.h`). Without `-g` the program
makes no claim about what was proved.

## Reading the file

Each byte of the file is read once (`kread`), into memory of the program. The tables, the
references and the hints are read whole. The steps and the prefetch lists go through a window
of 256 KB, which moves between two steps; a step that needs more makes the window longer. So
the checker judges one sequence of bytes, also if somebody changes the file during the run.
What it accepts is then about the bytes that it read. END is accepted only if no steps are
left to read.

## Limits

Every number that the kernel stores or counts must fit where it is stored, as a wrapped
number is a hole. Each of these is refused when it is exceeded: 2^26 names and variables,
2^27 types, 2^22 nodes, theorems and words of sets in the nursery, 2^27 nodes and theorems
and 2^30 words of sets in all, 2^16 hypotheses of a theorem, 2^24 arguments of types, 2^14
binders and 2^16 variables with a value in one step, 2^20 definitions, 2^12 types
defined, 2^10 type variables of a definition, 8 axioms. The stamp `KST` has 32 bits and
cannot wrap: each step that raises it has at least two of the at most 2^32 words.

## What is not covered

* The C compiler, the kernel of the operating system, the hardware.
* Running time: a bad file can take very long. Recursion has a stack of 1 GB with a guard
  below it; a file that needs more crashes the program, which is no acceptance.
* Reading past a section is tested for steps, references and hints. The lengths of lists
  are tested before reading. The few other words of a step (fewer than 64) may come from
  behind the end, where the program has memory of its own; such a step is refused after it.
  Indices of
  nodes inside the data are in range by the invariants.
