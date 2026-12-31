# Can we skip the proofs in the goals file?

Yes, if the question is whether the **other files prove the requested
statements**. Use `holtrace-statements` for that question. Use
[`holtrace-goals`](MANY.md) when you also want the goals file checked
as a derivation with its own postulates. The two commands have different
success conditions. Neither retries on rejection.

On x86-64 Linux, from a checkout of `main` with the
[checker build tools](README.md#try-it-yourself), run

```sh
make holtrace-statements
build/holtrace-statements --expect 2 tests/goals.50 tests/truth.50
build/holtrace-statements --stream --expect 1 tests/pack-goals.50 tests/pack-pruned.50
build/holtrace-statements --expect 2 tests/request-{goals,first,next}.50
```

The last example uses Bash brace expansion and two linked proof files.
For your own files use `build/holtrace-statements goals.50 proof.50`.
Keep `holtrace-goals-search` next to the executable. Use `--expect N`
when you know how many requests there should be. An empty specification
with just the header legitimately asks for zero.

## What changes?

Each nonstandard `X` line requests the term at its operand, in the
archive at that line. A second occurrence counts again. Labels, the
following `t` and the search program have no say in that interpretation.

| In the first file | What the statements reader does |
|---|---|
| Header and records | Check byte framing, reject empty records and unknown tags. |
| Types and terms | Resolve references and build the two archives. Check each application equation at insertion. A child already in the archive needs no new recursive type check. |
| `C`, `A` and `D` | Read the declarations and companion references. Check the signature, including freshness, scope and typing of definition bodies and subset predicates. |
| `X` | Decode every operand. Exclude exactly the [three standard axioms](proof/fermat_goal.ml) by the existing policy. |
| Ten inference tags, `t` and `/` | Skip their payloads. Count `t` slots so an `A` witness index must still be in range. Store no theorem bodies or labels. |

In particular a false proof of inhabitation in the first file supplies
**no witness** in the second. A goals-only type may have no witness at
all. A proof that uses it must introduce it with a checked witness and
agree on the definition. A proof receives no theorems from the goals
archive. All proof files retain their inference checks, including claims
after the last answer. In general mode later proofs can use checked
exports from earlier proofs under the [linking rules](MANY.md).

The new reader makes no promise that an unused term is in scope, a
label points to a theorem, a `t` agrees with an inference, or even that
an inference is followed by a `t` in the first file. A bad record cannot
hide a later request. The untrusted streaming search may decline some
irregular inputs that the reader could handle. Saved hints let us test
the machine independently of that search.

For a concrete difference, change the reflexivity step immediately before
a type definition. The proof on the right still gives a genuine witness.

```sh
sed 's/^R#$/R!/' tests/pack-goals.50 >build/changed-goals.50
build/holtrace-statements --expect 1 build/changed-goals.50 tests/pack-pruned.50
make holtrace-goals
build/holtrace-goals --expect 1 build/changed-goals.50 tests/pack-pruned.50
```

The first command that checks the files accepts. The strict check exits
100. [Tests](tests/statements.py) also change the witness in the proof
file, which both modes of the statements checker reject. The tests cover
unproved requests after an invalid inference, repeated requests, unused
conflicting definitions, false claims late in the proof and links.

## What is the theorem?

All nine [clean HOL Light replays](benchmark/prove-statements.txt)
passed. Each took about 54 minutes on a shared host. For every choice
of stack, the eight components checked in that replay match the
corresponding bytes in the combined executable. The native tests below
also exercise the loader and the choice of stack.

The [reader proof](proof/statement_reader.ml) gives a one-way compatibility
result for all byte strings. It fixes the entire declaration and request
lists, including their order and multiplicity.

```text
HT_STATEMENT_COMPATIBLE
  !gs ds qs. ht_read_spec gs = SOME(ds,qs)
             ==> ht_read_statements gs = SOME(ds,qs)
```

The converse would be false. The strict request predicate runs the strict
reader on the prefix preceding each `X`. Merely bypassing inference checks
in the implementation could therefore make a later request disappear
from the theorem. The new predicate interprets every prefix with the
same statements reader.

The machine statement in each specialized proof tree is

```text
HT_STATEMENTS_MACHINE
  !stream pc r ra gs files.
    hoare x86 (ht_goals_flat stream pc r ra gs files)
              (ht_statements_return stream r ra gs)
```

Here `gs` and `files` are the original bytes. Under the [entry
conditions](ENTRY.md) for the corresponding image the call returns to
`ra`. A zero result is inconclusive. Success supplies the request count
plus one in `RAX` in general mode or `R12` in streaming mode, and the
following conclusion for the count.

```text
ht_statements_proved gs count <=>
    ht_statement_positions gs HAS_SIZE count /\
    ?src ds. ht_statement_language gs count src ds /\
             ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
             (!p. ht_statement_request gs p ==>
                  ht_in_language (ht_shared src ds) p /\
                  ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                              (MAP ht_translate ds) {} (ht_to_view p))
```

In words, every requested proposition has a derivation without hypotheses
in one checked theory. The three standard axioms are the only initial
postulates. The source and proof agree on shared declarations, including
those outside the requests. The existing [agreement predicate](proof/request_names.ml)
allows an injective renaming of generated type-variable names, fixing
other names. Only the proof side needs to justify building the theory.

For an audit, read these pieces in order.

1. [`ht_statement_step`, `ht_statement_fold` and the compatibility proof](proof/statement_reader.ml),
   with [`ht_ask`](proof/request_reader.ml) and [`ht_signature`](proof/type_context.ml).
2. The [indexed implementation](proof/statement_table.ml), with the
   [archive operations](proof/reader_table.ml). An induction relates
   its transitions to the list specification.
3. [`scripts/statements.py`](scripts/statements.py) instantiates the
   [request](proof/two_files.ml), [count](proof/request_count.ml),
   [answer](proof/request_answer.ml) and [machine](proof/goals_flat.ml)
   proofs in a private tree. It replaces the goals half of the indexed
   reader. The proof-file transition stays in place. HOL Light checks
   the resulting proofs and the generated programs against
   [the general table](src/statement_general.inc) and
   [the streaming table](src/statements.inc).
4. The C loader selects an image and supplies the layout, immutable
   files and tables. It reports the result. Those duties, the search
   process boundary and the [usual platform assumptions](ENTRY.md)
   remain outside the machine theorem. The loader never decides which
   `X` records count, or whether an answer or declaration agrees.

## How do the limits work?

The streaming code uses [structural termination proofs](LIMITS.md#why-do-the-walks-still-terminate)
for the six walks and has no projection budget. It can take a very long
time on highly shared terms. Use an external timeout if appropriate.

There are nine [fixed engines](scripts/statement_stacks.py) in one
executable. The [selector](src/statement_stack.h) reads the soft Linux
`RLIMIT_STACK` at run time, choosing the largest workspace that fits.
The code contains fixed stack displacements. The loader never patches
them. Each alternative has its own machine theorem. All share a single
97 MiB private reservation independent of the C stack. A call needs 48 bytes
per binder frame plus 600 bytes including the adapter. Other walks reuse
the area differently.

| `ulimit -s` in KiB | Binder frames |
|---:|---:|
| 512 | 10,240 |
| 1,024 | 21,504 |
| 2,048 | 43,008 |
| 4,096 | 87,040 |
| 8,192 | 174,080 |
| 16,384 | 349,184 |
| 32,768 | 698,368 |
| 65,536 | 1,397,760 |
| unlimited | 2,097,152 |

The table shows examples. For intermediate limits use the exact byte
formula. Below the smallest workspace streaming declines the call.
Above the largest, further increases have no effect. Use `--diagnose`
to see the choice. Small proofs normally use general mode, which has
no separate streaming work stack.

**One step counter remains.** Both modes use a virtual machine for
reading the specification. General mode also uses it for the proofs.
Its termination proof uses [finite fuel](proof/rq_loop.ml). The new
loader defaults to `2^64 − 1` instructions and accepts a smaller
`--ticks N` for testing or resource control. This is a finite bound.
Removing it would require a termination argument for the compiled
reader program itself. The [reader arena](MANY.md#which-files-fit)
and table limits also remain. `--mib N` overrides the arena allowance.
A timeout, resource rejection or failure to find hints settles no
mathematical question.

## What did skipping steps save?

These are [complete checks on one core](benchmark/statements.txt)
including automatic search. Each row used the same two files for both
commands. The strict and statements commands also differ in work stack
and visit limits. The log includes a control with the same proof engine.

| Goals file | Strict | Statements | Peak RSS, strict → statements |
|---|---:|---:|---:|
| Bernstein's INT_NEG_0, 2.12 MB | 12.69–12.71 s | 3.43 s | 1.73 → 0.34 GiB |
| Full library, 37.50 MB, four requests | 238.14 s | 63.13 s | 28.54 → 5.75 GiB |

On INT_NEG_0 the VM allocated 306 MB of pairs, down from 1.80 GB.
The reader still frames every line and builds all types and terms.
On an 82.07 MB unpruned export the full check still took 137.59 s
and 12.42 GiB. Pruning can remain worthwhile.

## How do I reproduce the checks?

```sh
make test-holtrace-statements
python3 scripts/statement_stacks.py
python3 tests/goals-entry.py --statements --coin
```

The test target includes the last two checks. They can also run on an
existing build with the test dependencies. The ELF audit checks both
programs and all nine calls, continuations and engine hashes. The
[GDB test](tests/goals-entry.py) checks one actual entry and return in
each mode. Change the soft limit in a subshell to exercise another choice.

For a clean proof with the [HOL Light build dependencies](REPRODUCE.md#build-and-prove-the-checker),
use one of the following after `make setup`.

```sh
make prove-holtrace-statements
make prove-holtrace-statements STATEMENT_FRAMES=2097152
make prove-holtrace-statements-all
```

The first replays the 8 MiB choice. The second selects the largest.
The third runs all nine in sequence. Replays install individually named
fixed builds and leave the runtime selector alone. The proof build's
standalone routine tests need a sufficient hard stack limit, up to 98 MiB
for the largest variant. The ordinary build and checker do not require
that setting.
