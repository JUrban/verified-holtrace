# Can the streaming checker find several different theorems?

Yes, in a single large proof. `build/requests-many` reads the raw goals
and checks the entire proof even when the last answer occurs early.
The requests may be repeated or out of order. An answer must have no
hypotheses. The final proof claim can be unrelated and can have hypotheses.

## How can I try it?

Use the [usual build tools](README.md#try-it-yourself), including a C++17
compiler. The first example asks for two equalities in reverse proof order.

```sh
make test-requests-many
python3 scripts/check-requests-image.py --many
```

With the [released proof](README.md#try-it-yourself) in place, try Fermat
and the earlier theorem `T`. Use a new directory for the optional hints.

```sh
mkdir -p build
work=$(mktemp -d build/many.XXXXXX)
cat tests/fermat-goals.50 >"$work/two.50"
printf 'b0bool\nc!T\nX!\nt!\n' >>"$work/two.50"
build/requests-many --expect 2 --save-hints "$work/answers" \
  "$work/two.50" build/fermat-sparse.50
build/requests-many --expect 2 --hints "$work/answers" \
  "$work/two.50" build/fermat-sparse.50
```

Both runs should print `accepted 2 requests`. The first searches for
candidate answers. The second skips the search and rechecks both files
from scratch. Anyone may supply hints. Never treat the creation of a
hints file as a verdict. The tool can save it before the check.
`--expect` compares the returned count with the requested number.
`--diagnose`, `--mib`, `--ticks` and `--huge-pages` work as in
[the original streaming checker](STREAM.md#why-did-it-reject).

## Why is a hint safe?

The [search](src/echo_propose.cpp) proposes an ordinary HOLTrace
appendix. Each witness says to repeat a numbered theorem with an empty
substitution (`S`), then claim its conclusion with no hypotheses (`t!`).
It redeclares the necessary syntax using negative references local to
the appendix. One fixed reflexivity at the end lets us use the published
26,621-byte engine unchanged. That last reflexivity never answers a request.

Two checks cover the same bytes. The [goals program](proof/echo_gate.ml)
reads the original specification, the boundary byte, the appendix and the
comparison words. It restricts the allowed instructions and compares
the proposed answers with the requests up to alpha and an injective
renaming of type variables. The fast engine reads the original proof and
those exact appendix bytes in one pass. It checks every step, the
declarations, the axiom policy and the fixed final reflexivity.

The [tests](tests/requests-many.py) include a proposal that tries to
prove a new reflexivity where it must repeat an earlier theorem. They
also try a changed definition, an extra request, invalid indices, an
open theorem, a nonempty substitution and a bad claim after the answers.

## What should I read in the proof?

1. [`HT_MANY_GOALS_MACHINE` and `HT_ECHO_MACHINE`](proof/echo_machine.ml)
   give termination and the two postconditions. A return of one gives
   the same [logical guarantee](proof/request_answer.ml) as the other
   raw goals checkers. R12 carries the number of request positions plus
   one. Zero in RAX promises nothing.
2. [`ht_echo_result`](proof/echo_sound.ml) also gives an actual witness
   in the original proof for each nonstandard `X`. The [prefix proof](proof/echo_prefix.ml)
   splits at the checked line boundary, establishes the original proof's
   final theory and accounts for every original claim.
3. [`HT_ECHO_ROWS`](proof/echo_copy.ml) follows even a chain of copied
   theorems back to the original archive. No new declaration or axiom
   can be installed by the appendix. The [local reference lemmas](proof/echo_local.ml)
   show why decoding its syntax in isolation works.
4. [`HT_ECHO_FRONT`](proof/echo_program.ml) checks the compiled table
   against the functional program. The [bridge](proof/echo_bridge.ml)
   connects the VM and the unchanged engine. The caller must supply
   the original files unchanged, the same appendix and word buffers to
   both readers, the code, memory and register layout required by
   `ht_echo_call`. As in [STREAM.md](STREAM.md), this is a call theorem.
   The OS, launcher and output handling remain outside it.

Run `make prove-requests-many` with the [proof dependencies](REPRODUCE.md)
to check the machine theorem. The incremental development replay passed.
A clean replay from `f54915b` is in progress.

## Which files fit?

Use a short goals file. The VM's memory and time limits apply to that
file and the appendix. The [streaming declaration restrictions](STREAM.md#which-files-work-here)
remain. All specification definitions and the nine standard basis
definitions must have matching proof pins. Newly defined types in the
specification are limited to `prod` and `num`. Required proof declaration
claims must survive pruning. See [task-prune.py](scripts/task-prune.py).
For a header alone, zero requests still checks the entire proof and the
standard meanings. A missing basis definition can still cause rejection.

Use [`build/requests`](REQUESTS.md) for several small proof files,
other type names or the more permissive declaration policy. The faster
[`build/check`](GOALS.md) also handles other type names and optional
label checks, with the C++ interpretation outside its machine theorem.
Keep the [original streaming path](STREAM.md) for an already packaged
single final goal. Its launcher can check the proof directly from its
mapping. This version makes a contiguous copy for the appendix.
