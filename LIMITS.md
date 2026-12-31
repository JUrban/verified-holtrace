# Can I change the limits?

Yes. Start with the default. It now has **65,536 frames** for closing a
binder, enough for [both prunings of the ATG Fermat proof](ATG.md).
No HOL Light installation or change to the shell's stack limit is needed.

If you only need the first file as a specification, the separate
[`holtrace-statements` command](STATEMENTS.md#how-do-the-limits-work)
selects one of nine streaming stacks from the soft `ulimit -s` at
run time. Its walks have no visit or projection cutoff. Its reader
still has a 64-bit instruction counter. The rest of this page describes
the strict checker.

```sh
make holtrace-goals
build/holtrace-goals --expect 1 tests/fermat-goals.50 flt-beal.50
```

A frame records where to resume after visiting a child. A **visit**
counts work done. A single deep numeral can use many frames even when
the checker visits each node only once. Conversely a shallow shared
expression can be visited exponentially many times. Increasing one
limit need not help with the other.

| Resource | How to change it | What it covers |
|---|---|---|
| Reader memory and instruction count | `--mib N` and `--ticks N` at run time | The [reader](MANY.md#which-files-fit), including the goals and comparisons in streaming mode |
| Work stack in the streaming engine | `FRAMES=F` at build time | Binder depth and the space for pending work in the other traversals |
| Six visit counters in that engine | `VISIT_SHIFT=k` at build time | Multiply each initial budget by 2^k |
| Three of those counters | `LONG_WALK=1` at build time | Remove the visit cutoff for type instantiation, term substitution and the free-variable test |
| The other three | `LONG_DECL=1` at build time | Remove the cutoff for seal, mention and scheme |
| Projection budget | `LONG_CLOSE=1` at build time | Remove the shared budget for closing binders |

On `main`, [the streaming reader](MANY.md#why-did-the-int_neg_0-files-run-out-of-memory)
reuses type and scope checks on shared terms. For goals files above
4 MiB the launcher [sizes the default limits](MANY.md#which-files-fit)
from the goals file alone. The retry build uses the same reader limits.

Use `--diagnose` for reader failures. After a streaming rejection,
[the separate diagnostic](ATG.md#can-i-diagnose-a-rejection) can report the
failing claim and the stack or visit limit of the default engine.

```sh
make diagnose-goals
build/diagnose-goals --stream --expect 1 goals.50 proof.50
```

The [diagnostic log](benchmark/goals-diagnostic.txt) shows both programs
on ATG and the messages for five synthetic failures.
`make diagnose-goals-small` keeps the 1,024-frame diagnostic available
as `build/diagnose-goals-small`. Exit 100 is inconclusive.

## Can I retry without the visit limits?

Yes. On `main` after v4, a second checker is available without a HOL
Light installation. Use it on inputs you trust to finish, with a timeout
of your choice. Keep `holtrace-goals-search` next to the executable.

```sh
make holtrace-goals-retry
timeout 5m build/holtrace-goals-retry --stream --expect 1 goals.50 proof.50
```

This build proves the same [two-file conclusion](MANY.md#what-should-i-read-in-the-proof)
for a different streaming engine. Its 96 MiB work area holds 2,097,152
binder frames. All six walks can continue past the old visit limits.
Closing a binder has no projection budget. Frame and table
bounds still apply. The reader retains `--mib` and `--ticks`. In automatic
mode, small proofs can go through the general reader. Use `--stream` to
select the changed engine on such proofs.

The [replay and tests](benchmark/goals-structural.txt) cover a wrong
conclusion, a request for one frame too many, graphs that need more visits
than the old limits, and mismatches after the old cutoff. The build
checks the 26,621-byte engine against its recorded digest. Its boundary
tests need a process stack hard limit of at least 98 MiB or unlimited.
The launcher uses a separate work area at run time.

To replay the proof with the [HOL Light dependencies](REPRODUCE.md#build-and-prove-the-checker), run

```sh
make setup
make prove-goals-profile FRAMES=2097152 LONG_WALK=1 LONG_CLOSE=1 LONG_DECL=1
```

The proof target installs `build/holtrace-goals-2097152-long-close-decl`.
In the streaming [call contract](ENTRY.md) the checker needs 100,663,832
bytes below the return word, plus the eight bytes of the word itself.
The [GDB audit](benchmark/goals-structural.txt) checks that interval on
a test run. The default does not retry automatically. Neither a timeout nor exit 100 contradicts the goal.

The retry checker passed [all seven ATG files](benchmark/goals-retry-atg.txt)
including three checks of the Fermat statement and four inference-only
runs. We also timed four alternating pairs on each of two inputs.
The median within-pair wall-time ratio of retry to default was 0.990 on
`beal-kept.50` and 0.992 on `fermat-sparse.50`. Each build won some
pairs. These runs include search and shared the host with proof jobs.

## Can I make a bigger checker?

Yes, with the [proof dependencies](REPRODUCE.md#build-and-prove-the-checker).
The two examples below are independent. Each makes a private build,
runs a full HOL Light proof and tests its own limit cases before installing
a separately named executable. Keep `holtrace-goals-search` beside it.
[Both example replays](benchmark/goals-profiles.txt) finished in about
54 minutes, with the theorem comparison, engine hashes and boundary tests
recorded for each.

```sh
make setup
make prove-goals-profile FRAMES=98304 VISIT_SHIFT=1
build/holtrace-goals-98304-v1 --stream --expect 1 goals.50 proof.50
```

The suffix `-v1` means a visit shift of one, doubling the budgets.
For a trusted input with many repeated visits, another option is

```sh
make prove-goals-profile FRAMES=131072 LONG_WALK=1
timeout 5m build/holtrace-goals-131072-long --stream --expect 1 goals.50 proof.50
```

The timeout is an example of a local time policy. The checker can take
impractically long on a small file when the three cutoffs are removed.
A timeout gives no verdict.

* `FRAMES` defaults to 65,536. The [generator](scripts/deep.py) takes
  multiples of 1,024 from 1,024 to 2,097,152. This keeps the private
  work area within 96 MiB and the concrete [entry example](ENTRY.md)
  separate from its data. Each frame costs 48 bytes. Other walks reuse
  this area, for example as a stack of 8-byte words.
* `VISIT_SHIFT` ranges from 0 to 5 and defaults to 0. Type instantiation
  starts at 2^26 visits. Substitution, the free-variable test and the
  three declaration walks in [seal](src/seal.S), [mention](src/mention.S)
  and [scheme](src/scheme.S) start at 2^24 each.
* With `LONG_WALK=1`, the first three walks still terminate by induction
  on the terms. The [boundary tests](tests/goals-profile.py)
  include a bad conclusion and run with a 512 KiB process stack.
* `LONG_DECL=1` removes the effective cutoffs in the three declaration
  walks. [Tests of the linked routines](tests/declaration-profile.py) cover
  both sides of each cutoff and late mismatches. `VISIT_SHIFT` still scales
  any enabled visit counters.
* `LONG_CLOSE=1` removes the separate [projection budget](src/reserve.S)
  of 64 times the selected node capacity. It leaves the frame check in
  place. See the [direct test](tests/close-profile.py).

The [build script](scripts/stack_profile.py) predicts the image from
the small engine by changing the instruction operands and replacing
the selected budget operations. It checks the resulting image against
the build used in the proof. A successful replay proves the call theorem
for that concrete build. Each new choice of parameters needs its own replay.

## Would a much larger stack slow down ordinary files?

We tried 2,097,152 frames with the original counters on [ATG
Fermat](benchmark/work-budgets.txt). The static reservation grew by
93 MiB. Peak RSS stayed near 7.7 GiB. Across four alternating pairs
the median wall-time ratio to 65,536 frames was 0.975. Other jobs shared
the host. This suggests little cost on this file. A caller still needs
the extra address space and may face commit limits.

A stack proportional to the term count would cover a single descent
through a well-formed term graph. Other walks also hold pending siblings,
type arguments, binder markers or type assignments. Each needs its own
bound and all the blocks must fit the [entry layout](ENTRY.md).

## Why do the walks still terminate?

A clock in the proof can be an arbitrarily large natural number.
The checker never has to compute it. For each of the three declaration
walks the [work measure](proof/work_order.ml) counts nodes in the
**unfolded** trees of the current and pending jobs. Visiting an
arrow type replaces it by its domain and codomain. Both may
point to the very same stored node. Counting both copies still gives
a decrease of one.

* [Scheme](proof/scheme_pair.ml) counts the pending pattern types. The
  separate assignment list need not shrink.
* [Seal](proof/seal_visit.ml) also counts types under leaves, the binder
  of an abstraction and the marker for leaving its scope.
* [Mention](proof/mention_loop.ml) keeps the connection between an ID
  and its term or type through each push and pop. Finding the requested
  type variable can end the walk early.

The [build script](scripts/stack_profile.py) keeps instruction offsets
stable by replacing the decrements with a compare or a register move.
The machine proofs track the value in `RBP` separately from the work
measure. The retry engine keeps this register at its initial positive
value, so the old exhaustion branch cannot fire. In projection, the code
jumps over the budget operations.
The proof of [close](proof/close.ml) uses remaining stack depth.
Every call descending to a child has one fewer frame. This explains why
the stack check is still there.

## Why keep limits in the default?

One extra level of sharing can double the work. In a
[small experiment](benchmark/work-budgets.txt), a 352-byte input with
two inferences led to about 805 million visits for a single type
instantiation according to the diagnostic. Bernstein’s C verifier
accepted all five sizes of this example. The 131,072-frame long-walk
build accepted the largest in 5.51 s.
The diagnostic reached its visit cutoff after 0.47 s. These counters
restart on each comparison, so they give no deadline for a whole file.
They bound the number of visits in any one comparison. Use a process
timeout as well for unfamiliar certificates.

The current instructions encode sizes directly. The proofs use the stack
and table bounds to show that writes stay within the allocated areas. A single
image with a run-time parameter would have to read that value, relate
it to the caller's memory and preserve the relation throughout the call.
Changing a loader allocation alone leaves the old instructions in place.

The alternative [variable-only summary](ATG.md#can-we-skip-numerals-entirely)
avoids the path that triggered the ATG stack failures. Its
[leaf routine](proof/variable_leaf.ml) has a machine proof.
The full optimization is experimental. Both engines keep the original summary.

## Does rejection now mean the proof is wrong?

No. In [`ht_goals_return`](proof/goals_machine.ml), a zero in `RAX`
requires no explanation. Exit 100 can also come from the launcher,
for example when the checked count differs from `--expect`. The
[diagnostic](ATG.md#can-i-diagnose-a-rejection) can help decide whether
to retry. It is outside the proof.

A distinct “gave up” result for capacity failures would require tracking
those failures through the engine and reader. Even then a failed proposal
could miss a valid proof. Completeness would require stating which
[files](MANY.md#which-files-fit) and hints qualify, proving that enough
space suffices for the calls, and showing how to obtain suitable hints.
There is no such guarantee today.
