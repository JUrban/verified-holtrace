# Can I change the limits?

Yes. Start with the default. It now has **65,536 frames** for closing a
binder, enough for [both prunings of the ATG Fermat proof](ATG.md).
No HOL Light installation or change to the shell's stack limit is needed.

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
The default never retries automatically. A timeout gives no verdict.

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
  on the terms. The three declaration walks retain their counters.
  `VISIT_SHIFT` still scales those. The [boundary tests](tests/goals-profile.py)
  include a bad conclusion and run with a 512 KiB process stack.

The [build script](scripts/stack_profile.py) predicts the image from
the small engine by changing the instruction operands and, for the long
walk, replacing the decrements. It checks the resulting image against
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

## Why keep any limits?

One extra level of sharing can double the work. In a
[small experiment](benchmark/work-budgets.txt), a 352-byte input with
two inferences led to about 805 million visits for a single type
instantiation according to the diagnostic. Bernstein’s C verifier
accepted all five sizes of this example. The 131,072-frame long-walk build accepted it in 5.51 s.
The diagnostic reached its visit cutoff after 0.47 s. These counters
restart on each comparison, so they give no deadline for a whole file.
They bound the number of visits in any one comparison. Use a process
timeout as well for unfamiliar certificates.

The current instructions encode sizes directly. The proofs use them
both to bound writes and to show that some loops terminate. A single
image with a run-time parameter would have to read that value, relate
it to the caller's memory and preserve the relation throughout the call.
Changing a loader allocation alone leaves the old instructions in place.

Even the long-walk build has a separate [projection budget](src/reserve.S)
of 64 times the selected node capacity, [finite tables and input
restrictions](MANY.md#which-files-fit). Soundness says what follows
when the checker accepts. There is no completeness theorem guaranteeing
acceptance of every valid trace given enough RAM.

The alternative [variable-only summary](ATG.md#can-we-skip-numerals-entirely)
avoids the path that triggered this particular failure. Its machine code
is experimental. The default engine keeps the existing summary.
