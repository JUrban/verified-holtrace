# Which files did HOL Light read?

Start at the [loader checklist](../ENTRY.md). Its proof and assembly
links point into this copy of the specialized tree from the
[clean v3 replay](../benchmark/prove-holtrace-goals-v3.txt).
**Run all build commands one directory up, at the checkout root.**
Building inside `audit/` would apply the transformations twice.

| Question | Where to start |
|---|---|
| What must the loader supply and what follows? | [ht_goals_flat](proof/goals_flat.ml#L220), [HT_GOALS_FLAT_MACHINE](proof/goals_flat.ml#L244) |
| Can the starting state exist? | [HT_GOALS_ENTRY_EXISTS](proof/goals_example.ml#L241) |
| Where does the program start and what does it return? | [goals_machine.ml](proof/goals_machine.ml#L9) |
| What does success say about the original goals? | [ht_requests_proved](proof/request_answer.ml#L5) |
| Where are the 9,775 rows and reader memory? | [rq_layout](proof/rq_layout.ml#L14) |
| Which regions must be zero? | [ht_reserve_empty](proof/reserve_store.ml#L18), [ht_clear_heads](build/outer-proof/stores.ml#L121), [ht_start_tail](proof/startup_preserve.ml#L60) |

## What is in this copy?

The replay used `cc3bca6db9d0f0ef8f4f59aeb81f42acc5965209`. The tag
adds documentation, measurements and this directory. The root build
uses [wide.py](../scripts/wide.py) to make its own private tree.
[REPLAY.sha256](REPLAY.sha256) covers 2,297 files from the actual
`wide28-*` directory, including its Makefile, proof, assembly, scripts,
tests, benchmark directory, all 332 [generated proof modules](build/outer-proof)
and the two generated Model files. The manifest excludes caches, objects,
executables, external checkouts, this guide and the licence copy.
The tag's two new measurement logs are outside this manifest.

The tree also contains sources for other builds. Follow `needs` from
[goals_example.ml](proof/goals_example.ml) relative to `build/s2n-bignum`.
For example [protect.ml](build/outer-proof/protect.ml) loads the generated
[stores.ml](build/outer-proof/stores.ml#L121) under `../outer-proof/`.
The external x86 proofs are in
[s2n-bignum at 662afc2](https://github.com/awslabs/s2n-bignum/tree/662afc22c16f59e8c75d58b126958dc07be496a3).
The [modelset](build/modelset.ml) and [semantics](build/semantics.ml)
files come from [HOL Light](https://github.com/jrh13/hol-light/tree/18bf208633d206f69a63d7691630ed5ade0626fb/Model)
with the identifier changes in [prove.sh](scripts/prove.sh).
See the [HOL Light licence](build/HOL-Light-LICENSE).

## How do I compare a replay?

From the repository root, check the reading copy without a prover.

```sh
(cd audit && sha256sum --quiet -c REPLAY.sha256)
```

For an independent replay, start with a fresh checkout of
`holtrace-goals-v3` and the [build prerequisites](../REPRODUCE.md#build-and-prove-the-checker).
The final command checks the regenerated files against the same manifest.

```sh
set -e
make setup
make prove-holtrace-goals
set -- build/wide28-*/build/holtrace-goals.log
test "$#" -eq 1
grep -F HOLTRACE_GOALS_CHECKED "$1"
manifest=$PWD/audit/REPLAY.sha256
(cd "$(dirname "$1")/.." && sha256sum --quiet -c "$manifest")
```

A checksum match establishes file identity. The HOL Light replay checks
the proof. The [native tests](../benchmark/holtrace-goals-v3.txt) cover
the Linux loader and search companion separately.
