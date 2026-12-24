# Exact sources from the holtrace-goals v2 replay

This is a reading copy of the specialized source tree from the
[clean HOL Light run](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v2/benchmark/prove-holtrace-goals-flat.txt).
Start with [the loader checklist](ENTRY.md). For building or making
changes use [holtrace-goals-v2](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v2).
Running the normal build in this copy would try to specialize it twice.

| What to read | Where to start |
|---|---|
| Initial-state precondition and theorem | [ht_goals_flat](proof/goals_flat.ml#L220), [HT_GOALS_FLAT_MACHINE](proof/goals_flat.ml#L244) |
| State construction and return | [HT_GOALS_ENTRY_EXISTS](proof/goals_example.ml#L241) |
| Actual entry points and return condition | [goals_machine.ml](proof/goals_machine.ml#L9) |
| Reader memory and 9,775 rows | [rq_layout](proof/rq_layout.ml#L14) |
| Which regions must be zero | [ht_reserve_empty](proof/reserve_store.ml#L18), [ht_clear_heads](build/outer-proof/stores.ml#L121), [ht_start_tail](proof/startup_preserve.ml#L60) |

## What is in this copy?

The parent commit is `0c034e8b4c7e4b681345aaba9d6453d1192b8879`,
the input to the replay. The code here comes from the actual
`wide28-*` directory after the run. [REPLAY.sha256](REPLAY.sha256)
covers the Makefile, the proof, assembly, scripts, tests and benchmark
directories, all 332 [generated proof modules](build/outer-proof)
and the two generated Model files. The latter are copies from
[HOL Light](https://github.com/jrh13/hol-light/tree/18bf208633d206f69a63d7691630ed5ade0626fb/Model)
with two identifier substitutions from [prove.sh](scripts/prove.sh).
See the [HOL Light licence](build/HOL-Light-LICENSE). The manifest
excludes caches, objects, executables, external checkouts and this
reading guide.

The tree also contains sources for other builds. Follow `needs` from
[goals_example.ml](proof/goals_example.ml) relative to `build/s2n-bignum`.
A reference to `../outer-proof/` uses the generated module. For example
the active [protect.ml](build/outer-proof/protect.ml) uses the generated
[stores.ml](build/outer-proof/stores.ml#L121). External x86 proofs are in
[s2n-bignum at 662afc2](https://github.com/awslabs/s2n-bignum/tree/662afc22c16f59e8c75d58b126958dc07be496a3).

## How do I compare a replay?

From a checkout containing both tags, run

```sh
git worktree add --detach ../goals-sources holtrace-goals-v2-sources
(cd ../goals-sources && sha256sum --quiet -c REPLAY.sha256)
git worktree add --detach ../goals-replay 0c034e8b4c7e4b681345aaba9d6453d1192b8879
cd ../goals-replay
make setup
make prove-holtrace-goals
manifest=$PWD/../goals-sources/REPLAY.sha256
for tree in build/wide28-*; do
    if test -f "$tree/build/holtrace-goals.log"; then
        (cd "$tree" && sha256sum --quiet -c "$manifest") || exit 1
        echo "Matched $tree"
    fi
done
```

Use the [pinned dependencies](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v2/REPRODUCE.md#build-and-prove-the-checker).
The manifest covers the pre-tag replay, including the version of
`tests/goals-entry.py` at that revision. The later tag adds the updated
GDB test, documentation and results. Its proof code is unchanged.
