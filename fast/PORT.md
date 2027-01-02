# Verifying the binary checker

Work in progress on `verified-flt-2s`, starting from [Opus's format](FORMAT.md)
at `7d195c3`. The released text checker and the binary format are unchanged.
**No whole-program correctness claim yet.** The current `build/fast-hybrid`
executes some proved assembly in a C driver. Its verdict still depends on C.

## What has replayed in HOL Light?

| Result | Scope |
|---|---|
| [Substitution](../proof/fast_subst.ml) and [scope](../proof/fast_scope.ml) | A successful walk must work for every completion of the partial substitution. Under a binder, fixing its variable and excluding it from other images suffices. Comparing under paired binders handles changed bound names. |
| [Fused lemma rule](../proof/fast_lemma.ml) | Simultaneous instantiation, discharging any supplied premises and optionally applying equality modus ponens. The hypothesis set may overapproximate actual dependencies. An empty set still gives a closed derivation. |
| [Inference](../proof/fast_infer.ml) and [history](../proof/fast_history.ml) | Induction from the empty archive through abstract checked inferences, definition steps with earlier witnesses and arbitrary retirement. |
| [Target](../proof/fast_target.ml) | `HT_FAST_ANSWER_X` identifies the obligation for every X line in a single-request goals file. `HT_FAST_FERMAT` specializes a history to the independently pinned Fermat task. These results require a checked history and the stated target conditions. |
| [Node graph](../proof/bin_graph.ml) | Allocation preserves both live intervals. Reset discards the nursery. Every child of a persistent node must itself be persistent. |
| [Native COMB](../proof/bin_comb.ml) | `HT_BIN_COMB` covers the linked 204 bytes for one function and argument. Given a valid graph, type rows and layout, arbitrary input words lead to return with zero or to return with one and a graph extended by the well-typed application. The frame bounds the writes. |
| [Native free-variable search](../proof/bin_filter.ml) | `HT_BIN_GRAPH_SEEK` covers the 145-byte iterative walk. A zero return proves absence. This justifies checking closure, checking one variable and excluding other free variables with a colliding bit. A full work array conservatively returns one. |
| [Native ABS](../proof/bin_abs.ml) | `HT_BIN_ABS` covers all 464 bytes, including the guard and a private copy of the search. It requires a valid graph, variable catalogue, type rows and layout. Success adds a well-typed abstraction with a safe filter. The input may request keeping excess bits. |
| [Native alpha comparison](../proof/bin_alpha.ml) | `HT_BIN_ALPHA` covers a 308-byte call on two live nodes. A one proves equality of their locally nameless projections. Zero is inconclusive. The loop compares the nearest enclosing binders on both sides and accounts for changes of name even on shared subterms. |
| [Native fast instance matcher](../proof/bin_match.ml) | `HT_BIN_MATCH` covers the 379-byte call in a clean replay. One establishes the comparison for every valid completion of the partial substitution. Two preserves earlier assignments and requires retrying the whole pair. Zero rejects. [Commit](../proof/bin_match_commit.ml) gives a single typed substitution when the final capture guard holds. |
| [Capture guard](../fast/capture.S) | [HT_BIN_CAPTURE](../proof/bin_capture.ml) covers the 290-byte call including the search in a clean replay. One certifies the same typed substitution for every pending match. Zero rejects. |
| [Instance builder](../fast/build.S) | [HT_BIN_BUILD](../proof/bin_build.ml) covers the 682-byte coroutine in a clean replay. It requires the caller to [check each requested match before resuming](../proof/bin_build_resume.ml). Given that service, a completed instance has the original type, a safe filter and the same substitution guarantee as the matcher. |
| [General matcher](alpha.S) | [HT_BIN_GENERAL](../proof/bin_general.ml) covers all 1,393 bytes in a clean replay, including a [free leaf](../proof/bin_leaf.ml) that excludes capture and can recheck an existing assignment up to alpha. It preserves the same unconditional bound on free variables as the fast matcher. |
| [Match dispatch](walk.S) | [HT_BIN_WALK](../proof/bin_walk.ml) covers 1,822 bytes in a clean replay. On a retry it restores the original pair and keeps every assignment made on the first attempt. |
| [Instance constructor](instance.S) | [HT_BIN_INSTANCE](../proof/bin_instance.ml) covers 2,612 bytes in a clean replay. Every suspended comparison goes through the match dispatcher. A zero from either routine returns zero to the caller. A positive result is a live instance with the updated graph, hint cursors and assignments. |
| [Substitution setup](begin.S) | [HT_BIN_BEGIN](../proof/bin_begin.ml) and [HT_BIN_PAIR](../proof/bin_pair.ml) cover the 30-byte reset and the 158-byte [explicit assignment](pair.S) in a clean replay. A new stamp excludes stale values and refuses wraparound. Before matching begins, repeated keys may replace an earlier assignment with one of the same type. |
| [Theorem archive](../proof/bin_archive.ml) | [HT_BIN_PUBLISH](../proof/bin_publish.ml) covers the 89-byte writer in a clean replay. It requires the caller to justify the inference. The archive survives node growth, appends and resets. A persistent theorem must keep the nodes in its hypotheses alive too. |
| [Equation decomposition](decompose.S) | [HT_BIN_DECOMPOSE](../proof/bin_decompose.ml) covers 81 bytes in an incremental replay. With name 1 reserved for equality, every split returns two live subterms of the same type and preserves the formula. |
| [REFL, ASM, BETA](basic.S) | [HT_BIN_BASIC](../proof/bin_basic.ml) covers 348 bytes in an incremental replay, from an arbitrary opcode and node ID through rejection or publication. Given the graph, prior archive, selected free slot and layout, a successful call extends the checked history with a derivation. |

The builder traverses the original pattern by [structural induction](../proof/bin_build_walk.ml).
A hint can propose a live node of the same type. The builder returns
a pair of IDs to request a comparison, saving the current depth. The
caller must either reject or supply the comparison and re-enter at
that depth with the target ID. The [growth lemmas](../proof/bin_build_growth.ml)
preserve earlier comparisons when later requests fix more variables or
allocate new nodes. The [assembly caller](instance.S) now performs that
handoff in the hybrid. The [composition proof](../proof/bin_instance_run.ml)
discharges the service premise for every request. The final capture check
still belongs to the enclosing lemma step.

The distinction between an application and a theorem matters. COMB constructs
a term. EQ uses congruence to derive a theorem. The C harness still reads
the sections, dispatches records, advances the indices and implements the
remaining operations, including the remaining inference rules and goal check. To finish,
the x86 proof must establish the table invariants from bytes, maintain them
through the loop, account for the stack on every traversal and discharge the
history and target premises at END.

### A difference from the C policy

For a general goals file, `goal.h` lets the file supply definitions used
by the three axiom statements. In particular `axioms()` checks its built-in
bodies for `ONE_ONE` and `ONTO` only if they were absent from the goals file.
Agreement of two input files alone does not establish standard meanings.
The port's target requires [the nine standard meanings](../proof/request_names.ml)
wherever those names are defined, even if both files agree on a different
definition. The stronger Fermat corollary requires all 26 declarations.
The supplied kit has one request. No format change has been needed so far.

## How to reproduce the checks

From the repository root on x86-64 Linux, with GCC, binutils, Python 3 and Make,
run the following without installing HOL Light.

```sh
mkdir -p build
tar --zstd -xf /project/flt-check-5.tar.zst -C build
(cd build/flt-check-5 && sha256sum -c SHA256SUMS)
make test-fast-hybrid
build/fast-hybrid -g tests/fermat-goals.50 -h build/flt-check-5/flt.ls
objcopy -O binary -j .text build/bin_comb.o build/comb.bin
make build/bin_seek.bin build/bin_abs.bin build/bin_alpha.bin build/bin_match.bin build/bin_capture.bin build/bin_build.bin build/bin_general.bin build/bin_walk.bin build/bin_instance.bin build/bin_begin.bin build/bin_pair.bin build/bin_publish.bin build/bin_decompose.bin build/bin_basic.bin
sha256sum build/comb.bin build/bin_seek.bin build/bin_abs.bin build/bin_alpha.bin build/bin_match.bin build/bin_capture.bin build/bin_build.bin build/bin_general.bin build/bin_walk.bin build/bin_instance.bin build/bin_begin.bin build/bin_pair.bin build/bin_publish.bin build/bin_decompose.bin build/bin_basic.bin
```

The local archive is an input to these commands. To regenerate the
certificate instead, see the [converter instructions](README.md).
The [boundary tests](test-comb.c) include 4,608 choices of counts and
references, with inaccessible tables on invalid references. The [search
tests](test-seek.c) include 100,000 nested binders and the [abstraction
tests](test-abs.c) exercise both branches under bit collisions. The
[alpha suite](test-alpha.c) compares against a separate implementation
using binder depths. The [instance tests](test-match.c) include a retry
after a partial assignment and both append limits. The capture tests compare against exact free-variable sets on
456,976 combinations of small partial maps and binder sets, plus both full arrays.
The [general matcher tests](test-general.c) include all 4,096 pairs of
two-binder variable expressions on four variables. Their oracle uses the
nearest binder depth. Other cases include 100,000 nested frames, assigned
values with different bound names and capture below applications. The [attack
suite](attack.py) also passed, including the five goals-file cases.

For a fresh HOL Light replay use `make setup`, then `make prove-fast-x86`.
This includes the [abstract audit](../proof/fast_rules.ml), also available
alone via `make prove-fast-rules`. The [component list](../proof/bin_checked.ml)
is audited for open hypotheses and free variables. HOL Light checks its
axiom inventory. The proof compares the actual linked ELF section against
the concatenation of the asserted byte lists. DMTCP is useful in development
and is not part of either replay command.

## What did the native operations cost?

At `b3ab9e1` the median of [seven alternating pairs](comb.json) was
**1.698 s** for the hybrid with native COMB versus **1.691 s** for the
kit's original C. Both checked the full certificate against the goals file.
These are warm, whole-process wall times on logical CPU 40 of a Xeon
Platinum 8173M, GCC 13.3.0, with huge pages requested. Other proof
work was running on the host. The difference is within the observed
variation. For the original C without page advice see the separate
[initial series](kit-baseline.json).

At `6d9d29b`, with native COMB, ABS and search, the [second series](abs.json)
gave **1.715 s** versus **1.706 s** for the kit. All 14 runs accepted.
The same input and settings were used. The C inference engine accounts for
most of both times. These measurements track the cost of the port while
the whole-program proof is in progress.

The following pairs add one routine at a time. Each row has its own
control, with the same check, CPU and page advice as above. Times are
medians of seven whole-process runs per executable. All runs accepted.

| Hybrid revision and change | Hybrid | Kit C | Runs |
|---|---:|---:|---|
| `381601b` adds alpha comparison | 1.724 s | 1.717 s | [alpha](alpha.json) |
| `3beb8c3` adds the first fast matcher | 1.835 s | 1.707 s | [first matcher](match1.json) |
| `0582ba6` skips pushing the argument when the function is shared and the mask excludes substitution in it | 1.695 s | 1.681 s | [shortcut](match-skip.json) |
| `c26d53d` adds the final capture guard | 1.773 s | 1.733 s | [capture](capture.json) |
| `c09a484` adds instance construction | 1.813 s | 1.718 s | [builder](build-skip.json) |
| `b3306b9` adds general term matching | 1.800 s | 1.695 s | [general matcher](general.json) |
| `9a7bf35` adds assembly retry and builder dispatch | 1.835 s | 1.694 s | [dispatch](instance.json) |
| `7d9336e` adds substitution setup and explicit pairs | 1.848 s | 1.695 s | [pairs](pairs.json) |
| `a50e945` adds theorem publication, equation decomposition, REFL, ASM and BETA | 1.877 s | 1.726 s | [basic rules](basic.json) |

The native variable assignments use a table indexed by node ID, with a
32-bit epoch. Search, alpha comparison and fast matching share 2 GiB
of virtual scratch space, touching pages as needed. The general matcher
reserves another 2 GiB for its path across calls to these routines. Instance construction
has its own 1 GiB virtual stack. For each existing result the builder checks
that the node is live and has the expected type, then yields a pair for the
matcher to check. The C harness skips unaffected roots
and still handles type instantiation. The [general walk](alpha.S) checks
each free replacement for capture against the candidate binders before
assignment. On a repeated assignment it may call the alpha comparator.
Distinct constant IDs can cause a conservative rejection even when the
decoded constants agree. No such case was seen on the kit's term retries. The builder tests cover both allocation
areas, out-of-range references, exhausted input and 100,000 nested applications.

Use the indicated revision for each series, as `build/fast-hybrid` changes
with the port. Run the following at `6d9d29b` after unpacking the kit.

```sh
mkdir -p build/flt2s
make build/fast-hybrid
gcc -O3 -march=native build/flt-check-5/chk.c -o build/flt2s/kit-c
python3 fast/bench.py -n 7 -c 40 -o build/flt2s/abs.json \
  'kit C=build/flt2s/kit-c -g tests/fermat-goals.50 -h build/flt-check-5/flt.ls' \
  'native COMB ABS search=build/fast-hybrid -g tests/fermat-goals.50 -h build/flt-check-5/flt.ls'
```

### What was in the kit?

| Input or component | SHA-256 |
|---|---|
| `flt-check-5.tar.zst` | `f44867c847b4e3fba9cc7b7a6d101488aa7edd9acb88e1e871425028f94b4d1d` |
| `flt.ls`, 260,322,904 bytes | `977788934706e2f7d8c183e97912a04b70237a155c68a5f1e2b8ea9a49391b49` |
| `tests/fermat-goals.50` | `362882d475ed3b842127ae7e9bca2e71b4a2dfcd2d7c0408e66bcf55cff9047b` |
| `build/comb.bin` | `543b95e7e4483f6078e100549a7beeaa495ab317d33e42eb30e344884c9cc510` |
| `build/bin_seek.bin` | `326de7d7aa0e5a928e7254cf39cfc4f7f5a7e5a5cbb6741c68d17cc9d455f3ee` |
| `build/bin_abs.bin` | `ece95071cb7e45f2c21eca5d8feb5d9885722388fe73d3c5e4b17e223cc3f668` |
| `build/bin_alpha.bin` | `c117b32f5098ec0d0c0b5bac3b7312eca31e4803609dee0136915b9f57050b5b` |
| `build/bin_match.bin` at `0582ba6` | `8511bcfb9978152c5e0920220b5d2d952c23b3e5dd880d601930b4ade8336408` |
| `build/bin_capture.bin` at `c26d53d` | `5d2e7d64950da048afe1aea72e23e981cc137b3ac414d119eb15bd403d7f6f75` |
| `build/bin_build.bin` at `c09a484` | `2ea565d76f8ddd4c7c97ebb8b01b06c712851a88631adca384cc8c97b07f6fd8` |
| `build/bin_general.bin` at `b3306b9` | `6e1ca8ef7218658dea74368da709ab6c166fb9be2da064dc17cc5f3d493e7092` |
| `build/bin_walk.bin` at `9a7bf35` | `76e1e3344326c192674cf380e1c69d4beeb7322919bbf53fba7663faae7320db` |
| `build/bin_instance.bin` at `9a7bf35` | `47a214b96b9f35a9d58e8e989f07f323f8dd207e74d0d51667de3d441e9b0fd9` |
| `build/bin_begin.bin` at `7d9336e` | `3248876fbb96874f34e45ce04eec6bf33ade5deb26537e88589bc2d8ee51e650` |
| `build/bin_pair.bin` at `7d9336e` | `59ffd3d0e2ae83c6c78d6bb4fac4831863a4f41bf57c825bcfe86fb9c1635e24` |
| `build/bin_publish.bin` at `287ff7f` | `a3c87e4e7eaddf27f18e6d62c11956252836242d56ee2ba73b7939d6803e8fd5` |
| `build/bin_decompose.bin` at `f740d92` | `72009fc08be22d0c7782ef9c4cfd2894302fca755e104a214ce9f9038e9b311e` |
| `build/bin_basic.bin` at `a50e945` | `d302a9f0f1753c71c7870ad9bed0ce6f54cf4a488413a67be0a07102944fcbcb` |

As a separate cross-check, the untrusted expander produced 11,916,731
primitive inferences. `holtrace-opt` at `956aa555f82b87d5c291bcceccbb43b5000d7dae`
validated that expansion. Pruning to `BEAL_FERMAT_DIRECT` and adding claims
left 11,909,776 inferences. Bernstein's 20261122 `holtrace-verify` accepted
the result and `holtrace-statements` accepted one request against the goals
file. This checks a translation of the certificate. It cannot certify the
native implementation.

```sh
sh fast/build.sh
cd build/flt2s
bin/exp ../flt-check-5/flt.ls expanded.50 BEAL_FERMAT_DIRECT
holtrace-opt validate expanded.50
holtrace-opt prune expanded.50 --claims -o claims.50 BEAL_FERMAT_DIRECT
sha256sum expanded.50 claims.50
holtrace-verify <claims.50
holtrace-statements --expect 1 ../../tests/fermat-goals.50 claims.50
```

```text
7bce9b81a86cd067c4b065253af31d19b71edb8ffca55d0ae3e1a6b66a2d1fc0  expanded.50
2b46cf44c0cd20fe480838e34649f8387dd515307f17772c68fe2e847af2426d  claims.50
```
