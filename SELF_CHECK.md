# Rechecking the machine theorem

The target is [`HT_START_TASK_MACHINE`](proof/startup_machine.ml), the
generic call theorem for the [released checker](README.md#what-the-machine-code-theorem-says).
The full export is in progress. A successful export alone would say
nothing about the correctness of a second checker. The experiment asks
whether distinct implementations can check the same complete certificate
against a statement fixed independently of that file.

## How are the proof and the statement separated?

Start after [setup](README.md#reproduce) in a fresh checkout. The two
commands run separate HOL Light processes, each from the beginning of
the library. Choose available CPUs. No checkpoint is used. Each command
creates a private [combined build](scripts/wide.py) with the same
specializations as `make prove-checker`. The entry file contains the
original source through the generic theorem plus the linked byte audit.
It omits later corollaries so the last claim is the generic call.

```sh
CPU=18 make machine-signature
CPU=19 make export-machine
```

* The [declaration recorder](scripts/machine-record.ml) observes successful
  definitions in a non-exporting HOL Light session. It records kernel
  results in order, compares them with `definitions()` and `types()`, and
  emits the goal and axioms in the same typed syntax used to compare
  [Candle exports](benchmark/candle/identity.ml). Its input is the proof
  development. It never reads a HOLTrace certificate.
* The [trace run](scripts/machine-proof.sh) uses the HOLTrace producer
  with [buffered output](scripts/buffer-export.py). It returns the
  original HOL objects to the proof scripts. Applications and abstractions
  use tagged pairs of earlier term IDs. A theorem key consists of all
  hypothesis IDs in order followed by the conclusion ID. The
  [large tables](scripts/machine-index.c) keep integer keys outside the
  OCaml heap and compare every element before returning a hit. They
  retain no OCaml pointers. The producer is untrusted.
* The two sessions both check the closed conclusion, run `check_axioms()`
  and compare the linked instructions and tables with the proof. The
  [runner](scripts/machine-proof.sh) checks the source locks for
  [HOL Light](https://github.com/jrh13/hol-light/tree/18bf208633d206f69a63d7691630ed5ade0626fb)
  and [s2n-bignum](https://github.com/awslabs/s2n-bignum/tree/662afc22c16f59e8c75d58b126958dc07be496a3),
  compares `fusion.ml` and requires the released image digest.

## What exactly is pinned?

[The task generator](scripts/machine_task.py) starts at the goal and
all three axioms. It follows constants in each term and type operators
in every leaf type, including those of bound variables. A definition
adds its equation. A subset type or either conversion function adds
the second bijection law, which contains both conversions, their types
and the defining predicate. It follows those dependencies back to the
primitive signature. The task includes required declarations in
introduction order. The three axiom vectors must agree exactly with
[the existing HOL-generated vectors](tests/typed.tokens).

The [task theorem](proof/typed_requirements.ml) identifies a type operator
by number, parameters, conversions and predicate. Apart from `prod`
and `num` it leaves the display name unconstrained. The generator
uses the [introduction order](proof/full_parse.ml) in the independent
session. The [pruner](scripts/machine_prune.py) preserves that order
by temporarily naming both laws of **every** introduced type. It also
keeps the claims for all required constant definitions and the three
axioms. The temporary names are removed before checking.

`build/self/machine.json` lists direct dependencies, source files and
digests. The `proof/` paths refer to the combined build. In particular
`proof/self_entry.ml` comes from `proof/startup_machine.ml`.
`build/outer-proof/` contains [generated specializations](scripts/export-modules.py).
`build/self/machine.goal` is the typed goal for comparison with kernel
exports. `build/self/machine.task` begins with `HTTASK01` and a 64-bit
pin count, then the goal vector and the pin vectors. Each has a 64-bit
word count followed by 16-bit words, all little-endian.

The [machine comparator](proof/expect_tokens.ml) uses exact binder
names here. An alpha-renamed presentation may be rejected. The generic
task accepts a variable-length list. The [launcher](src/typed_launch.c)
reserves 8,192 name rows and 128 operator slots. A constant uses one
row and a subset uses two. The generated adapter compares the entire
linked `.ht_start` with the requested checker image. An independent
[entry test](tests/entry.py) can compare every loaded vector and
check memory separation.

The recorder, conversion to vectors, choice of source revisions and
launcher remain part of identifying the intended task. Agreement of
several kernels gives evidence about their implementations. It does
not prove consistency or discharge the underlying model assumptions.
