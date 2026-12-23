# Can we prove the result starting with both files?

Yes, in HOL Light. [`HT_CHECK_GOALS`](proof/two_files.ml) starts with
the bytes of `goals.50` and `allegedproof.50`. If the checker returns
`SOME n`, the proof supplies a checked theory over eta, choice and
infinity. **Every nonstandard `X` in the goals file is a theorem of
that theory with no hypotheses.** The two files agree on every
constant and type they both define. Every request is expressed in
their shared language. The count includes repeated requests.

D. J. Bernstein proposed this interface and asked for a theorem
connecting both files to the result. There are two ways to run a check.

| Program | What the proof covers | Intended use |
|---|---|---|
| [`scripts/check-requests.sh`](scripts/check-requests.sh) | HOL Light proves an evaluation on the actual byte lists and applies the soundness theorem. No task, pins, generated suffix or C++ interpretation enters the theorem. | Small examples and auditing the specification. Multiple proof files are supported. |
| [`build/check`](GOALS.md) | The x86 theorem covers the checker call on a task and an augmented proof. C++ reads the goals and prepares that call. | Fast checking of large proofs against one goals file. |

**The two-file machine-code theorem is open.** The first checker is
a total HOL function. The theorem does not prove that the shell,
OCaml or the HOL Light evaluator will return on every input. The
second uses the released 26,621-byte image with its existing call
contract. The two interfaces have different acceptance conditions.

## How can I try it?

Use the [proof build dependencies](REPRODUCE.md#build-and-prove-the-checker).
Skip setup if HOL Light is already built. The `proof` setup omits
the large library traces.

```sh
scripts/setup.sh proof
scripts/check-requests.sh --expect 2 tests/goals.50 tests/truth.50
scripts/check-requests.sh --expect 1 tests/pack-goals.50 tests/pack-pruned.50
make prove-requests
```

The first command after setup should print `proved 2 requests in HOL Light`.
Each invocation starts a fresh HOL Light session and can take minutes.
The script prints the location of its log. At the end of a successful
run, look for the equality with `SOME n` on the literal input bytes
and the derived theorem. The paths are supplied as data. As usual,
the reader relies on the file reads, the encoding of bytes as numerals,
HOL Light and OCaml, and the reporting of the result.

The command exits with 0 for proved success and 100 for a proved `NONE`.
An unexpected count or usage error gives 2. A missing proof, resource
failure or evaluation error is never a success. The shell compares
`--expect` with the proved count. It does not choose which goals to check.
`make prove-requests` runs the [examples](proof/request_examples.ml),
checks theorem closure and runs `check_axioms()`. To replay just the
[general results](proof/request_theorems.ml), run
`make prove-request-theorems`. Both targets must finish successfully
and print `REQUESTS_CHECKED`.

The [clean replay log](benchmark/prove-requests.txt) records both runs
at [`2aa8ea3`](https://github.com/JUrban/verified-holtrace/commit/2aa8ea32b78261cc599a733c16970da0c26c8656).
Replaying the general theorems took 290.80 seconds. The full replay
including 13 acceptances and 14 rejections took 582.02 seconds.
The ten theorem statements reproduced in the log agreed across both
runs. The log also records the standalone commands, a count mismatch
and the unchanged `.ht_start` hashes.

To inspect several examples without paying the startup cost each time,
start HOL Light once from the repository root.

```sh
cd build
export OCAMLPATH="$PWD/local" CAML_LD_LIBRARY_PATH="$PWD/local/zarith" LINE_EDITOR=env
hol-light/hol.sh
```

At the HOL Light prompt, these commands give the evaluation, the
soundness result and the exact count on the same pair of byte lists.

```ocaml
needs "../proof/request_compute.ml";;
needs "../proof/request_theorems.ml";;
let ev = ht_request_run (ht_fixture "../tests/goals.50")
                        [ht_fixture "../tests/truth.50"];;
let result = ht_request_prove ev;;
let count = MATCH_MP HT_GOAL_COUNT ev;;
check_axioms();;
```

For several proof files, supply their contents in order in the list
and apply `HT_REQUEST_COUNT` in the last proof step. A `NONE` evaluation
is a rejection. A symbolic expression left by the evaluator establishes
no verdict.

## What exactly is the guarantee?

Here is the [two-file theorem](proof/two_files.ml) with HOL Light's
ASCII notation. `gs` and `bs` are the two lists of byte values.

```text
!gs bs n. ht_check_goals gs bs = SOME n ==>
  ?src ds. ht_same_language gs n src ds /\
           ht_ptheory (IMAGE ht_decode_tm ht_flt_policy) (MAP ht_translate ds) /\
           (!p. ht_nonstandard gs p ==>
                ht_in_language (ht_shared src ds) p /\
                ht_pderives (IMAGE ht_decode_tm ht_flt_policy)
                            (MAP ht_translate ds) {} (ht_to_view p))
```

* **Where do the requests come from?** The [reader](proof/request_reader.ml)
  checks the HOLTrace 1 [framing](proof/lines.ml) and resolves the operand
  of each `X` using the term table at that line. It permits postulates in
  the specification. `HT_READ_GOALS_X` covers every split at an `X` line.
  `HT_SPEC_MEM` identifies membership of the collected list with
  `ht_nonstandard` in both directions. [`HT_GOAL_COUNT`](proof/request_count.ml)
  proves that the reported number equals the cardinality of the set of
  qualifying line positions in the input. [`HT_REQUEST_COUNT`](proof/request_count.ml)
  does the same for several proof files. One claim can satisfy two requests.
* **Which axioms?** Despite the historical name, `ht_flt_policy` is
  just membership in the [three literal HOL Light axioms](proof/fermat_goal.ml).
  There is no Fermat goal here. A different spelling of an axiom can
  count as a request. Each file must use the standard equations for
  `T`, `!`, `/\`, `==>`, `?`, `F`, `~`, `ONE_ONE` and `ONTO` whenever
  it defines them. `HT_AXIOM_BASIS` checks that this list of definitions
  forms a signature covering all three axioms. The rule applies even
  with a header-only goals file.
* **What do the names mean?** `src` records the definitions in the
  goals file. `ds` comes from the proofs. [`ht_same_language`](proof/two_files.ml)
  requires [agreement](proof/request_names.ml) on every common name,
  including names outside the requests. For subsets the check includes
  the predicate, ordered parameters and both conversion functions.
  The comparison permits a separate permutation of generated type
  variables (`?` followed by digits) in each declaration. It fixes all
  other names, including binder spellings in definitions. The shared
  entries must themselves form a signature, so the definitions they
  depend on are present too. Unused definitions can be absent.
* **What is proved?** `ht_ptheory` and `ht_pderives` refer to the
  [direct calculus](proof/plain_theory.ml) with explicit type applications.
  The empty set `{}` is the set of hypotheses. A request may have
  free variables. The [comparison](proof/request_match.ml) allows
  bound names to change and type variables to be renamed consistently.
  `HT_DISCHARGE` uses a type instantiation of the proved claim, with
  equality of its locally nameless form to the request. Theorem labels
  have no role in this match. The fast launcher also checks label
  conflicts as a user safeguard.

## What if there are no requests?

[`HT_CHECK_REQUEST_HISTORY`](proof/request_history.ml) also covers
proofs checked against just `HOLTrace 1` and a newline. **Every `t`
claim in every accepted proof file is derivable with its recorded
hypotheses** in the final theory. The theorem reads each claim using
the term table available at its position. It includes claims that are
never used and files that supply no imports.

When there are requests, the same theorem also traces every answer
back to an actual `t` in one of the proof files. The claim must have
no hypotheses and must match the request under `ht_discharge`.
The theorem does not rely on a filename, digest, supplied index or label
to establish the existence of that claim.

## Can I use ordinary pruned declarations?

The [declaration rule](proof/declaration_stream.ml) checks a definition
when it is introduced. A pending declaration equation can be dropped
at the next inference or at EOF. It consumes no theorem number. Other
pending inferences, including `X`, still need their claim. An `A`
record still needs a proved witness without hypotheses in the local
proof archive. A witness postulated in the goals file confers no
rights on the proof.

For example, the stock pruner keeps the introduction of `box` but
drops both equations. It keeps a proof of `pack = pack`. To reproduce
the [173-byte proof](tests/pack-pruned.50), remove the request from
the [goals file](tests/pack-goals.50) before pruning the labelled theorem.

```sh
make reference
sed '/^X!$/,+1d' tests/pack-goals.50 |
  build/holtrace-20261122/holtrace-prune PACK_REFLEXIVE |
  cmp - tests/pack-pruned.50
```

This addresses missing declaration claims in the reference program.
The [fast launcher's pruning instructions](GOALS.md) still apply to
`build/check`. Neither program promises to accept every HOLTrace file.

## What changes with several proof files?

```sh
scripts/check-requests.sh --expect 2 tests/request-goals.50 \
  tests/request-first.50 tests/request-next.50
scripts/check-requests.sh --expect 2 tests/request-goals.50 \
  tests/request-next.50 tests/request-first.50
```

The first run succeeds. The reversed run rejects with exit 100.
[File one](tests/request-first.50) proves `x = x`.
[File two](tests/request-next.50) imports it with `X` and proves
`(x = x) = (x = x)`. The [goals file](tests/request-goals.50) requests
that result twice.

[`HT_CHECK_REQUESTS`](proof/two_files.ml) gives the same conclusion
for a list of files. [Each file](proof/request_files.ml) starts with
fresh tables for types, terms, declarations and theorems. Operators
are numbered by name across the files, with 1 and 2 reserved for
`prod` and `num`. Extra types in a proof get fresh numbers.
A nonstandard `X` in a proof must refer to an exact hypothesis-free
conclusion of an **earlier completed file**. That claim need not have
a label. The [merge proof](proof/cut_context.ml) eliminates those
temporary grants, including from witnesses for later type definitions.
Repeated declarations between proof files must agree exactly after
type numbering. The more flexible generated-name comparison applies
between the goals and the merged proof.

This is a way to check a sequence of files. It does not emit a merged
trace. The example exercises the rule on small files. No claim is
made here about running this evaluator on the twenty Fermat segments.

## What can the published image contribute?

[`HT_IMAGE_LINK`](proof/request_image.ml) gives a separate conditional
result. If `ht_full_check ht_flt_policy` succeeds on a proof, a
[structural pass](proof/proof_index.ml) over **those same bytes** can
recover the declarations and claims without checking the inferences
again. If `ht_image_link` also succeeds, the two-file conclusion follows.
The [single-file theorem](proof/startup_machine.ml) and
[`HT_TASK_ACCEPT`](proof/typed_requirements.ml) give the first premise
for calls under the standard policy. They do not give the second.
The link assumes the existing numbering and single-file profile.
It is separate from the standalone checker above, which needs neither
premise.

## How far does the new machine proof go?

`make prove-request-program` replays [RQ_PROGRAM](proof/rq_program.ml).
Its initial arguments are the raw bytes of the goals file and the raw byte
lists of the proof files. They use a uniform encoding of lists as pairs.
A successful execution of [the instruction table](src/requests.inc) in
[the abstract machine](proof/rq_vm.ml) must produce the encoding of
`ht_check_requests gs files`. This covers the complete functional checker
above, including imports. The fuel bounds each execution. Rejection, for
example because of exhausted space, makes no mathematical claim.

The table contains 9,431 instructions. [Specialization](proof/rq_source.ml)
turns higher-order functions into first-order procedures by fixing the
functional arguments and passing their free variables. [Code
generation](proof/rq_emit.ml) reconstructs proofs of the individual
branches from equations in HOL. A missing equation, such as a projection on
an empty list, goes to rejection. [One induction](proof/rq_link.ml) on the
execution budget discharges all 409 procedure contracts, including recursive
calls. The proof checks the table against the committed file. Compiler
correctness is needed only for this output and the HOL kernel checks it.

This is an intermediate theorem. The remaining layer must show that the
native code builds those input values, executes that table and returns a
count or rejection. The released single-task checker has a different
implementation and proof.

### Experimental native runner

Run the new code separately with

```sh
make test-requests
build/requests tests/request-goals.50 tests/request-first.50 tests/request-next.50
```

The expected output is `accepted 2 requests`. The two identical requests
are counted separately. Swapping the proofs gives exit 100. The native
regressions cover all 27 functional examples and four additional boundary
cases. The [loader](src/request_launch.c) maps regular files and supplies
their lengths, a work area, the program and a budget. Keep the files
unchanged throughout the call. The default limits are 1 GiB and ten
billion instructions (`--mib N` and `--ticks N`). File conversion allocates
16 bytes per input byte before checking. There is no reclamation. This
implementation is intended for small examples while working on the
machine proof. Exit 100 includes exhausted resources. The launcher reports
setup failures separately with exit 111.

[The x86 model](proof/rq_x86.ml) decodes the complete runtime. Its
refinement to `RQ_PROGRAM` is still in progress. This target does not
replace `build/check` or change `build/verified-holtrace`.
