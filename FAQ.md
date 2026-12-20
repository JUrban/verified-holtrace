# Questions about the Fermat check

[Run it yourself](README.md#try-it-yourself) · [The machine-code theorem](README.md#what-the-machine-code-theorem-says) · [All measurements](RESULTS.md)

## What happens in 30 seconds?

A fresh process reads the complete 2.03 GB file, checks 52,629,113 claims
and verifies the requested statement and its required definitions. It
starts with empty proof tables. The OS already had the file in memory.
In [four alternating pairs against C](RESULTS.md#published-fermat-certificate),
the verified checker took [29.89 s median with huge pages](benchmark/paired-sparse-snapshot.json).
That includes startup, memory allocation, input and exit. It excludes
generating, downloading and decompressing the proof.

On the same file, [four pairs without page advice](benchmark/paired-sparse-base.json)
gave a 37.47 s median for the verified checker. Huge pages let the
processor cover more memory with each cached address translation.
Linux decides how much of a request to grant. CPU, memory, system load
and [cold storage](RESULTS.md#local-storage-and-compressed-input)
also affect the time.

## Can a proof just call its last line FERMAT_LAST_THEOREM?

The [worked example](HOW_IT_WORKS.md#a-proof-you-can-read-in-full) shows why the name carries no weight. The caller supplies the expected
statement separately. The checker compares the last claim with it and
requires no outstanding hypotheses. It also checks the definitions
behind the statement. In a [regression test](tests/challenge.py) we give
a proof of `ONE_OR_PRIME` the Fermat export name. The C reference still
accepts the proof. The `fermat` task rejects it.

## Can shortening the proof introduce a loophole?

The producer can suggest any sequence of steps. Every new lemma must
itself be proved, and every later use has to pass the same inference
checks. There is no import of a theorem from the longer proof. The
[challenge](CHALLENGE.md) also requires the unmodified C checker to
accept the same file. That second run helps catch mistakes in the tools.

## What if the command fails?

* **Hash mismatch.** Stop and check which file you downloaded or built.
  Use the [release](https://github.com/JUrban/verified-holtrace/releases/tag/fermat-sparse-v1)
  and compare the extracted `.ht_start` section. The surrounding executable
  can vary with the toolchain.
* **Exit 111.** Check the task name, file path, address-space limit and
  available memory. The [launcher](src/typed_launch.c) reports the byte
  count and OS error if a mapping fails. For `make self-check` on a
  small machine, see [sparse memory reservations](SELF_CHECK.md#why-does-the-launcher-reserve-so-much-memory).
  If the page advice fails, omit `--huge-pages`.
* **Exit 100.** The launcher or checker declined the input. Check that you
  passed the decompressed `.50` file. A wrong statement, malformed step,
  unsupported [record sequence](SOUNDNESS.md#one-inference-per-claim)
  or exhausted table can all cause rejection. For example, the type
  substitution matcher has a [visit limit](REPORT.md#the-call-theorem).

Use `echo $?` immediately after the command to see a shell exit status.
The shell reports success as 0. Inside the checker the success value is 1.
Rejection gives no evidence that the theorem is false.

## What must I trust?

See the [short list](README.md#what-has-to-be-trusted) and the
[full contract](SOUNDNESS.md#fermat-trust-boundary). The proof applies
to the checker bytes directly. The launched program also contains C
code that maps memory, selects the task and reports the result.

The x86 model must describe the processor accurately. We catalogued
[101 instruction forms](tests/forms-checker.md) and compared
[158 sampled cases](tests/cosim-checker-results.txt) with real hardware.
All agreed on this host. Sampling cannot establish agreement in every state.

## Is this circular because HOL Light proved the checker correct?

The original prover and the checker use different implementations of
the inference rules. A bug in a proof-generating tactic cannot justify
a bad inference. We still rely on HOL Light’s kernel for the proof
about the checker. A [further result](SOUNDNESS.md#fermat-in-host-arithmetic)
interprets the checked definitions in HOL Light’s own arithmetic under
an explicit assumption about an infinite domain.

## Has it checked its own proof?

**Yes, with a larger traversal stack.** The [384 KiB checker](SELF_CHECK.md)
checked all 14,081,173 claims of its own proof and the proof of the
48 KiB checker used for Fermat. The 48 KiB checker rejects its own proof
with [exit 100 when its work list fills](SELF_CHECK.md#which-image-can-check-the-proof).
The two typed goals are identical, but 38
definitions differ. [Swapping the proofs](benchmark/machine-cross.json)
causes both checks to fail at the first difference.

Run `make self-check` to repeat both successes. A faulty checker might
accept a faulty proof of its own soundness. To look for disagreements,
we also replayed both files with [HOL Light, C and Candle](RESULTS.md#rechecking-the-complete-machine-proofs).
Candle used [temporary hypotheses](SELF_CHECK.md#why-did-candle-need-extra-proof-steps)
and discharged them with ordinary kernel rules.

## Can I check my own HOL Light theorem?

The machine theorem is generic. The [command line](src/typed_launch.c)
selects tasks built into the launcher. For example, after `make reference`
and `make checker` you can run

```sh
build/verified-holtrace prime build/prime.50
```

The `prime` and `multi` [library tasks](SOUNDNESS.md#library-instances)
check `ONE_OR_PRIME` and `JORDAN_SCHOENFLIES_S2` in the theories defined
by those traces. They leave the declaration list empty. If you care
about the meaning of symbols such as `prime`, require their definitions
as the Fermat task does.

To add a target today you need to do some development work.

1. Export a standalone [HOLTrace](https://holtrace.cr.yp.to/) file in the
   [supported profile](SOUNDNESS.md#one-inference-per-claim). Decide
   independently what statement, axioms and definitions you want checked.
2. Specify a [task](proof/typed_task.ml) with a closed Boolean goal,
   three allowed axiom statements and the required declarations. See
   [library examples](proof/typed_libraries.ml) and [Fermat requirements](proof/typed_pins.ml).
   Match the type operator numbers used in the proof.
3. Encode the comparison data, add a launcher selection and rebuild.
   [Jordan’s generator](scripts/multi-goal.py) and [token file](tests/multi.tokens)
   show how to check a generated vector against an independently evaluated one.
4. For a named HOL Light corollary, prove that the vectors encode your
   intended task and specialize [the generic theorem](proof/startup_machine.ml).
   A changed launcher must still meet the entry contract.

## How does this relate to Lean?

The [HOL Light development](https://github.com/hol-light-family/Fermat/blob/65219203458bc475f762099ebee7ca2dec060843/doc/DIFFERENCES.md)
explains which arguments it ported from the [Lean 4 proof](https://github.com/anthropics/fermats-last-theorem/blob/main/PROOF-PATH.md)
and where the proofs differ. The two systems use different logics.
We have no Lean replay measurement here.

## Why measure one core?

It gives us a repeatable comparison in which both programs run on the
same core and read the same bytes. The [segmented reference checker](EXTENSIONS.md#segmented-reference-checker)
addresses how to justify imports between proof segments. The released
machine code checks a single self-contained file.
