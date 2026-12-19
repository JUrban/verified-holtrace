# Shorten the proof of Fermat’s Last Theorem

The score is the **number of theorem claims** in a complete HOLTrace 1
file accepted from the beginning by the [released checker](README.md#reproduce).
Lower is better. The original [project specification](HANDOFF.md)
remains the reference for checker verification.

## Fixed task and checkers

* Use the `fermat` task, with the [independent closed statement](proof/plain_fermat.ml),
  eta, choice and infinity, and [26 required declarations](proof/typed_pins.ml).
  The checker validates the remaining definitions and type definitions
  in the trace. No imports, cached theorem tables or extra axioms.
* Use `build/verified-holtrace` from `make checker`. The proof covers
  its 26,621-byte `.ht_start` section, SHA-256
  `a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f`.
  Use the same executable for the candidate and control. The
  [scorer](benchmark/challenge.py) extracts this section from the ELF,
  checks it against the release and records both executable hashes.
* Bernstein’s unmodified `holtrace-verify` must also accept the same
  bytes. Count the `t` records, reported as `thms`. The inference count
  can differ because a constant declaration can lack a theorem record.
  The fixed x86 task checks which theorem the proof establishes.
* Producers are untrusted. Change derived rules, tactics, mathematical
  arguments, proof sharing, layout or postprocessing. Include a command
  to reproduce the whole file, starting from the documented inputs.
  Charge all new supporting lemmas to the final score. Standalone
  savings can overlap, so measure each combination after pruning.
* Report size in bytes, SHA-256, elapsed seconds and peak RSS for both
  programs. Time fresh processes serially on one CPU with warm input,
  including startup, allocation, input and exit. Generate the proof
  outside the timer. Keep the original pruned file as the control.
  Compare independently proved checker changes on a fixed file in a
  separate experiment.

## Reproduction

Start with [setup](README.md#reproduce) and the [single-file FLT
proof](README.md#single-file-conversion) through `make prune-fermat`.
Choose an available CPU in place of 17. To score another candidate
after building `make checker build/measure`, run

```sh
CPU=17 python3 benchmark/challenge.py --control build/fermat-pruned.50
CPU=17 python3 benchmark/challenge.py --reverse path/to/candidate.50
```

Each command runs both checkers once. Inspect the reported program
hashes, host, CPU, input hash and verdicts together. A single pair
is a measurement of that run. Use repeated alternating pairs for
claims about small timing differences.

## Measurements

CPU 17, Intel Xeon Platinum 8173M, warm local input, no page advice.
Each row reports one pair. The control ran C first and the candidates
ran x86 first. Other cores were doing proof production. The
[five-pair release study](RESULTS.md#combined-checker-without-page-advice)
remains the primary speed comparison.

| Certificate | Claims | Bytes | x86 s | C s | x86 peak KiB | C peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| [Original pruned](benchmark/challenge-control.json) | 109,639,392 | 3,915,837,298 | 69.11 | 126.48 | 21,136,696 | 23,052,332 |
| [Seven reductions](benchmark/challenge-data.json) | 80,136,980 | 3,072,656,638 | 60.12 | 109.00 | 17,672,768 | 19,585,708 |

The [first seven reductions](benchmark/REDUCTIONS.md) use the existing
proof stream. [Source attribution](benchmark/PRODUCER.md) identifies
the cost of the cyclotomic class number proof within that stream.
