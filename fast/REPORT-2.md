# FLT in under 2 seconds: second report

1 January 2027, branch `flt-2s` (local, not pushed). Replaces the numbers of
`REPORT-1.md`. **The checker is an unverified C program.**

## Result

A complete check of `BEAL_FERMAT_DIRECT` from the three axioms of HOL Light, on
one core of this Xeon Platinum 8173M, takes **1.75 s**: the theorem, its
definitions and the axioms are compared with `tests/fermat-goals.50`.

| One core, whole process, median of 7 alternating runs | Wall | Range |
|---|---:|---:|
| goals file, huge pages (`-h -g`) | 1.75 s | 1.73 to 1.82 |
| goals file, 4 KB pages (`-g`) | 1.89 s | 1.85 to 1.91 |
| no goals file, huge pages (`-h`) | 1.77 s | 1.74 to 1.80 |

The goals file costs less than the noise. Memory 0.34 GB. File in the page
cache. Linux 7.0.0-44, gcc 13.3.0 `-O3 -march=native`, huge pages on request
(`madvise`), governor `powersave`.

For comparison here: `holtrace-statements` (verified) 14.5 s without the goal
and 4 KB pages, `holtrace-opt validate` (verified) 18.6 s, the C checker 25.0 s.
Those times are for the original trace.

**Below 1 s is not shown.** I estimate 0.9 s for a Zen 4 at 4.3 GHz. This rests on
one program that ran about twice as fast there, and on the guess that it ran
without huge pages. It needs a measurement.

## What is not in the time

| Preparation, all untrusted | Time | Memory |
|---|---:|---:|
| `holtrace-opt --preset default` on `flt-atg.50` (commit 956aa55) | 54:43 min | 20.7 GB |
| `conv` to the binary file, 260,190,168 bytes, 7.8M steps | 20 s | 4.1 GB |

SHA-256 of `opt/default.50`: `454fe388811f12d10866d45253df2b447cdb40ef9af417845de46870452956d2`
SHA-256 of `flt.d`: `e325af98d986f107c912c2ab81f537186c10caaf8092b1a953c75b81553f5c39`

`conv` gives the same file each time.

## Why it is fast

The converter tells the kernel where everything is, so there is no hash table,
no search and no parsing. 11.9M inferences become 7.8M larger steps, mostly
"use this theorem with these values and premises". `FORMAT.md` has the format and
the argument why it is sound.

## Checks

| Check | Result |
|---|---|
| The accepted steps of this file, exported as HOLTrace text | `holtrace-opt validate`: valid, 11,916,731 inferences, 3 axioms, 5,381 definitions |
| The same with claims, `holtrace-statements --expect 1` with the goal | accepted |
| The same, C `holtrace-verify` | verified, 11,909,776 inferences |
| Hanno's 160 test files | 121 of 121 invalid refused; 19 of 39 valid accepted, the others have claims, which `conv` does not read |
| 81 false and 21 true small proofs, 5 goals files (`attack.py`) | all as expected |
| 20,000 damaged copies of a small proof, 200 of FLT | none accepted without a valid export |
| 600 damaged goals files | none accepted with another statement |

All of this is with the present kernel, except the 200 damaged copies of FLT: they
were made before the lemma step was split by shape, and are being repeated.

`prune` drops the type `tybit1` and 25 definitions that the theorem does not
need, so the last two checkers see 98 type definitions and not 99.

**The first version was unsound.** Four holes, found by reading the rules again
and not by random damage, are described in `LOG.md`. Two gaps in the comparison
with the goals file followed. All are fixed and have tests. This is a reason to
want a proof, and a second reader, before trusting it.

## Open

1. A measurement on a faster machine (`mkkit.sh` packs what is needed).
2. The damaged copies of FLT with the present kernel (running).
3. A reading by someone else, and the way to a verified version.
4. More speed, for a margin below 1 s.
