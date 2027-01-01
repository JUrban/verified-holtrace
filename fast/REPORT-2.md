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

### On a faster core: below 1 s

Josef Urban ran the kit (`mkkit.sh`, sources of commit 13dae03, the file below) on a
Dell notebook with an Intel Core Ultra 7 258V, one thread on core 2:

| One core, whole process, median of 4 alternating runs | Wall | Range |
|---|---:|---:|
| goals file, huge pages (`-h -g`) | **0.959 s** | 0.945 to 0.964 |
| goals file, 4 KB pages (`-g`) | 1.004 s | 0.998 to 1.009 |
| no goals file, huge pages (`-h`) | 0.956 s | 0.948 to 0.966 |

gcc 14.2.0 `-O3 -march=native`, huge pages on request, governor `powersave`,
0.35 GB. This core takes 0.55 of the time of the Xeon. **Four runs are fewer than
the five that we want for an announcement**, and the version of Linux and the size of
the memory are still to be noted. There is no time from a Zen 4 yet.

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

All of this is with the present kernel.

`prune` drops the type `tybit1` and 25 definitions that the theorem does not
need, so the last two checkers see 98 type definitions and not 99.

**The first version was unsound.** Four holes, found by reading the rules again
and not by random damage, are described in `LOG.md`. Two gaps in the comparison
with the goals file followed. All are fixed and have tests. This is a reason to
want a proof, and a second reader, before trusting it.

## Open

1. A run of at least 5 rounds on the notebook for the record, and a time from a Zen 4.
2. A reading by someone else, and the way to a verified version.
3. More speed, for a margin below 1 s.
