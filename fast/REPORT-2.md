# FLT in under 2 seconds: second report

1 January 2027, branch `flt-2s` (local, not pushed). Replaces the numbers of
`REPORT-1.md`. **The checker is an unverified C program.**

> **The versions timed on the notebook below were unsound.** A second reader made two
> files that they accept and that prove `F` (see [Holes](#holes)). This is fixed since
> commit f2a2f69, at no cost in time on the Xeon. The FLT proof is not in doubt, as verified
> checkers accept it, but the notebook's times must be taken again with the fixed version.

## Result

A complete check of `BEAL_FERMAT_DIRECT` from the three axioms of HOL Light on one core.
The theorem, its definitions and the axioms are compared with `tests/fermat-goals.50`.
Wall time of the whole process, one thread, file in the page cache, 0.35 GB of memory.

### Notebook, Intel Core Ultra 7 258V (up to 4.8 GHz), core 2: **0.895 s**

| Median of 15 alternating runs | Wall | Range |
|---|---:|---:|
| goals file, huge pages (`-h -g`) | **0.895 s** | 0.873 to 0.911 |
| goals file, 4 KB pages (`-g`) | 0.933 s | 0.916 to 0.950 |
| no goals file, huge pages (`-h`) | 0.894 s | 0.869 to 0.902 |

Run by Josef Urban with `flt-check-4.tar.zst` (sources of commit c3179c3). Linux
6.14.0-37, 30 GB, gcc 14.2.0 `-O3 -march=native`, huge pages on request (`madvise`),
governor `powersave`. All 45 runs took less than 1 s. An earlier version (13dae03)
took 0.963 s and, with 4 KB pages, 1.008 s, also in 15 runs.

### Xeon Platinum 8173M, core 40: 1.60 s

| Median of 7 alternating runs | Wall | Range |
|---|---:|---:|
| goals file, huge pages | 1.60 s | 1.59 to 1.61 |
| goals file, 4 KB pages | 1.69 s | 1.69 to 1.70 |
| no goals file, huge pages | 1.60 s | 1.59 to 1.62 |
| version 13dae03 in the same series, goals file, huge pages | 1.68 s | 1.68 to 1.71 |

Commit d2be544; c3179c3 differs only in how the program gets its stack. Linux 7.0.0-44,
gcc 13.3.0. The level drifts between series: later ones gave 1.63 and 1.66 s.
The fixed version (934d5c8) took 1.63 s, and c3179c3's kernel 1.66 s, in one series of 7.

For comparison on the Xeon, the same proof written as HOLTrace text (`exp`, with claims
added): `holtrace-statements` (verified) with the goals file 15.9 s, the C checker 23.0 s;
without claims, `holtrace-opt validate` (verified) 17.5 s. One run each, 4 KB pages. For
`flt-atg-opt.50`, medians of 3: 14.5 s without the goal, 25.0 s and 18.6 s.

There is no time from a Zen 4 or from ARM hardware yet.

## What is not in the time

| Preparation, all untrusted | Time | Memory |
|---|---:|---:|
| `holtrace-opt --preset default` on `flt-atg.50` (commit 956aa55) | 54:43 min | 20.7 GB |
| `conv` to the binary file, 260,322,904 bytes, 7.8M steps | 19 s | 4.1 GB |

SHA-256 of `opt/default.50`: `454fe388811f12d10866d45253df2b447cdb40ef9af417845de46870452956d2`
SHA-256 of the present `flt.d`: `977788934706e2f7d8c183e97912a04b70237a155c68a5f1e2b8ea9a49391b49`
SHA-256 of the proof file of version 13dae03: `e325af98d986f107c912c2ab81f537186c10caaf8092b1a953c75b81553f5c39`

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
| 95 false and 23 true small proofs, 5 goals files (`attack.py`), 57 more files (`model/defs.py`) | all as expected |
| 108 million accepted random steps (359 million with f2a2f69) that make a theorem, each theorem evaluated in small finite models unless it is large (`model/run.sh`) | no violation |
| 30,000 damaged copies of a small proof, 200 of FLT | none accepted without a valid export |
| 300 damaged goals files | none accepted with another statement |

All of this is with the present checker (ac1df24) and proof file (seeds 71, 7, 10).

`prune` drops the type `tybit1` and 25 definitions that the theorem does not
need, so the last two checkers see 98 type definitions and not 99.

## Holes

Eight holes in the kernel and four gaps in the comparison with the goals file were found so
far, **those in the kernel all by reading, none by random damage of files**:

| Found by | What |
|---|---|
| me, reading every rule again | 4 in the first kernel: an unused result of a comparison, a constant that kept its type, steps after the end, an undefined type operator |
| damaged goals files | types in the head of a definition were not compared; a second request was ignored |
| a second reader (another Claude agent) | a counter of binders could wrap; names beyond 27 bits looked the same. Both gave `F` |
| the same reader, second time | a file could name node 0, which means "no right side": `F` again, with 560 bytes. One flag for a constant and a type of the same name in the goals file |
| a third reader | a file that is changed during the run could lose a hypothesis; the type variables on an `A` line were not compared |

Three weaknesses of the last kind, without a file that uses them, were fixed as well. Each
hole has a test in `attack.py`. `LOG.md` has the details. The second
reader also wrote a fuzzer that evaluates theorems in finite models (`model/`), which finds
the last hole at once. The third
reader found no file that is accepted wrongly, with a second checker that shares no code with the
kernel. This history is the best reason for a proof in HOL Light.

## Open

1. The notebook's times with the fixed version, and a time from a Zen 4.
2. A reading by someone else (one is running), and the way to a verified version
   (`VERIFY.md` has suggestions).
3. More speed, for a margin below 1 s.
