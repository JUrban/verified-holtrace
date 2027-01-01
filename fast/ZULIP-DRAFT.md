Draft for Josef. Not sent. The notebook's times are from 4 runs: repeat with at
least 5 first and put in the new numbers.

---

**FLT checked in under a second on one core (unverified checker)**

An experiment on top of the work of Hanno Becker and Daniel J. Bernstein: a
complete single-core check of the HOL Light proof of Fermat's Last Theorem, from
the three axioms, whole process, file in the page cache, 0.35 GB:

| Core | huge pages | 4 KB pages |
|---|---:|---:|
| Intel Core Ultra 7 258V (notebook) | 0.96 s | 1.00 s |
| Xeon Platinum 8173M | 1.75 s | 1.89 s |

On the same Xeon core the verified `holtrace-statements` takes 14.5 s for the
original trace.

* The checker is a small C program and **not verified**. An earlier version had
  soundness bugs that we found by review.
* The proof is shortened with Hanno's `holtrace-opt` and converted to a binary
  file of 260 MB, which takes about an hour. This is not in the time, and not trusted.
* The theorem, its definitions and the axioms are compared with a goals file
  written without the proof. This is in the time.
* The accepted steps, written back as HOLTrace text, also pass the verified checkers.

The next questions are the time on a Zen 4, and a verified version.
