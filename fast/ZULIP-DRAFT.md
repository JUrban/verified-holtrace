Draft for Josef. Not sent. **Do not send yet:** the notebook's times are from a version
with three holes that are fixed now. A third review is running. Take them again first.

---

**FLT checked in under a second on one core (unverified checker)**

An experiment on top of the work of Hanno Becker and Daniel J. Bernstein: a
complete single-core check of the HOL Light proof of Fermat's Last Theorem, from
the three axioms, whole process, one thread, file in the page cache, 0.35 GB:

| Core (median of 15 and 7 runs) | huge pages | 4 KB pages |
|---|---:|---:|
| Intel Core Ultra 7 258V (notebook) | **0.90 s** | 0.93 s |
| Xeon Platinum 8173M | 1.60 s | 1.69 s |

On the same Xeon core the verified `holtrace-statements` takes 15.9 s for the same
proof, written as HOLTrace text, with the same goals file.

* The checker is a small C program and **not verified**. Earlier versions accepted false
  proofs: reading the code found seven holes, which random tests had missed.
* The proof is shortened with Hanno's `holtrace-opt` and converted to a binary
  file of 260 MB, which takes about an hour. This is not in the time, and not trusted.
* The theorem, its definitions and the axioms are compared with a goals file
  written without the proof. This is in the time.
* The accepted steps, written back as HOLTrace text, also pass the verified checkers.

The next questions are the time on a Zen 4, and a verified version.
