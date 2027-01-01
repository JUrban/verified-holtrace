Draft for Josef. Not sent. Better with a time from a faster machine first.

---

**FLT checked in 1.75 s on one core (unverified checker)**

An experiment on top of the work of Hanno Becker and Daniel J. Bernstein: a
complete single-core check of the HOL Light proof of Fermat's Last Theorem, from
the three axioms, in 1.75 s on a Xeon Platinum 8173M (median of 7 runs, whole
process, file in the page cache, 0.34 GB, huge pages; 1.89 s without). The
verified `holtrace-statements` takes 14.5 s for the original trace on the same core.

* The checker is a small C program and **not verified**. An earlier version had
  soundness bugs that we found by review.
* The proof is shortened with Hanno's `holtrace-opt` and converted to a binary
  file of 260 MB, which takes about an hour. This is not in the time, and not trusted.
* The theorem, its definitions and the axioms are compared with a goals file
  written without the proof. This is in the time.
* The accepted steps, written back as HOLTrace text, also pass the verified checkers.

The next questions are the time on a faster core, and a verified version.
