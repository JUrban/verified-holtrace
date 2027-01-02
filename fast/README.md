# A fast single-core check of Fermat's Last Theorem

**The checker here is unverified.** Start with `REPORT-2.md` for the results and
`FORMAT.md` for the format and the soundness argument. `LOG.md` has the history.
`VERIFY.md` has suggestions for a verified version.

Tests: `attack.py` (directed false proofs), `tests.py` (damaged files), `model/` (theorems
evaluated in finite models), `oracle/` (each step derived again by separate code).
`prime.ls` is a small real proof (what it means to be prime, 36,027 steps).

The proof file (260 MB) is **not in git**: it is generated, the format still
changes, and GitHub refuses files above 100 MB. Its SHA-256 is in `REPORT-2.md`.

* To run the check elsewhere, pack the matching checker and proof with
  `./mkkit.sh ../build/flt2s/flt.d OUT.tar.zst`, copy the archive, unpack it and
  start `./run.sh`.
* To make the proof file again, get `flt-atg.50` (1.1 GB, see `../ATG.md`), run
  `./build.sh`, and then

      holtrace-opt flt-atg.50 -o default.50 --no-claims --threads 7 --preset default BEAL_FERMAT_DIRECT
      ../build/flt2s/bin/conv default.50 flt.ls

  The first takes 55 minutes and 21 GB, the second 20 seconds and 4 GB. `conv`
  reads only files without claims. `REPORT-2.md` has the version of `holtrace-opt`.

Use a proof file with the version of the checker that it was made for. Another version
may refuse it, or take longer.
