# A fast single-core check of Fermat's Last Theorem

**The checker here is unverified.** Start with `REPORT-2.md` for the results and
`FORMAT.md` for the format and the soundness argument. `LOG.md` has the history.

The proof file (260 MB) is **not in git**: it is generated, the format still
changes, and GitHub refuses files above 100 MB. Its SHA-256 is in `REPORT-2.md`.

* To run the check elsewhere, pack the matching checker and proof with
  `./mkkit.sh ../build/flt2s/flt.d OUT.tar.zst`, copy the archive, unpack it and
  start `./run.sh`.
* To make the proof file again, `./build.sh`, then
  `holtrace-opt flt-atg.50 -o default.50 --preset default BEAL_FERMAT_DIRECT`
  (55 minutes, 21 GB) and `../build/flt2s/bin/conv default.50 flt.ls 32768 40`
  (20 s, 4 GB).

A proof file belongs to the version of the checker that it was made for. Another
version refuses it.
