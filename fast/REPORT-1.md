# FLT in under 2 seconds: first report

Newer numbers are in `REPORT-2.md`.

1 January 2027, branch `flt-2s` (local, not pushed). All times are from one
core of the Xeon Platinum 8173M of this machine, whole process, file in the
page cache. **The new checker is an unverified C prototype.**

## Result so far

| Checker | Wall | Memory |
|---|---:|---:|
| holtrace-statements (verified), no goal, 4 KB pages | 14.5 s | 4.27 GB |
| holtrace-opt validate | 18.6 s | 3.67 GB |
| new prototype `chk`, 4 KB pages | 2.06 to 2.18 s | 0.31 GB |
| new prototype `chk -h`, huge pages | 1.82 to 1.98 s | 0.32 GB |

The prototype replays the whole proof of `BEAL_FERMAT_DIRECT` from the three
axioms, and prints the theorem. **It does not yet compare the statement and
the definitions with `tests/fermat-goals.50`**, and it has not had its tests
with damaged files. So these times are not ready for an announcement.

Conversion from `nc.50` takes 15.6 s on one core and gives a file of 225 MB
(`nc.50` has 207 MB). The checker does not trust the converter.

## Scaling

Bernstein's Zen 4 needs 7.35 s for what takes 14.5 s here, if both runs are
without huge pages, which I have not confirmed. Then his machine is about 2.0
times as fast, 2 s there are about 4 s here, and the prototype would need
about 0.9 to 1.1 s there. This is an estimate from one program with a very
different memory use; only a run on that machine can tell.

## Where our checker spends its time on this file

3,000 cycles and 4,100 instructions per inference: comparing instantiated
terms with the claims 25-30%, reading operands 15%, the nameless copy of the
terms 12%, hash probes 10%, search for hints 6%. Huge pages add 12 s of system
time on this host.

## Route

1. An untrusted converter joins inferences to steps "use lemma L": instantiate
   it, discharge hypotheses with other theorems, use it for EQ_MP. 11.9M
   inferences become 7.5M steps. (done)
2. The file says where every term is, or that it is new. The checker compares
   and never searches: no hash table, no parsing of text. (done)
3. Short-lived terms go to a small area that is emptied at fixed points.
   Long-lived terms may not refer to it, which the checker tests when it
   stores them. (done)
4. Goal and definitions against the goal file, damaged files, an argument for
   soundness. (next)
5. Faster: fewer shared filter bits, prefetching, a shorter proof from the
   optimizer.
6. Then the question of verification, to be agreed with Astra. Nothing here
   has been proved.

Expected: under 2 s on the Zen 4 with the present prototype; under 1 s there
is close, and I expect to need step 5 for a safe margin.

The layout ideas (32-byte nodes, filter of free variables, equations as pairs)
come from Hanno Becker's holtrace-fastcheck; `hc.h` is a C version of it under
his licence (`LICENSE-holtrace-opt`).
