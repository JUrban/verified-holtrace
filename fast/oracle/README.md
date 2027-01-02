# A separate check of the kernel, step by step

Written by the reader of the third and fourth review. `oracle.py` derives every step that the kernel accepts a second
time, with terms as structures (de Bruijn) and the plain rules of HOL Light. It shares no code with the kernel. The
substitution of a lemma step is taken from the kernel, but only as a witness: the instance is computed here.

    ./run.sh [MINUTES=9] [PROCESSES=4] [FIRST SEED=1]     everything, normal window and 64 words; prints what is wrong
    python3 teeth.py [THREADS=3] [NAME..]                 do the tools notice a broken kernel? names, or step tab goal window

All sources are taken from the parent directory (`kern.h kdefs.h goal.h chk.c attack.py prime.ls model/`).
`run.sh` and `teeth.py` build in a temporary directory. To run one tool by hand, build into `build/` (or set `BIN`):
`chk`, `chk64` (`-DKWIN=64u`), `chkall` (`-DKWIN='(1u<<30)'`) from `../chk.c`, and `step` from `step.c` with `-I..`.

| File | What it does |
|---|---|
| `step.c` | runs a file in the real kernel; before each step K damaged variants from a snapshot; writes all accepted steps. Serves the file in place of `pread`, with short counts, and reports a byte that is read twice |
| `oracle.py` | checks that output: node types, filter bits, free variables, persistence, each rule, definitions, type definitions, tables |
| `gen.py` | random whole files with tables, levels, definitions, type definitions, type instances; `wild`: with wrong choices and damaged words |
| `fuzzo.py` | makes `../model/fuzz.c` write its accepted steps for `oracle.py` (few filter bits, all shapes of lemma steps) |
| `goaldiff.py` | `goal.h` against a separate reading of the goals file, up to bound names; exact and damaged goals files |
| `axfix.py` | the same for proofs with the three axioms, `ONE_ONE` and `ONTO`, each changed in one place |
| `aline.py` | the type variables at the end of an A line: types with 0 to 6 of them, 353 lines |
| `window.py` | long steps at each place of the window's border, END before the end, cut files, prefetch lists, header words; three window sizes must agree |
| `live.py` | the file is changed, cut, made longer or replaced while `chk` runs |
| `big.c` | 2^32-1 words of steps and of prefetch lists through the real `krun()` (the file is not stored) |
| `teeth.py` | breaks the code in one place at a time |

A line with `VIOLATION`, `ACCEPTED, but` or `WRONG` is a finding. "refused by chk only" is none: the kernel is stricter
(unused lines of a goals file, format).

## What this does not reach

* Limits of the kernel: 2^22 nursery nodes, 2^27 nodes, 2^30 words of sets, 2^20 definitions, `KST`. By reading only;
  `window.py` has one step with 65536 hypotheses and 65535 pairs.
* Loss without harm: the tools look for wrong acceptance. A right step that is refused is seen only if it comes from
  `gen.py clean`, `window.py` or `prime.ls`.
* The meaning of the goals file's format (HOLTrace 1) is taken from `goal.h` and a sample. An error that `goal.h` shares
  with the exporter is not seen. Goals files are trusted; their terms are not checked to be well-typed when not used.
* `oracle.py` sees the kernel's nodes and theorems through `step.c`, which includes `kern.h`; `krun()` itself runs only
  in `window.py`, `live.py`, `big.c` and `goaldiff.py`.
* `teeth.py` takes about 20 minutes with 3 threads. It reports these as not caught, and they are harmless, as another check or
  an invariant implies them: `def_nursery` (`newthm`), `names_nolvl` (END counts), `types_arity` (limit of arguments),
  `tdef_isvar` (the next check), `tdef2_var` (still an instance), `valof_no_BT` (the bit is in `BV` and in the pattern),
  `wset_always` (equal size and nothing added: equal sets), `kmore_slides` (no pointer into the window is kept across a
  `more()`), `step_end` (END needs `KP == KPEND`), `tinst_right_side` (a hole only together with node 0).
* Not caught and not harmless, so these places rest on reading and on `../model/defs.py`: `pin_shared`, `pin_shared2` (a constant
  and a type of the same name in a goals file) and `tdef2_name` (another constant in place of abs; the generator makes none
  of the right type).
