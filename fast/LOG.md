# Work log: FLT in under 2 s, then under 1 s

Branch `flt-2s`, local only. Newest entries at the end. Times are UTC.
Data and builds are in `build/flt2s/` (not in git).

## 2027-01-01 Setup and baseline

* Host: Xeon Platinum 8173M (Skylake-SP), 2 sockets, shared with other users,
  251 GB RAM of which most is page cache and other users' shared memory.
  User-mode cycles over user time give about 3.2 GHz in these runs.
* `flt-atg-opt.50` has the SHA-256 of the handoff (55818277…fb98a), the file
  without `t` lines also (f4023b5f…2318).
* holtrace-opt is at 956aa55, built with rustc 1.101.0.
* Baseline (`baseline.json`, medians of 3, CPU 40):

| Checker | Wall | User | System |
|---|---:|---:|---:|
| holtrace-statements, FLT goal, huge pages | 27.2 s | 15.0 | 12.4 |
| holtrace-statements, no goal, huge pages | 25.2 s | 12.2 | 13.1 |
| holtrace-statements, no goal, 4 KB pages | 14.5 s | 11.4 | 3.1 |
| C holtrace-verify | 25.0 s | 22.7 | 2.3 |
| holtrace-opt validate (no `t` lines) | 18.6 s | 16.3 | 2.4 |

* Scaling: this host is close to the VM of the handoff (14.5 against 15.8 s,
  25.0 against 21.7 s, 18.6 against 17.2 s). If Bernstein's 7.35 s was also
  without huge pages, his Zen 4 is about 2.0 times as fast as this host. So 2 s there is
  about 4.0 to 4.3 s here, and 1 s about 2.0 to 2.15 s.
* Huge pages cost 12 s of system time here. I suspect compaction, as the
  memory is full of page cache. A small working set avoids this.
* Profile of our checker (user time, `engine_profile.py`): 3,000 cycles and
  4,100 instructions per inference. Comparing instantiated terms with claims
  about 25-30%, reading numbers and operands 15%, the nameless copy of the
  terms 12%, hash probes 10%.

## 2027-01-01 C version of the fastcheck layout (`hc.c`)

Accepts `nc.50` (11,917,380 inferences) in 5.2 s user, 13.0 s wall, the
difference being the kernel looking for huge pages for 29M term nodes.

Statistics per file: 81.6M applications built, 54.4M of them exist already;
61.6M nodes visited by INST; 21.9M by comparisons up to bound names; 38.3M to
find out if an abstraction still has a variable free. 1.8M of 2.1M DEDUCT
steps are followed by the EQ_MP that makes them PROVE_HYP. Most results of
INST are used once, by DEDUCT or EQ_MP. 75% of the theorems are dead after
two more steps.
