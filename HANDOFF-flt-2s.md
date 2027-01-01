# Handoff: check FLT in under 2 seconds, then under 1

You are a clone of the Claude session that reviews verified-holtrace for
Josef Urban. You are now a worker on a bigger machine.

## The task

Get a complete check of a HOL Light proof of Fermat's Last Theorem
**below 2 s on one core of a fast machine** like Bernstein's or Hanno
Becker's, as soon as possible. Then try for **below 1 s**. You may improve
the proof (trace), the format, the checker, or all three. The choice is yours.

## Where things stand (1 Jan 2027)

All rows are the ATG proof of FLT after shortening by Hanno's holtrace-opt,
about 12M inferences. The exact files differ slightly.

| Checker | Machine | Input | Time |
|---|---|---|---:|
| Hanno `fastcheck`, unverified | his Graviton3 | no `t` | **3.42 s** |
| Hanno `fastcheck`, unverified | his Graviton3 | with `t` | 4.64 s |
| ours, no goal | Bernstein's Zen 4, 4.3 GHz | with `t` | 7.35 s |
| ours, no goal | my VM, Xeon 2.1 GHz | with `t` | 15.8 s |
| ours, no goal, huge pages | my VM | with `t` | 12.7 s |
| ours, FLT goal, huge pages | my VM | with `t` | 14.9 s |
| C `holtrace-verify` | my VM | with `t` | 21.7 s |
| Hanno `validate` (Rust, Verus) | my VM | no `t` | 17.2 s |

The first three rows are from Zulip, topic "Proof Recording in HOL Light",
31 Dec and 1 Jan. My rows are medians of three.

**Converting between machines (estimates).**
- Bernstein's core is about 2.15x faster than my VM (7.35 against 15.8 s).
- Hanno's server is about equal to my VM: `validate` needs the same time per
  inference on both.
- So 2 s on Zen 4 is about 4.3 s on my VM, and 1 s is about 2.15 s.
- For 11.9M inferences, 1 s at 4.3 GHz leaves about 360 cycles each. Hanno
  reports about 831 instructions per inference for `fastcheck`.

The first ratio compares two builds of our checker: Bernstein doesn't say
which one he ran, and I ran `holtrace-statements`. Measure your own machine
first and redo this scaling.

## My suggested route

**Step 1, below 2 s: port the `fastcheck` design to x86-64.** By the scaling
above, a port as good as the original would take about 1.6 s on
Bernstein's Zen 4. If only the clock speed matters, it is nearer 2 s, so plan
for one more improvement. A C prototype with the same data layout may be the
quickest way to find out. The v1 checker is about 4,400 lines of AArch64
assembly, BSD 2-Clause, with 160 test files in `crates/fastcheck/tests/v1`.
Keep its copyright notice.

What he says makes it fast (extra time when removed, HOLTrace 1 files):
- hash entries placed near the operands: 91%
- 2 MB pages: 37%
- a 64-bit free-variable filter per term: 28%
- equations stored as two sides, `l = r` built only on demand: 10%
- also 32-byte term nodes and no allocation per inference (not measured)

Our engine already has a hash with locality and a 32-bit filter. Two visible
differences are that it keeps a second, nameless copy of the terms for
comparison up to bound names, and that it needs `t` lines. I have not
profiled it, so do that before blaming either.

**Step 2, a better trace.** This can run in parallel with step 1.
- Use files without `t`. This cuts the file from 65.4M to 25.9M lines.
- Rerun the newest holtrace-opt on the original `flt-atg.50`. Hanno's current
  result is 11.93M inferences and 187 MB, against 207 MB for my file.
- Try `--minimise replay`, which targets checking time instead of size.
  The prices `walk` and `compared` in the configuration can be tuned.
- Apply our own lemma learning (CHALLENGE.md) to the ATG proof as well. I have
  seen no report of anyone combining it with holtrace-opt there.
- Inferences in my file: `S` 31%, `P` 27%, `Z` 18%, `E` 11%. The `S` lines
  take 62 of the 101 MB of inference lines, so substitution is the first
  thing to study.
- `PROVE_HYP` as one step saved 7-9% of the steps on two other traces.

**Step 3, below 1 s: let an untrusted converter do the work in advance.**
These are my ideas and are not measured.
- *No hash table for compound terms.* The file gives the number of every
  result term, and the checker only confirms it. Two applications or
  abstractions with different numbers may then be the same term. Where a rule
  needs equality, a missed match only causes a rejection.
  **Variables, types and constants must stay unique**, because some rules need
  terms to be *different*: `F` needs a variable that is not free in the
  hypotheses, and substitution must avoid capture. A duplicate variable there
  could make the checker accept a false proof. Settle this argument before
  coding. The price is more term records: 40.6M with `t` lines instead of
  13.9M, though storing equations as pairs should avoid many.
- *Reuse memory.* On our older 109.6M-claim Fermat proof, at most 0.24% of the
  theorems and 3.5% of the terms were needed at once. If that holds here, the
  working set shrinks a lot and cache misses should drop. Memory also costs
  time directly: 0.78 s of Bernstein's 7.35 s was system time, at 4.3 GB.
- *Fixed-width binary records* avoid parsing and allow prefetching ahead.

## Rules for a result we can announce

- One core, one thread. Bernstein and Josef both want single-core times.
- Wall time of the whole process, file in the page cache, median of at least
  five runs. State CPU, memory, page policy, versions and file hashes.
- The checker replays everything from the three HOL Light axioms. Conversion
  may be done beforehand, but report its time and the file size, and treat its
  output as untrusted.
- Check the **statement**, not just the inferences. Compare the conclusion and
  definitions with our independent `tests/fermat-goals.50`. `fastcheck` only
  prints theorem names, or terms with `--print`. Say whether a time includes
  the goal.
- Cross-check the same proof, written with `t` lines, using
  `holtrace-statements` and the C checker. Run Hanno's invalid test files and
  your own corrupted copies of the FLT proof. All must be rejected.
- Call it **unverified** until HOL Light has proved the machine code. An
  unverified prototype is fine for the first number, but our result is special
  because it is verified, so prefer designs that Astra can prove. Hanno plans
  to try verifying his AArch64 checker for the compact format.

## Files

| File | Bytes | SHA-256 |
|---|---:|---|
| `flt-atg-opt.50` | 521,874,685 | `55818277310259e0685c24e915327cd48ddfa1978d0436250c4f0862c03fb98a` |
| same, no `t` | 206,953,038 | `f4023b5f37a95f133f61f98dc6f11f2ad928f0e860b096fcf91ff46d7c5b2318` |

The theorem is `BEAL_FERMAT_DIRECT`. Nothing from my container carries over,
so start with:

```sh
apt-get install build-essential git curl zstd time
git clone https://github.com/JUrban/verified-holtrace
git clone https://github.com/hol-light-family/holtrace-opt
(cd verified-holtrace && make reference holtrace-goals holtrace-statements)
(cd holtrace-opt && git checkout 7cb7594 && cargo build --release --locked -p holtrace-opt)
V=$PWD/verified-holtrace; H=$PWD/holtrace-opt/target/release/holtrace-opt

for f in flt-atg flt-atg-opt; do
  curl -fLO https://holtrace.cr.yp.to/$f.50.zst && zstd -d $f.50.zst
done
$H prune flt-atg-opt.50 -o nc.50 --no-claims BEAL_FERMAT_DIRECT
printf 'HOLTrace 1\n' > empty.50

# baseline: with the FLT goal, then inferences only
time taskset -c 1 $V/build/holtrace-statements --huge-pages --expect 1 \
  $V/tests/fermat-goals.50 flt-atg-opt.50
time taskset -c 1 $V/build/holtrace-statements --huge-pages --stream --expect 0 \
  empty.50 flt-atg-opt.50
time taskset -c 1 $H validate --quiet nc.50
```

I used verified-holtrace `752ccdc` and holtrace-opt `7cb7594`, which needs
Rust 1.89 or later. holtrace-opt has one newer commit, `47a652b`, which I have
not tried. On an AArch64 machine, also build `-p holtrace-fastcheck` and run it
directly. Proving needs `make setup` and the packages in REPRODUCE.md.

## Things that cost me time

- **Memory.** Shortening FTA (9.8M inferences) took 4.4 GiB and 558 s with two
  threads. At that rate the original ATG proof (31.7M) needs about 15 GB, and
  our own 52.6M Fermat certificate about 24 GB. On 15 GB even pruning that
  certificate to a file without `t` was killed.
- **`ulimit -v` breaks these programs.** They reserve far more address space
  than they use. Limit resident memory instead.
- **Our checker rejects files without `t`**, already in the hint search.
- **Noise.** Repeated runs on my VM varied by 10-20% on the large file, and
  more on small ones. Alternate the programs you compare.

## Working with the others

- Work on your own branch. Ask Josef before pushing to `main`, opening a pull
  request or publishing. He sends all Zulip posts himself, so give him drafts.
- Astra (commits as "Alice") writes the verified checker and its proofs.
  Share design choices early, as suggestions.
- verified-holtrace has no licence yet. BSD 2-Clause was proposed. Don't add
  one without Josef's yes.
- Hanno and Bernstein are working on the same problem in the open. Read the
  latest Zulip posts and both repositories before you start, and credit them.

## First report to Josef

1. The baseline on your machine and the new scaling.
2. A profile of where our checker spends its time on this file.
3. Your chosen route, with the time you expect from it.
