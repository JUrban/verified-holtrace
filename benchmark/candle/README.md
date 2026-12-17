# Candle replay experiment

This is an unverified HOLTrace reader for a timing experiment. It calls the Candle kernel on each inference and validates the claimed sequent. It runs only on three pinned inputs. The x86 checker and its proof build do not depend on Candle.

## Measurements

The [raw results](results.json) are five fresh processes per condition on an Intel Xeon Platinum 8173M. Each input used the same logical CPU for C and Candle, CPU 17 for prime and CPU 18 for both segment variants. The host also ran proof and trace-generation jobs. The C segment runs were collected earlier. Times in seconds are medians, with the full replay range in parentheses.

| Input | Claims | C wall | Candle startup | Candle replay (range) | Candle wall | Replay / C wall |
|---|---:|---:|---:|---:|---:|---:|
| prime.50 | 91,068 | 0.079 | 7.55 | 0.265 (0.265–0.267) | 7.97 | 3.37× |
| Fermat segment 1 | 11,161,282 | 10.13 | 10.89 | 58.50 (58.45–64.09) | 71.08 | 5.78× |
| Segment 1 pruned | 6,739,925 | 6.36 | 11.00 | 36.62 (36.49–36.84) | 48.84 | 5.76× |

The replay comparison leaves out the cost of starting the interactive environment and exporting the result. Comparing whole processes gives 7.02× and 7.68× C on the two segment inputs. A standalone checker could avoid the interactive startup. These data do not predict the speed of a future verified CakeML reader or full FLT.

| Input | Candle heap setting (MiB) | Max RSS (KiB) | Different hypothesis order |
|---|---:|---:|---:|
| prime.50 | 1,536 | 1,595,104 | 140 |
| Fermat segment 1 | 16,384 | 16,799,276 | 52,693 |
| Segment 1 pruned | 10,240 | 10,507,620 | 44,491 |

In [one additional run](pruned-5120.json) with half the pruned heap, all 6,739,925 claims still passed. Peak RSS fell to 5,265,080 KiB and replay took 45.23 seconds. Reproduce with `CPU=18 CANDLE_HEAP_MIB=5120 make candle-pruned`. This is a sensitivity check only. The minimum feasible heap and the size of the live set are unknown.

Requiring literal hypothesis order first failed on line 1045 of prime.50. Checking both inclusions resolved the mismatches on all three inputs. All conclusions matched structurally. These counts compare actual Candle kernel results with wire claims. The [Model comparison](../../RESULTS.md#comparing-hypothesis-lists) uses a different hypothesis union operation.

## Reproduce

Run from the repository root on x86-64 Linux. Dependencies include Bash, Python 3.10 or later, Git, curl, patch, GCC, tar and Make. Keep the CPU argument within the host's available set. Use one job at a time for the measurements.

```sh
make reference
make candle-setup
CPU=17 make candle-prime
# With the first unpruned cut and benchmark/segment.sh output available
CPU=18 make candle-segment
CPU=18 make candle-pruned
```

[Setup](../../scripts/candle.sh) pins [Candle 1ce3c40](https://github.com/CakeML/candle/tree/1ce3c4022c41517228c66d61cee6a4ee4918d174) and the x64 compiler archive from CakeML regression build 3755. It checks the archive digest before applying the upstream build recipe, including its FFI changes. On the measurement host, a second checkout built an identical cake executable with SHA-256 `ab010d4e78b14a8915e9764ea8098a7c36f9dc2755e6018caeb77b1861acb934`.

[probe.py](probe.py) checks each input digest, launches a fresh process pinned to one logical CPU and records time from the host. Startup includes preparing the heap, booting the interactive compiler, loading the kernel interface and compiling the reader. Replay includes array allocation, file I/O, decoding, kernel calls, statement checks and counts. The prime run also checks its exact typed target. Total wall time includes startup, replay, kernel export and process exit. The input digest pass happens before timing and warms the page cache. The intervals are based on observing output markers, so there is some pipe and scheduling noise. Peak RSS includes the runtime heap. It is not a measurement of live terms.

For five fresh samples per input, use

```sh
set -e
for target in prime segment pruned; do
    : >"build/candle-$target.jsonl"
done
for i in 1 2 3 4 5; do
    CPU=17 python3 benchmark/candle/probe.py prime >>build/candle-prime.jsonl
done
for i in 1 2 3 4 5; do
    CPU=18 python3 benchmark/candle/probe.py segment >>build/candle-segment.jsonl
    CPU=18 python3 benchmark/candle/probe.py pruned >>build/candle-pruned.jsonl
done
python3 benchmark/candle/report.py >build/candle-results.json
```

The report pairs the runs with the archived [prime](prime-c.json) and [segment](../segment.json) C results by SHA-256, logical CPU, line count and theorem count. For a fresh C comparison, build `build/measure` with `make build/measure`, then use `CPU=17 python3 benchmark/run.py build/holtrace-20261122/holtrace-verify build/prime.50` and [benchmark/segment.sh](../segment.sh). The C timing script uses Python 3.11 or later. Compare times on the same host.

## Interpretation

The [reader](reader.ml) starts with the bare kernel, adds the ind type and choice constant, and calls the ten pure rules plus the definition and type definition primitives. It permits X only for the typed syntax of ETA_AX, SELECT_AX and INFINITY_AX. It checks the number of registered axioms. The [expected encodings](expected.ml) are statements only. The independent [HOL Light replay](../../scripts/replay.sh) checks them against the named HOL Light theorems with the same [typed serializer](identity.ml). No proof is loaded from that run.

Candle's hypothesis order can differ from the input. The reader first tries exact comparison, then checks both inclusions by structural equality, then by alpha conversion. It retains the kernel's actual theorem. For prime.50 the last theorem must have empty hypotheses, the exact typed ONE_OR_PRIME conclusion and the expected name. The segment runs export the last checked theorem in each file. Neither segment is an FLT proof.

[Candle's guarantee](https://cakeml.org/candle/) concerns the kernel-controlled output of Kernel.print_thm together with its logical context. The harness calls that function and saves the combined output in `build/candle-*.log`. The process also writes ordinary text to stdout. Timing markers and string checks on a combined log are not proof certificates. We did not reproduce the upstream HOL4 machine-code proof or establish its applicability to this exact build.

The reader is restricted to fixed, independently checked inputs with known allocation bounds. It does not enforce every grammar, pending-rule, typedef metadata, name or import constraint. For instance, an incoming rule can replace an unclaimed rule. It has no proof connecting acceptance on arbitrary bytes to the requested target and permitted context. Such a proof and a verified executable would be required to use this route for the project.
