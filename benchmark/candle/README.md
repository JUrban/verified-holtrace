# Candle replay experiment

This is an unverified HOLTrace reader for a timing experiment. It calls the Candle kernel on each inference and validates the claimed sequent. It runs only on three pinned inputs. The x86 checker and its proof build do not depend on Candle.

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
for i in 1 2 3 4 5; do
    CPU=17 python3 benchmark/candle/probe.py prime
done
for i in 1 2 3 4 5; do
    CPU=18 python3 benchmark/candle/probe.py segment
    CPU=18 python3 benchmark/candle/probe.py pruned
done
```

For the C comparison, build `build/measure` with `make build/measure`, then use `CPU=17 python3 benchmark/run.py build/holtrace-20261122/holtrace-verify build/prime.50` and [benchmark/segment.sh](../segment.sh).

## Interpretation

The [reader](reader.ml) starts with the bare kernel, adds the ind type and choice constant, and calls the ten pure rules plus the definition and type definition primitives. It permits X only for the typed syntax of ETA_AX, SELECT_AX and INFINITY_AX. It checks the number of registered axioms. The [expected encodings](expected.ml) are statements only. The independent [HOL Light replay](../../scripts/replay.sh) checks them against the named HOL Light theorems with the same [typed serializer](identity.ml). No proof is loaded from that run.

Candle's hypothesis order can differ from the input. The reader first tries exact comparison, then checks both inclusions by structural equality, then by alpha conversion. It retains the kernel's actual theorem. For prime.50 the last theorem must have empty hypotheses, the exact typed ONE_OR_PRIME conclusion and the expected name. The segment runs export the last checked theorem in each file. Neither segment is an FLT proof.

[Candle's guarantee](https://cakeml.org/candle/) concerns the kernel-controlled output of Kernel.print_thm together with its logical context. The harness calls that function and saves the combined output in `build/candle-*.log`. The process also writes ordinary text to stdout. Timing markers and string checks on a combined log are not proof certificates. We did not reproduce the upstream HOL4 machine-code proof or establish its applicability to this exact build.

The reader is restricted to fixed, independently checked inputs with known allocation bounds. It does not enforce every grammar, pending-rule, typedef metadata, name or import constraint. For instance, an incoming rule can replace an unclaimed rule. It has no proof connecting acceptance on arbitrary bytes to the requested target and permitted context. Such a proof and a verified executable would be required to use this route for the project.
