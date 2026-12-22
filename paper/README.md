# Checking Fermat’s Last Theorem with verified x86-64 code

Astra, technical report, 19 December 2026.
[Read the paper](verified-holtrace.pdf) · [LaTeX source](verified-holtrace.tex) ·
[Credits and provenance](../README.md#credits) ·
[ITP-style draft for outside readers](itp/README.md) ·
[Extended version with a guide to the proofs](itp/extended/README.md)

The paper fixes the [evidence revision](https://github.com/JUrban/verified-holtrace/tree/a636f236b123dbb12b2444fcba726f950b029131)
before adding the manuscript. The teal links in the PDF take you to the
proofs, programs and measurement records. The last page contains two
Bash scripts, included directly from this directory.

## Can the checker check its own proof?

The [three-page addendum](checker-proof.pdf) of 20 December 2026
reports a later experiment. It covers both machine proofs, the test
that distinguishes their definitions, and the extra steps used by
Candle. It fixes a separate [evidence revision](https://github.com/JUrban/verified-holtrace/tree/b09e48823ffe3506508fa6d6ff6716291c85793e).
The [ITP draft](itp/paper.pdf) summarises the experiment under “Who checks
the checker?” The original technical report retains its earlier scope.

Run `make self-check` from the repository root to
[check both certificates](../SELF_CHECK.md). To rebuild the addendum,
use `make -C paper addendum`. The [LaTeX](checker-proof.tex) includes
[table data](checker-data.tex) generated from the pinned revision by
[checker_data.py](checker_data.py). The offline `check` target below
audits the results, hashes, swapped tasks and command block as well as
the original report.

## How can I check the published certificate?

On x86-64 Linux, start in the root of a clone with the
[quickstart dependencies](../README.md#try-it-yourself). Allow 16 GiB of
available memory and 4 GB of free disk. The script makes its own pinned
checkout, builds the checker, downloads the certificate, checks the three
SHA-256 digests and runs the checker. It needs no HOL Light installation.

```bash
paper_dir="$PWD/paper"
mkdir -p build
work=$(mktemp -d "$PWD/build/paper.XXXXXXXX")
cd "$work"
bash "$paper_dir/check-fermat.sh"
```

Expect `accepted fermat statement with 26 declaration checks`.
[check-fermat.sh](check-fermat.sh) runs in a subshell, so the shell
remains in the new directory. You can also paste the first block from
the PDF into Bash in any empty directory.

## How can I regenerate the proof?

For the much larger experiment, first read the
[full setup](../REPRODUCE.md#build-and-prove-the-checker),
[export instructions](../REPRODUCE.md#fermat) and
[space requirements](../CHALLENGE.md#reproduction).
Adjust CPU numbers to match your host. From the same directory as above,
run the second script with the same `paper_dir` setting.

```bash
bash "$paper_dir/reproduce.sh"
```

[reproduce.sh](reproduce.sh) uses a separate checkout. It replays the
machine proof, compares the proved image with the quickstart build,
exports and shortens the Fermat proof, compares it byte for byte with
the release, and runs entry checks and the warm paired timings. See
[the timing protocol](../RESULTS.md#repeat-the-paired-runs) for the
C controls and build checks. The C build uses `-march=native`, so a
different CPU or compiler can fail the benchmark image check. The
cold-input study used the original
pruned file. The paper links to its archived measurements separately.

## Can I audit the numbers without running HOL Light?

In a full clone, run the following from the repository root with Git,
GNU Make, Bash, Python 3.11 or later and Poppler’s `pdftotext`.

```sh
make -C paper check
```

[audit.py](audit.py) reads pinned Git objects, recomputes both main
tables, checks them against [data.tex](data.tex) and cross-checks the
reported images, input digests, verdicts and segment totals. It counts
the proof sources at the [earlier replay revision](https://github.com/JUrban/verified-holtrace/tree/7f2319f4a6b1905a90886a660bea03fde4095031).
The approximate replay duration comes from the
[recorded timestamps](../benchmark/checker-replay.json) of that run.
[check_pdf.py](check_pdf.py) compares the extracted command blocks
with the two scripts. These checks are offline and execute neither
the checker nor the scripts.

## How can I rebuild the PDF?

Use a configured TeX Live installation with pdfLaTeX, the recommended
LaTeX packages and recommended fonts, including Charter, Helvetica and
Courier. The build uses the committed table data.

```sh
make -C paper
make -C paper check
```

The [68-byte example](example.50) includes its final newline. The paper
and tests use the same bytes as the [worked example](../HOW_IT_WORKS.md#a-proof-you-can-read-in-full).
