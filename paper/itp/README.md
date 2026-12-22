# Fermat's Last Theorem in Thirty Seconds

Draft for ITP in the LIPIcs format: *Fermat's Last Theorem in Thirty Seconds:
A Verified x86-64 Checker for HOL Light Proofs*.
[Read the PDF](paper.pdf) · [LaTeX source](paper.tex) · [Bibliography](paper.bib)

This version is written for readers outside the project. It adds background
on Fermat's Last Theorem and its HOL Light and Lean formalizations, compares
checking times across systems, explains the trace format and the machine-code
theorem with worked examples and figures, and reports an independent rerun on
a 2024 laptop ([raw data](../../benchmark/laptop-xps13.txt)). The
[technical report](../verified-holtrace.pdf) in the parent directory remains the
detailed account with links to every artifact.

The main evidence comes from [`a636f236`](https://github.com/JUrban/verified-holtrace/tree/a636f236b123dbb12b2444fcba726f950b029131).
The later “Who checks the checker?” paragraph uses the [two machine proofs at `b09e4882`](https://github.com/JUrban/verified-holtrace/blob/b09e48823ffe3506508fa6d6ff6716291c85793e/SELF_CHECK.md).
Run `make self-check-cross` from the repository root to repeat both successes
and both swapped-proof rejections. See the [addendum](../checker-proof.pdf)
for the scope of each independent check. This is the text submitted to ITP,
without line numbers.

An [extended version](extended/) adds five appendices: a companion guide to
the formalization, with links to the definitions and theorems in `proof/`;
why fast checking matters; the checker's check of its own proof; what it
took to build the checker; and how to check a proof against a separate file
of goals.

## Build

```sh
latexmk -pdf paper.tex
```

This needs TeX Live with TikZ, pgfplots and BibTeX's `plainurl.bst`. All
figures are drawn inside `paper.tex`. The LIPIcs class and its logo files are
included unmodified from
[dagstuhl-publishing/styles](https://github.com/dagstuhl-publishing/styles)
under the LaTeX Project Public License.
