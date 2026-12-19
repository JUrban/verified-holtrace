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

Repository numbers come from the evidence revision `a636f236`. The author list
and title are drafts.

## Build

```sh
latexmk -pdf paper.tex
```

This needs TeX Live with TikZ, pgfplots and BibTeX's `plainurl.bst`. All
figures are drawn inside `paper.tex`. The LIPIcs class and its logo files are
included unmodified from
[dagstuhl-publishing/styles](https://github.com/dagstuhl-publishing/styles)
under the LaTeX Project Public License.
