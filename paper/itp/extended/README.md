# Extended version with a companion guide

The ITP paper with an added appendix, *A companion guide to the
formalization*, for readers who want to explore the proof files.
[Read the PDF](paper.pdf) · [Paper source](paper.tex) · [Guide source](guide.tex)

The guide explains the statement of `HT_START_TASK_MACHINE` from the
outside in, the Fermat task, the reference checker, the fast data
representations and the connection between machine code and the reference
checker, and follows one record through every layer. Every `file:line`
reference in it links to revision
[`c51d02a`](https://github.com/JUrban/verified-holtrace/tree/c51d02a5ff7450970011f755d38aeca809b6ab46).

## Build

```sh
latexmk -pdf paper.tex
```

The requirements are the same as for the [main draft](../README.md#build).
