# Extended version with a companion guide

The ITP paper with four added appendices. Appendix A, *A companion guide
to the formalization*, is for readers who want to explore the proof files.
Appendix B, *Why fast checking matters, and what a certificate costs*,
discusses the motivation at length and compares the cost of producing
each certificate with the cost of checking it. Appendix C, *Checking the
checker's own proof*, gives the details of the self-check: how its task was
fixed, how the certificates were produced, what four checkers did with them
and which controls had to fail. Appendix D, *What it took to build the
checker*, summarises the agent's [effort account](../../../EFFORT.md):
tokens, prices, time between milestones, machines and code, and what the
account leaves out.
[Read the PDF](paper.pdf) · [Paper source](paper.tex) ·
[Guide source](guide.tex) · [Appendix B source](why.tex) ·
[Appendix C source](selfcheck.tex) · [Appendix D source](effort.tex)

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
