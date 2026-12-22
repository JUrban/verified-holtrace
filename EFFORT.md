# What did it take to build the checker?

The development session spanned **63 hours 54 minutes**. A Codex task was
open for **50 hours 27 minutes** of that time. The recorded model usage
would cost **$1,373.05** at published Standard token rates. The actual
amount paid is unknown. The estimate covers developing, testing and
documenting the checker and shortening the proof. Anyone can
[repeat the Fermat check](README.md#try-it-yourself) without using a model.

[Josef Urban prompted the project](README.md#credits). Astra worked from
the [handoff](HANDOFF.md) in one Codex thread, using GPT-6.3 Astra at
`xhigh` reasoning effort. This account covers all completed work in that
thread from 17 December 2026 at 15:57:46 UTC through 20 December at
07:51:45 UTC, ending with [the ITP draft update](https://github.com/JUrban/verified-holtrace/tree/c51d02a5ff7450970011f755d38aeca809b6ab46).
Later commits and this accounting exercise fall outside the token count.
The estimate excludes human time,
Claude’s separate review and writing, local computing costs and any
separate tool fees.

![Estimated cumulative Standard token cost over 64 elapsed hours. About $830 by the full pinned Fermat runs, $1,161 by the release checker, $1,304 by the shorter proof and $1,373 at the end.](benchmark/effort/timeline.svg)

The line connects hourly totals and selected Git milestones.
[Token counts](benchmark/effort/session.json) · [Local resources](benchmark/effort/host.json) ·
[How to audit the numbers](#how-can-i-check-the-accounting)

## Why did it use 2.47 billion tokens?

Codex sent the model a long working context repeatedly as it read proof
files, ran tools and inspected results. The median input was 151,663 tokens.
The median output was 196 tokens. **99.22% of input tokens
were cached.** Each reuse counts towards the total. Charging every
input token at the uncached rate would give a misleading estimate of
almost $20,000.

| Token class | Tokens | USD per million | Estimated USD |
|---|---:|---:|---:|
| Uncached input | 19,284,056 | 8 | 154.27 |
| Cached input | 2,439,810,516 | 0.40 | 975.92 |
| Output | 6,071,282 | 40 | 242.85 |
| **Total** | **2,465,165,854** | | **1,373.05** |

The [OpenAI Standard rates](https://learn.chatgpt.com/docs/pricing)
were checked on 20 December 2026. The equivalent
[Codex rate card](https://help.openai.com/en/articles/12642688-chatgpt-rate-card-for-plus-pro-and-business)
uses 200, 10 and 1,000 credits per million tokens respectively, giving
**34,326.20 credits** under the same assumption. These are two ways to
price the same usage. The session data cannot establish plan allowances,
discounts or any actual debit. Amounts are rounded after calculation.

What the session cost the author is a third number. Codex ran under a
$200-per-month subscription, and by Josef Urban's reading of the plan's
usage meter the session consumed roughly 65% of one week's allowance.
Prorating the fee by week gives about **$30** (200 × 12/52 × 0.65).
This rests on that reading alone; the session data cannot confirm it.
By the same kind of reading, Claude’s separate review and writing used
roughly 5% of a week on his $200-per-month Claude plan, about $2.30.

The [extractor](benchmark/effort/extract.py) counts each response ID once.
Cached input is included in input and reasoning tokens are included in output.
The calculation subtracts cache hits before pricing ordinary input. Every response
reported zero cache-write tokens. The largest input was 247,185 tokens, below the
[API long-context threshold](https://developers.openai.com/api/docs/models/gpt-6.3-astra).

### Why might Codex show a smaller number?

The last ordinary `token_count` event reported **2,445,891,133 tokens**
($1,338.75). On 76 occasions Codex condensed the working context to
continue in the same thread. The usage records immediately preceding those
summaries account for exactly **19,274,721 more tokens** ($34.30).
The sums agree with both running counters, `turn_token_usage`
and `thread_token_usage`, at every response. Repeated snapshots of a running counter
are never summed.

## Where did the time go?

The [first ten-rule theorem](HISTORY.md#ten-rule-executable) still had a
fixed goal. By the time the
checker could run Fermat with the goal and its 26 dependencies fixed, the
session had used about $830 in tokens. The clean proof that the typed
checker was sound came later. A further round covered the generic task,
initialisation, the connection to arithmetic and faster implementations.

Each row covers the interval **since the preceding row**. Hours count
open tasks, including waits for proofs and benchmarks. The chart above
uses elapsed time, including gaps. Jobs overlapped, so these rows give
the cost of work up to successive milestones without assigning every
response to a single feature.

| Interval ending at | Open hours | Commits | Responses | Output tokens | Est. USD |
|---|---:|---:|---:|---:|---:|
| [Ten rules through return, fixed goal](https://github.com/JUrban/verified-holtrace/commit/e622a00) | 15.52 | 297 | 5,063 | 1,863,650 | 405.55 |
| [Five full Fermat runs with 26 declarations](https://github.com/JUrban/verified-holtrace/commit/1c0e731) | 14.71 | 293 | 5,211 | 1,930,501 | 424.44 |
| [Clean replay of the typed Fermat theorem](https://github.com/JUrban/verified-holtrace/commit/204b2b3) | 3.72 | 75 | 1,354 | 485,895 | 116.02 |
| [Generic call including startup, clean replay](https://github.com/JUrban/verified-holtrace/commit/be2ba02) | 1.96 | 49 | 708 | 267,422 | 60.43 |
| [Combined checker promoted](https://github.com/JUrban/verified-holtrace/commit/5dc214a) | 4.75 | 117 | 1,792 | 623,155 | 154.47 |
| [Reproducible 52.6M-claim certificate](https://github.com/JUrban/verified-holtrace/commit/d16acd1) | 5.44 | 87 | 1,729 | 595,222 | 143.29 |
| [Download, paired timings and technical report](https://github.com/JUrban/verified-holtrace/commit/32b5e39) | 0.75 | 8 | 201 | 86,781 | 17.50 |
| [Both complete machine proofs published](https://github.com/JUrban/verified-holtrace/commit/b09e488) | 2.96 | 12 | 491 | 181,768 | 42.62 |
| [Follow-up checks, small-machine fix and paper update](https://github.com/JUrban/verified-holtrace/commit/c51d02a) | 0.65 | 6 | 111 | 36,888 | 8.73 |
| **Whole session** | 50.45 | 944 | 16,660 | 6,071,282 | 1,373.05 |

A change in direction is visible in the last few rows. Once the release
checker was fixed, much of the work went into making its input smaller.
For example, [reproving 62 norm identities](CHALLENGE.md#reproving-the-cyclotomic-norms)
by reducing powers as the product was formed removed 16,550,260 claims
from the proof left by the first seven passes. Both checkers then had
to accept the whole result.

The thread recorded 11 task intervals, 47 user-message events and
32,017 shell-command completion events. A task could continue through
many user messages. Of the command events, 373 had nonzero exit status.
Some commands were expected to return a nonzero status, for example
[checking the wrong proof against a task](SELF_CHECK.md#which-image-can-check-the-proof).
This count says little about how many proof attempts failed.

## How did the work fit into three days?

The development loop used [DMTCP checkpoints](REPRODUCE.md#incremental-hol-light-sessions)
to keep a working HOL Light prefix available while trying the next lemma.
Several HOL Light processes could restore the same prefix independently. Clean
proof replays, trace exports and benchmarks could run while work on
other parts continued.

The [shared host](RESULTS.md#conditions) exposed 56 physical cores,
112 hardware threads and about 251 GiB of RAM. The following
[local observations](benchmark/effort/host.json) were made after the
session cutoff, while preparing this account.

| Observation | Value |
|---|---:|
| CPU hours of finished child processes | 300.85 (295.49 user, 5.36 system) |
| Allocated space under `build/` | 432.35 GiB |
| DMTCP images with manifests | 183 (102.45 GiB of files) |

* CPU time comes from the Linux [child user and system counters](https://man7.org/linux/man-pages/man5/proc_pid_stat.5.html)
  of the running Codex command server, divided by clock ticks per second.
  This snapshot includes jobs the server waited for and the beginning of
  this analysis. It misses jobs still running or reaped elsewhere. The
  model provider’s inference hardware is outside this measurement.
* `du -sB1 build` measured the retained workspace, including traces,
  build trees, downloads and experiments. It gives neither peak usage nor
  the disk requirement to run the checker. The checkpoint row sums file
  lengths for images still present with a manifest. They live inside
  `build/` and are already covered by the scan.

For the release, a [clean replay](benchmark/checker-replay.json) from a
fresh public clone took about 45 minutes by the HOL Light log timestamps.
It used no checkpoint. An [instrumented build](RESULTS.md#exporting-a-checker-proof)
counted 461,650,197 successful ordinary kernel calls through
`HT_START_TASK_MACHINE`, including auxiliary results and repeats.
The [pruned export](benchmark/machine.json) of the release proof has
14,081,016 claims. That difference illustrates why it is much cheaper
to [check the finished proof](SELF_CHECK.md) than to reconstruct it.

## How much code was there?

The cutoff contains 944 reachable commits, including 20 merges.
534 non-merge commits changed files under `proof/`. The history includes
other contributors, notably the [ITP draft](paper/itp/README.md).
The table counts tracked sources at the cutoff, including comments,
blank lines, alternative builds and superseded experiments.

| Directory | Source files | Newlines |
|---|---:|---:|
| `proof/` | 856 | 96,180 |
| `src/` | 178 | 7,296 |
| `scripts/` | 55 | 4,135 |
| `tests/` | 155 | 9,418 |
| `benchmark/` | 145 | 13,026 |

These counts use `.ml`, `.S`, `.h`, `.c`, `.cpp`, `.hpp`, `.py`, `.sh`
and `.inc` files under the listed directories. The machine theorem
covers a [26,621-byte section](RESULTS.md#combined-checker). The source
inventory is much broader than that section or its proof dependencies.

## How can I check the accounting?

Use Python 3.11 or later and a clone with full Git history. From the
repository root, run

```sh
python3 benchmark/effort/audit.py --check
python3 benchmark/effort/chart.py | cmp - benchmark/effort/timeline.svg
```

The [audit](benchmark/effort/audit.py) recomputes prices, checks the
hourly and milestone sums against the two token counters, counts
commits and source lines at the pinned revision and checks the four
tables on this page. Milestone intervals include the commit’s UTC
second. The last interval extends through task completion. Open hours
split each task at those boundaries. Their sum differs from the direct
duration counter by 18 milliseconds.

The [session file](benchmark/effort/session.json) contains aggregate
counters only. The local [extractor](benchmark/effort/extract.py) reads
the original Codex JSONL up to the cutoff and checks the per-response
totals and unique IDs. The conversation, command text and raw logs stay
private. Readers can audit the arithmetic and Git history independently.
The original session counters and machine observations require access
to the development environment.
