# Native Fermat proof reductions

The [reproduction command](../REPRODUCE.md#reproduce-a-shorter-native-proof)
builds one certificate per stage. Every retained file is independently
checkable from the beginning with the same goal, three allowed axioms
and 26 declaration checks. The untrusted producer can be discarded.

| Stage | Claims | Terms | Bytes | Claims removed in this pass | Terms removed in this pass |
|---|---:|---:|---:|---:|---:|
| Original | 109,639,392 | 212,606,319 | 3,915,837,298 | — | — |
| [shortened](shortening-fermat.json) | 99,098,991 | 208,563,556 | 3,619,267,048 | 10,540,401 | 4,042,763 |
| [subsumed](subsume-fermat.json) | 96,113,704 | 203,663,095 | 3,521,572,579 | 2,985,287 | 4,900,461 |
| [instances](instances-fermat.json) | 89,833,265 | 193,982,776 | 3,374,586,528 | 6,280,439 | 9,680,319 |
| [closed](closed-fermat.json) | 86,840,379 | 188,471,146 | 3,282,827,695 | 2,992,886 | 5,511,630 |
| [lambda](lambda-fermat.json) | 85,265,785 | 185,181,071 | 3,226,691,876 | 1,574,594 | 3,290,075 |
| [atoms](atoms-fermat.json) | 81,168,680 | 177,879,099 | 3,104,763,596 | 4,097,105 | 7,301,972 |
| [data](data-fermat.json) | 80,136,980 | 175,656,492 | 3,072,656,638 | 1,031,700 | 2,222,607 |

Cumulative reduction in claims, terms and bytes, respectively, was 26.91%, 17.38%, 21.53%.

### Alternative term layout

[Term placement](partition-atoms-fermat.json) branches from `atoms`.
It adds 548,504 unused variable declarations to separate constant
and variable bits. The result has 81,168,680 claims, 178,427,603 terms
and 3,113,349,733 bytes. Pruning again would remove the padding.
Use `THROUGH=atoms-partitioned make reduce-fermat` to reproduce the
[file used for timing](../RESULTS.md#partitioned-atomic-proof).

## Effect on checking time

Each ratio compares the named proof to the original in six balanced
groups on the same core. Each group includes both files on both
programs. A ratio below one means the rewritten proof was faster.
These are medians of within-group ratios with no page advice and
unmodified C. The files are warm and proof production is excluded.
[Times and caveats](../RESULTS.md#matched-runs-on-shorter-native-proofs)
include the separate experiments with huge pages.

| Stage | C ratio | Verified x86 ratio |
|---|---:|---:|
| [shortened](shortened-pairs.json) | 0.950 | 1.014 |
| [subsumed](subsumed-pairs.json) | 0.914 | 0.925 |
| [instances](instances-pairs.json) | 0.882 | 0.900 |
| [closed](closed-pairs.json) | 0.858 | 0.868 |

## File identity

| File in `build/` | SHA-256 |
|---|---|
| `fermat-pruned.50` | `6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36` |
| `fermat-shortened.50` | `1bc2eeeb0c72dbbd1c7be11d0c24356da3a42ae89384b3d9b8376411e4ba26d5` |
| `fermat-subsumed.50` | `18006c80b39d100e4c84885c53d125fd4f59e577cb559a9d2acdc573a78b92b5` |
| `fermat-instances.50` | `887e0c23a790ef68a2d9e660aa12a76323d9f52b88a1cc84f45f9faebd41353b` |
| `fermat-closed.50` | `7368b255f8b0975009ca8ae33d538de696281ab30536ac90ead1c9f0b8c961d7` |
| `fermat-lambda.50` | `7fe1dc650a163b351f27d9143103d0c508f32e3800984cba2fe6660445f48c5d` |
| `fermat-atoms.50` | `c0205c354584281ce77b70b2f1f6de724509e935bbcb2666cc0f2c9441d87afa` |
| `fermat-data.50` | `80341f87762b645433a72ce0a623808f1060f3fe96fd008a42a1d4e262ce431b` |
| `fermat-atoms-partitioned.50` | `82b282e87619c144e6bfd48575be44f1a65fd8e2059298a02983d75f10e0301d` |

`make test-reduction-report` checks the archived counts, digest chain,
verdict strings and timing records. It reads no proof files. A digest
identifies a run and cannot replace checking the proof.
