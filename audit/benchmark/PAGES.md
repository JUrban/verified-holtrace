# Huge-page coverage during pruned FLT checking

Each row measures a fresh process on one core. Wall time includes allocation,
reading the warm input, checking it and exiting. The parent sampled
`smaps_rollup` on the same core 24 seconds after launch for the published
sparse proof, 30 seconds for other shortened proofs, 45 seconds for the
newer original-file pairs and 65 seconds for the earlier series. Coverage is
`AnonHugePages / Anonymous` at that instant. The samples give each program
equal elapsed time to allocate memory. The programs can have reached
different points in the file.

The [experiment notes](../RESULTS.md#measuring-actual-page-coverage)
describe each allocation policy. `holtrace-20261122` is the upstream
C checker. `reference-…` programs use modified C allocation. `typed-…`,
`verified-holtrace` and `checker-fused` use the x86 checker. Times are in seconds, memory in KiB.
Run `make test-pages` to check this report against the raw data.

## Published sparse proof against the reserved C snapshot

[Raw measurements](paired-sparse-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 67.798 | 24.025 | 6,227,968 | 6,269,552 | 99.3367% |
| 1 | `verified-holtrace` | 29.884 | 24.024 | 8,685,568 | 8,685,880 | 99.9964% |
| 2 | `verified-holtrace` | 29.842 | 24.024 | 8,693,760 | 8,694,080 | 99.9963% |
| 2 | `reference-snapshot` | 67.800 | 24.024 | 6,227,968 | 6,269,552 | 99.3367% |
| 3 | `reference-snapshot` | 69.566 | 24.025 | 6,227,968 | 6,269,552 | 99.3367% |
| 3 | `verified-holtrace` | 30.468 | 24.024 | 8,585,216 | 8,585,528 | 99.9964% |
| 4 | `verified-holtrace` | 29.901 | 24.024 | 8,683,520 | 8,683,836 | 99.9964% |
| 4 | `reference-snapshot` | 69.507 | 24.024 | 6,227,968 | 6,269,556 | 99.3367% |

Median within-pair wall-time ratio (`verified-holtrace` / `reference-snapshot`) was 0.4391, ranging from 0.4302 to 0.4408.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 68.654 | 67.798–69.566 | 65.817 | 2.801 | 12,898,336 | 99.3367%–99.3367% |
| `build/verified-holtrace` | 29.893 | 29.842–30.468 | 27.732 | 2.128 | 12,171,520 | 99.9963%–99.9964% |

## Published sparse proof against unmodified C

[Raw measurements](paired-sparse-base.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 76.733 | 24.025 | 0 | 5,805,180 | 0.0000% |
| 1 | `verified-holtrace` | 38.369 | 24.024 | 0 | 7,005,180 | 0.0000% |
| 2 | `verified-holtrace` | 37.586 | 24.024 | 0 | 7,236,748 | 0.0000% |
| 2 | `holtrace-20261122` | 75.311 | 24.024 | 0 | 5,805,180 | 0.0000% |
| 3 | `holtrace-20261122` | 75.075 | 24.025 | 0 | 5,805,180 | 0.0000% |
| 3 | `verified-holtrace` | 37.180 | 24.024 | 0 | 7,240,208 | 0.0000% |
| 4 | `verified-holtrace` | 37.361 | 24.024 | 0 | 7,249,884 | 0.0000% |
| 4 | `holtrace-20261122` | 76.091 | 24.024 | 0 | 5,805,180 | 0.0000% |

Median within-pair wall-time ratio (`verified-holtrace` / `holtrace-20261122`) was 0.4972, ranging from 0.4910 to 0.5000.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 75.701 | 75.075–76.733 | 67.356 | 8.261 | 12,863,916 | 0.0000%–0.0000% |
| `build/verified-holtrace` | 37.473 | 37.180–38.369 | 30.406 | 6.851 | 11,943,744 | 0.0000%–0.0000% |

## Neither program requests huge pages

[Raw measurements](paired-base.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 140.737 | 65.065 | 0 | 13,396,272 | 0.0000% |
| 1 | `typed-start-base` | 129.222 | 65.065 | 0 | 11,664,292 | 0.0000% |
| 2 | `typed-start-base` | 129.728 | 65.065 | 0 | 11,626,948 | 0.0000% |
| 2 | `holtrace-20261122` | 139.241 | 65.065 | 0 | 13,500,352 | 0.0000% |
| 3 | `holtrace-20261122` | 144.334 | 65.065 | 0 | 13,396,272 | 0.0000% |
| 3 | `typed-start-base` | 129.334 | 65.065 | 0 | 11,563,424 | 0.0000% |
| 4 | `typed-start-base` | 128.014 | 65.065 | 0 | 11,730,372 | 0.0000% |
| 4 | `holtrace-20261122` | 137.617 | 65.065 | 0 | 14,233,568 | 0.0000% |
| 5 | `holtrace-20261122` | 136.334 | 65.065 | 0 | 14,233,568 | 0.0000% |
| 5 | `typed-start-base` | 127.612 | 65.065 | 0 | 11,757,852 | 0.0000% |

Median within-pair wall-time ratio (`typed-start-base` / `holtrace-20261122`) was 0.9302, ranging from 0.8961 to 0.9360.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 139.241 | 136.334–144.334 | 123.090 | 16.061 | 23,052,332 | 0.0000%–0.0000% |
| `build/typed-start-base` | 129.222 | 127.612–129.728 | 114.720 | 14.227 | 22,041,684 | 0.0000%–0.0000% |

## C vectors and input snapshot reserved

[Raw measurements](paired-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 121.342 | 65.065 | 15,468,544 | 15,500,412 | 99.7944% |
| 1 | `typed-start` | 86.544 | 65.065 | 15,276,032 | 15,276,348 | 99.9979% |
| 2 | `typed-start` | 86.334 | 65.065 | 15,302,656 | 15,302,976 | 99.9979% |
| 2 | `reference-snapshot` | 115.833 | 65.065 | 15,468,544 | 15,500,408 | 99.7944% |
| 3 | `reference-snapshot` | 114.556 | 65.065 | 15,527,936 | 15,559,800 | 99.7952% |
| 3 | `typed-start` | 86.487 | 65.065 | 15,286,272 | 15,286,588 | 99.9979% |
| 4 | `typed-start` | 87.218 | 65.065 | 15,169,536 | 15,169,860 | 99.9979% |
| 4 | `reference-snapshot` | 115.279 | 65.065 | 15,468,544 | 15,500,408 | 99.7944% |
| 5 | `reference-snapshot` | 114.798 | 65.065 | 15,468,544 | 15,500,408 | 99.7944% |
| 5 | `typed-start` | 86.983 | 65.065 | 15,220,736 | 15,221,056 | 99.9979% |

Median within-pair wall-time ratio (`typed-start` / `reference-snapshot`) was 0.7550, ranging from 0.7132 to 0.7577.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 115.279 | 114.556–121.342 | 107.514 | 7.439 | 23,073,356 | 99.7944%–99.7952% |
| `build/typed-start` | 86.544 | 86.334–87.218 | 82.656 | 3.817 | 22,064,920 | 99.9979%–99.9979% |

## Direct projection against the reserved C snapshot

[Raw measurements](paired-mask-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 138.848 | 65.065 | 14,235,648 | 14,267,512 | 99.7767% |
| 1 | `typed-mask-start` | 91.364 | 65.065 | 14,557,184 | 14,557,500 | 99.9978% |
| 2 | `typed-mask-start` | 89.656 | 65.065 | 14,809,088 | 14,809,412 | 99.9978% |
| 2 | `reference-snapshot` | 124.009 | 65.065 | 15,353,856 | 15,385,720 | 99.7929% |
| 3 | `reference-snapshot` | 122.509 | 65.065 | 15,468,544 | 15,500,408 | 99.7944% |
| 3 | `typed-mask-start` | 89.688 | 65.065 | 14,809,088 | 14,809,412 | 99.9978% |
| 4 | `typed-mask-start` | 89.334 | 65.065 | 14,843,904 | 14,844,220 | 99.9979% |
| 4 | `reference-snapshot` | 122.160 | 65.065 | 15,468,544 | 15,500,408 | 99.7944% |
| 5 | `reference-snapshot` | 122.864 | 65.065 | 15,353,856 | 15,385,720 | 99.7929% |
| 5 | `typed-mask-start` | 90.400 | 65.065 | 14,755,840 | 14,756,164 | 99.9978% |

Median within-pair wall-time ratio (`typed-mask-start` / `reference-snapshot`) was 0.7313, ranging from 0.6580 to 0.7358.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 122.864 | 122.160–138.848 | 116.764 | 6.322 | 23,073,752 | 99.7767%–99.7944% |
| `build/typed-mask-start` | 89.688 | 89.334–91.364 | 85.788 | 3.825 | 22,064,920 | 99.9978%–99.9979% |

## Locality against the reserved C snapshot

[Raw measurements](paired-near-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 122.026 | 45.045 | 11,808,768 | 11,840,636 | 99.7309% |
| 1 | `typed-near-start` | 74.129 | 45.045 | 11,814,912 | 11,815,236 | 99.9973% |
| 2 | `typed-near-start` | 73.987 | 45.045 | 11,827,200 | 11,827,516 | 99.9973% |
| 2 | `reference-snapshot` | 122.051 | 45.045 | 11,808,768 | 11,840,628 | 99.7309% |
| 3 | `reference-snapshot` | 122.463 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 3 | `typed-near-start` | 74.773 | 45.045 | 11,749,376 | 11,749,688 | 99.9973% |
| 4 | `typed-near-start` | 73.591 | 45.045 | 11,870,208 | 11,870,524 | 99.9973% |
| 4 | `reference-snapshot` | 121.269 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 5 | `reference-snapshot` | 126.030 | 45.045 | 11,726,848 | 11,758,708 | 99.7291% |
| 5 | `typed-near-start` | 74.284 | 45.045 | 11,767,808 | 11,768,128 | 99.9973% |

Median within-pair wall-time ratio (`typed-near-start` / `reference-snapshot`) was 0.6068, ranging from 0.5894 to 0.6106.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 122.051 | 121.269–126.030 | 116.120 | 5.794 | 23,073,628 | 99.7291%–99.7309% |
| `build/typed-near-start` | 74.129 | 73.591–74.773 | 70.208 | 3.815 | 22,064,920 | 99.9973%–99.9973% |

## Locality without page advice

[Raw measurements](paired-near-base.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 136.368 | 45.045 | 0 | 10,808,412 | 0.0000% |
| 1 | `typed-near-base` | 88.566 | 45.045 | 0 | 9,785,540 | 0.0000% |
| 2 | `typed-near-base` | 88.721 | 45.045 | 0 | 9,664,372 | 0.0000% |
| 2 | `holtrace-20261122` | 136.002 | 45.045 | 0 | 10,808,416 | 0.0000% |
| 3 | `holtrace-20261122` | 136.358 | 45.045 | 0 | 10,808,408 | 0.0000% |
| 3 | `typed-near-base` | 88.415 | 45.045 | 0 | 9,665,700 | 0.0000% |
| 4 | `typed-near-base` | 87.212 | 45.044 | 0 | 9,823,140 | 0.0000% |
| 4 | `holtrace-20261122` | 135.983 | 45.045 | 0 | 10,976,196 | 0.0000% |
| 5 | `holtrace-20261122` | 135.585 | 45.045 | 0 | 10,808,412 | 0.0000% |
| 5 | `typed-near-base` | 88.090 | 45.045 | 0 | 9,710,832 | 0.0000% |

Median within-pair wall-time ratio (`typed-near-base` / `holtrace-20261122`) was 0.6495, ranging from 0.6413 to 0.6523.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 136.002 | 135.585–136.368 | 119.092 | 16.717 | 23,052,332 | 0.0000%–0.0000% |
| `build/typed-near-base` | 88.415 | 87.212–88.721 | 74.683 | 13.391 | 21,641,172 | 0.0000%–0.0000% |

## Fused reader against the reserved C snapshot

[Raw measurements](paired-scan-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 122.303 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 1 | `typed-scan-start` | 67.354 | 45.045 | 13,189,120 | 13,189,436 | 99.9976% |
| 2 | `typed-scan-start` | 68.139 | 45.045 | 12,908,544 | 12,908,868 | 99.9975% |
| 2 | `reference-snapshot` | 122.165 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 3 | `reference-snapshot` | 121.763 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 3 | `typed-scan-start` | 66.859 | 45.045 | 13,221,888 | 13,222,208 | 99.9976% |
| 4 | `typed-scan-start` | 66.873 | 45.045 | 13,221,888 | 13,222,208 | 99.9976% |
| 4 | `reference-snapshot` | 122.011 | 45.045 | 11,808,768 | 11,840,628 | 99.7309% |
| 5 | `reference-snapshot` | 121.184 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 5 | `typed-scan-start` | 67.392 | 45.045 | 13,096,960 | 13,097,276 | 99.9976% |

Median within-pair wall-time ratio (`typed-scan-start` / `reference-snapshot`) was 0.5507, ranging from 0.5481 to 0.5578.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 122.011 | 121.184–122.303 | 114.518 | 7.535 | 23,074,820 | 99.7309%–99.7309% |
| `build/typed-scan-start` | 67.354 | 66.859–68.139 | 63.491 | 3.780 | 22,064,916 | 99.9975%–99.9976% |

## Fused reader without page advice

[Raw measurements](paired-scan-base.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 133.989 | 45.045 | 0 | 10,976,196 | 0.0000% |
| 1 | `typed-scan-base` | 81.853 | 45.045 | 0 | 10,496,960 | 0.0000% |
| 2 | `typed-scan-base` | 81.750 | 45.045 | 0 | 10,518,220 | 0.0000% |
| 2 | `holtrace-20261122` | 135.597 | 45.045 | 0 | 10,976,196 | 0.0000% |
| 3 | `holtrace-20261122` | 134.251 | 45.045 | 0 | 10,976,196 | 0.0000% |
| 3 | `typed-scan-base` | 81.818 | 45.045 | 0 | 10,523,184 | 0.0000% |
| 4 | `typed-scan-base` | 82.441 | 45.045 | 0 | 10,507,008 | 0.0000% |
| 4 | `holtrace-20261122` | 136.534 | 45.045 | 0 | 10,813,656 | 0.0000% |
| 5 | `holtrace-20261122` | 135.792 | 45.045 | 0 | 10,912,716 | 0.0000% |
| 5 | `typed-scan-base` | 84.722 | 45.045 | 0 | 10,244,488 | 0.0000% |

Median within-pair wall-time ratio (`typed-scan-base` / `holtrace-20261122`) was 0.6094, ranging from 0.6029 to 0.6239.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 135.597 | 133.989–136.534 | 119.061 | 16.368 | 23,052,332 | 0.0000%–0.0000% |
| `build/typed-scan-base` | 81.853 | 81.750–84.722 | 68.176 | 13.577 | 21,641,168 | 0.0000%–0.0000% |

## Direct dispatch against the reserved C snapshot

[Raw measurements](paired-late-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 123.256 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 1 | `typed-late-start` | 65.684 | 45.045 | 13,420,544 | 13,420,860 | 99.9976% |
| 2 | `typed-late-start` | 65.972 | 45.045 | 13,318,144 | 13,318,468 | 99.9976% |
| 2 | `reference-snapshot` | 121.661 | 45.045 | 11,808,768 | 11,840,636 | 99.7309% |
| 3 | `reference-snapshot` | 121.297 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 3 | `typed-late-start` | 65.489 | 45.045 | 13,434,880 | 13,435,204 | 99.9976% |
| 4 | `typed-late-start` | 65.459 | 45.045 | 13,451,264 | 13,451,588 | 99.9976% |
| 4 | `reference-snapshot` | 120.200 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 5 | `reference-snapshot` | 120.142 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 5 | `typed-late-start` | 64.429 | 45.045 | 13,682,688 | 13,683,004 | 99.9977% |

Median within-pair wall-time ratio (`typed-late-start` / `reference-snapshot`) was 0.5399, ranging from 0.5329 to 0.5446.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 121.297 | 120.142–123.256 | 114.627 | 5.731 | 23,073,752 | 99.7309%–99.7309% |
| `build/typed-late-start` | 65.489 | 64.429–65.972 | 61.637 | 3.765 | 22,064,916 | 99.9976%–99.9977% |

## Direct dispatch without page advice

[Raw measurements](paired-late-base.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 135.309 | 45.045 | 0 | 10,976,196 | 0.0000% |
| 1 | `typed-late-base` | 81.121 | 45.045 | 0 | 10,551,156 | 0.0000% |
| 2 | `typed-late-base` | 81.053 | 45.045 | 0 | 10,559,896 | 0.0000% |
| 2 | `holtrace-20261122` | 137.026 | 45.045 | 0 | 10,976,196 | 0.0000% |
| 3 | `holtrace-20261122` | 136.308 | 45.045 | 0 | 10,808,412 | 0.0000% |
| 3 | `typed-late-base` | 80.667 | 45.045 | 0 | 10,589,756 | 0.0000% |
| 4 | `typed-late-base` | 80.769 | 45.045 | 0 | 10,600,804 | 0.0000% |
| 4 | `holtrace-20261122` | 135.134 | 45.045 | 0 | 10,976,196 | 0.0000% |
| 5 | `holtrace-20261122` | 135.028 | 45.045 | 0 | 10,976,200 | 0.0000% |
| 5 | `typed-late-base` | 82.072 | 45.045 | 0 | 10,438,452 | 0.0000% |

Median within-pair wall-time ratio (`typed-late-base` / `holtrace-20261122`) was 0.5977, ranging from 0.5915 to 0.6078.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 135.309 | 135.028–137.026 | 119.307 | 16.130 | 23,052,332 | 0.0000%–0.0000% |
| `build/typed-late-base` | 81.053 | 80.667–82.072 | 67.156 | 13.578 | 21,641,168 | 0.0000%–0.0000% |

## Combined checker against the reserved C snapshot

[Raw measurements](paired-checker-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 127.915 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 1 | `verified-holtrace` | 58.619 | 45.045 | 14,884,864 | 14,885,188 | 99.9978% |
| 2 | `verified-holtrace` | 58.751 | 45.045 | 14,858,240 | 14,858,560 | 99.9978% |
| 2 | `reference-snapshot` | 127.704 | 45.045 | 11,808,768 | 11,840,628 | 99.7309% |
| 3 | `reference-snapshot` | 129.399 | 45.045 | 11,808,768 | 11,840,628 | 99.7309% |
| 3 | `verified-holtrace` | 59.293 | 45.044 | 14,694,400 | 14,694,716 | 99.9978% |
| 4 | `verified-holtrace` | 58.437 | 45.045 | 14,927,872 | 14,928,196 | 99.9978% |
| 4 | `reference-snapshot` | 127.164 | 45.045 | 11,808,768 | 11,840,632 | 99.7309% |
| 5 | `reference-snapshot` | 127.930 | 45.045 | 11,808,768 | 11,840,628 | 99.7309% |
| 5 | `verified-holtrace` | 58.822 | 45.045 | 14,848,000 | 14,848,316 | 99.9979% |

Median within-pair wall-time ratio (`verified-holtrace` / `reference-snapshot`) was 0.4595, ranging from 0.4582 to 0.4601.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 127.915 | 127.164–129.399 | 115.988 | 12.412 | 23,071,960 | 99.7309%–99.7309% |
| `build/verified-holtrace` | 58.751 | 58.437–59.293 | 54.926 | 3.786 | 21,958,396 | 99.9978%–99.9979% |

## Combined checker against unmodified C

[Raw measurements](paired-checker-base.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 137.223 | 45.045 | 0 | 10,808,412 | 0.0000% |
| 1 | `verified-holtrace` | 73.467 | 45.045 | 0 | 11,304,164 | 0.0000% |
| 2 | `verified-holtrace` | 73.644 | 45.045 | 0 | 11,302,808 | 0.0000% |
| 2 | `holtrace-20261122` | 137.731 | 45.045 | 0 | 10,808,408 | 0.0000% |
| 3 | `holtrace-20261122` | 136.872 | 45.045 | 0 | 10,808,408 | 0.0000% |
| 3 | `verified-holtrace` | 72.763 | 45.045 | 0 | 11,515,492 | 0.0000% |
| 4 | `verified-holtrace` | 72.759 | 45.045 | 0 | 11,516,996 | 0.0000% |
| 4 | `holtrace-20261122` | 136.197 | 45.045 | 0 | 10,808,416 | 0.0000% |
| 5 | `holtrace-20261122` | 136.839 | 45.045 | 0 | 10,808,412 | 0.0000% |
| 5 | `verified-holtrace` | 72.892 | 45.045 | 0 | 11,489,288 | 0.0000% |

Median within-pair wall-time ratio (`verified-holtrace` / `holtrace-20261122`) was 0.5342, ranging from 0.5316 to 0.5354.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 136.872 | 136.197–137.731 | 121.018 | 16.191 | 23,052,332 | 0.0000%–0.0000% |
| `build/verified-holtrace` | 72.892 | 72.759–73.644 | 59.407 | 13.017 | 21,136,696 | 0.0000%–0.0000% |

## Fused application against unmodified C

[Raw measurements](paired-fused-base.json) on CPU 11

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 133.189 | 45.046 | 0 | 10,978,028 | 0.0000% |
| 1 | `checker-fused` | 70.602 | 45.045 | 0 | 11,911,732 | 0.0000% |
| 2 | `checker-fused` | 69.500 | 45.045 | 0 | 12,093,672 | 0.0000% |
| 2 | `holtrace-20261122` | 133.965 | 45.045 | 0 | 10,978,032 | 0.0000% |
| 3 | `holtrace-20261122` | 134.043 | 45.045 | 0 | 10,978,032 | 0.0000% |
| 3 | `checker-fused` | 72.268 | 45.045 | 0 | 11,664,344 | 0.0000% |
| 4 | `checker-fused` | 71.137 | 45.045 | 0 | 11,795,868 | 0.0000% |
| 4 | `holtrace-20261122` | 134.290 | 45.045 | 0 | 10,978,032 | 0.0000% |
| 5 | `holtrace-20261122` | 134.078 | 45.045 | 0 | 10,978,032 | 0.0000% |
| 5 | `checker-fused` | 70.010 | 45.045 | 0 | 12,050,788 | 0.0000% |

Median within-pair wall-time ratio (`checker-fused` / `holtrace-20261122`) was 0.5297, ranging from 0.5188 to 0.5391.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 134.043 | 133.189–134.290 | 117.235 | 16.658 | 23,052,332 | 0.0000%–0.0000% |
| `build/checker-fused` | 70.602 | 69.500–72.268 | 56.994 | 13.231 | 21,136,696 | 0.0000%–0.0000% |

## 89,833,265 claims against the reserved C snapshot

[Raw measurements](paired-instances-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 105.753 | 30.031 | 8,775,680 | 8,811,244 | 99.5964% |
| 1 | `verified-holtrace` | 49.969 | 30.030 | 10,995,712 | 10,996,028 | 99.9971% |
| 2 | `verified-holtrace` | 49.221 | 30.030 | 11,126,784 | 11,127,100 | 99.9972% |
| 2 | `reference-snapshot` | 102.861 | 30.030 | 8,812,544 | 8,848,112 | 99.5980% |
| 3 | `reference-snapshot` | 105.908 | 30.030 | 8,775,680 | 8,811,248 | 99.5963% |
| 3 | `verified-holtrace` | 51.332 | 30.030 | 10,811,392 | 10,811,704 | 99.9971% |
| 4 | `verified-holtrace` | 59.012 | 30.030 | 10,747,904 | 10,748,216 | 99.9971% |
| 4 | `reference-snapshot` | 118.549 | 30.031 | 8,775,680 | 8,811,244 | 99.5964% |
| 5 | `reference-snapshot` | 120.889 | 30.030 | 8,640,512 | 8,676,080 | 99.5900% |
| 5 | `verified-holtrace` | 97.956 | 30.030 | 0 | 228 | 0.0000% |

Median within-pair wall-time ratio (`verified-holtrace` / `reference-snapshot`) was 0.4847, ranging from 0.4725 to 0.8103.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 105.908 | 102.861–120.889 | 101.253 | 4.744 | 21,523,736 | 99.5900%–99.5980% |
| `build/verified-holtrace` | 51.332 | 49.221–97.956 | 47.830 | 3.487 | 19,914,240 | 0.0000%–99.9972% |

## 86,840,379 claims against the reserved C snapshot

[Raw measurements](paired-closed-snapshot.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 105.777 | 30.031 | 8,263,680 | 8,299,564 | 99.5676% |
| 1 | `verified-holtrace` | 49.948 | 30.030 | 10,770,432 | 10,770,744 | 99.9971% |
| 2 | `verified-holtrace` | 49.954 | 30.030 | 10,762,240 | 10,762,556 | 99.9971% |
| 2 | `reference-snapshot` | 102.649 | 30.030 | 8,675,328 | 8,711,208 | 99.5881% |
| 3 | `reference-snapshot` | 103.545 | 30.030 | 8,675,328 | 8,711,208 | 99.5881% |
| 3 | `verified-holtrace` | 50.762 | 30.030 | 10,663,936 | 10,664,248 | 99.9971% |
| 4 | `verified-holtrace` | 50.667 | 30.030 | 10,682,368 | 10,682,676 | 99.9971% |
| 4 | `reference-snapshot` | 113.641 | 30.030 | 8,675,328 | 8,711,212 | 99.5881% |
| 5 | `reference-snapshot` | 103.647 | 30.030 | 8,675,328 | 8,711,208 | 99.5881% |
| 5 | `verified-holtrace` | 52.009 | 30.030 | 10,471,424 | 10,471,736 | 99.9970% |

Median within-pair wall-time ratio (`verified-holtrace` / `reference-snapshot`) was 0.4867, ranging from 0.4459 to 0.5018.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 103.647 | 102.649–113.641 | 99.290 | 4.451 | 20,107,540 | 99.5676%–99.5881% |
| `build/verified-holtrace` | 50.667 | 49.948–52.009 | 47.090 | 3.354 | 19,458,040 | 99.9970%–99.9971% |

## Fused application, 81,168,680 claims against the reserved C snapshot

[Raw measurements](paired-fused-atoms.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 115.109 | 30.031 | 7,292,928 | 7,983,660 | 91.3482% |
| 1 | `checker-fused` | 49.220 | 30.030 | 10,436,608 | 10,436,916 | 99.9970% |
| 2 | `checker-fused` | 49.070 | 30.030 | 10,518,528 | 10,518,836 | 99.9971% |
| 2 | `reference-snapshot` | 104.605 | 30.030 | 8,515,584 | 8,551,968 | 99.5746% |
| 3 | `reference-snapshot` | 97.535 | 30.030 | 8,515,584 | 8,551,968 | 99.5746% |
| 3 | `checker-fused` | 49.456 | 30.030 | 10,426,368 | 10,426,676 | 99.9970% |
| 4 | `checker-fused` | 49.046 | 30.030 | 10,481,664 | 10,481,980 | 99.9970% |
| 4 | `reference-snapshot` | 97.386 | 30.030 | 8,515,584 | 8,551,972 | 99.5745% |
| 5 | `reference-snapshot` | 100.875 | 30.030 | 8,515,584 | 8,551,968 | 99.5746% |
| 5 | `checker-fused` | 49.028 | 30.030 | 10,469,376 | 10,469,688 | 99.9970% |

Median within-pair wall-time ratio (`checker-fused` / `reference-snapshot`) was 0.4860, ranging from 0.4276 to 0.5071.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 100.875 | 97.386–115.109 | 93.422 | 7.447 | 19,759,620 | 91.3482%–99.5746% |
| `build/checker-fused` | 49.070 | 49.028–49.456 | 45.839 | 3.214 | 18,634,992 | 99.9970%–99.9971% |

## Fused application with term placement against the reserved C snapshot

[Raw measurements](paired-fused-partition.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-snapshot` | 97.252 | 30.031 | 8,525,824 | 8,558,444 | 99.6189% |
| 1 | `checker-fused` | 45.151 | 30.030 | 11,286,528 | 11,286,840 | 99.9972% |
| 2 | `checker-fused` | 46.506 | 30.030 | 10,885,120 | 10,885,432 | 99.9971% |
| 2 | `reference-snapshot` | 115.894 | 30.030 | 8,439,808 | 8,472,428 | 99.6150% |
| 3 | `reference-snapshot` | 98.516 | 30.030 | 8,439,808 | 8,472,428 | 99.6150% |
| 3 | `checker-fused` | 45.470 | 30.030 | 11,255,808 | 11,256,120 | 99.9972% |
| 4 | `checker-fused` | 59.004 | 30.030 | 10,866,688 | 10,908,084 | 99.6205% |
| 4 | `reference-snapshot` | 100.349 | 30.030 | 8,138,752 | 8,171,364 | 99.6009% |
| 5 | `reference-snapshot` | 110.893 | 30.030 | 8,439,808 | 8,472,428 | 99.6150% |
| 5 | `checker-fused` | 45.917 | 30.030 | 11,098,112 | 11,098,428 | 99.9972% |

Median within-pair wall-time ratio (`checker-fused` / `reference-snapshot`) was 0.4616, ranging from 0.4013 to 0.5880.

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-snapshot/holtrace-verify` | 100.349 | 97.252–115.894 | 95.072 | 4.324 | 19,766,096 | 99.6009%–99.6189% |
| `build/checker-fused` | 45.917 | 45.151–59.004 | 42.674 | 3.167 | 18,555,896 | 99.6205%–99.9972% |

## C vector allocation controls

[Raw measurements](all-hints.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `reference-thp` | 120.088 | 65.065 | 3,076,096 | 15,355,452 | 20.0326% |
| 1 | `reference-reserve` | 115.001 | 65.065 | 11,165,696 | 15,499,628 | 72.0385% |
| 1 | `typed-start` | 86.804 | 65.065 | 15,243,264 | 15,243,580 | 99.9979% |
| 2 | `reference-reserve` | 114.967 | 65.065 | 11,165,696 | 15,499,628 | 72.0385% |
| 2 | `typed-start` | 86.331 | 65.065 | 15,302,656 | 15,302,972 | 99.9979% |
| 2 | `reference-thp` | 118.750 | 65.065 | 4,225,024 | 15,471,700 | 27.3081% |
| 3 | `typed-start` | 86.567 | 65.065 | 15,280,128 | 15,280,444 | 99.9979% |
| 3 | `reference-thp` | 119.412 | 65.065 | 3,227,648 | 15,471,700 | 20.8616% |
| 3 | `reference-reserve` | 115.343 | 65.065 | 11,165,696 | 15,499,628 | 72.0385% |
| 4 | `reference-thp` | 118.480 | 65.065 | 4,200,448 | 15,471,700 | 27.1492% |
| 4 | `typed-start` | 87.127 | 65.065 | 15,190,016 | 15,190,336 | 99.9979% |
| 4 | `reference-reserve` | 115.737 | 65.065 | 11,165,696 | 15,499,628 | 72.0385% |
| 5 | `typed-start` | 87.123 | 65.065 | 15,216,640 | 15,216,956 | 99.9979% |
| 5 | `reference-reserve` | 115.786 | 65.065 | 11,165,696 | 15,499,628 | 72.0385% |
| 5 | `reference-thp` | 119.035 | 65.065 | 4,200,448 | 15,471,700 | 27.1492% |
| 6 | `reference-reserve` | 117.485 | 65.065 | 11,165,696 | 15,499,628 | 72.0385% |
| 6 | `reference-thp` | 121.215 | 65.065 | 4,247,552 | 15,355,452 | 27.6615% |
| 6 | `typed-start` | 87.400 | 65.065 | 15,208,448 | 15,208,764 | 99.9979% |

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/reference-thp/holtrace-verify` | 119.223 | 118.480–121.215 | 110.811 | 8.469 | 23,052,616 | 20.0326%–27.6615% |
| `build/reference-reserve/holtrace-verify` | 115.540 | 114.967–117.485 | 108.503 | 6.924 | 23,076,176 | 72.0385%–72.0385% |
| `build/typed-start` | 86.963 | 86.331–87.400 | 83.007 | 3.796 | 22,064,916 | 99.9979%–99.9979% |

## Page advice only in the x86 launchers

[Raw measurements](thp-triples.json) on CPU 17

| Group | Program | Wall s | Sample s | AnonHugePages KiB | Anonymous KiB | Coverage |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `holtrace-20261122` | 134.900 | 65.065 | 0 | 14,233,564 | 0.0000% |
| 1 | `typed-wide-thp` | 108.509 | 65.065 | 13,457,408 | 13,457,724 | 99.9977% |
| 1 | `typed-compact-thp` | 92.158 | 65.065 | 14,671,872 | 14,672,188 | 99.9978% |
| 2 | `typed-wide-thp` | 107.018 | 65.065 | 13,590,528 | 13,590,848 | 99.9976% |
| 2 | `typed-compact-thp` | 90.793 | 65.065 | 14,823,424 | 14,823,740 | 99.9979% |
| 2 | `holtrace-20261122` | 132.255 | 65.065 | 0 | 14,472,456 | 0.0000% |
| 3 | `typed-compact-thp` | 91.597 | 65.065 | 14,731,264 | 14,731,580 | 99.9979% |
| 3 | `holtrace-20261122` | 132.401 | 65.066 | 0 | 14,472,460 | 0.0000% |
| 3 | `typed-wide-thp` | 107.491 | 65.065 | 13,531,136 | 13,531,460 | 99.9976% |
| 4 | `holtrace-20261122` | 131.972 | 65.065 | 0 | 14,472,460 | 0.0000% |
| 4 | `typed-compact-thp` | 92.325 | 65.065 | 14,651,392 | 14,651,708 | 99.9978% |
| 4 | `typed-wide-thp` | 107.947 | 65.065 | 13,498,368 | 13,498,684 | 99.9977% |
| 5 | `typed-compact-thp` | 92.104 | 65.065 | 14,671,872 | 14,672,196 | 99.9978% |
| 5 | `typed-wide-thp` | 107.533 | 65.065 | 13,531,136 | 13,531,456 | 99.9976% |
| 5 | `holtrace-20261122` | 133.256 | 65.065 | 0 | 14,472,460 | 0.0000% |
| 6 | `typed-wide-thp` | 107.755 | 65.065 | 13,531,136 | 13,531,452 | 99.9977% |
| 6 | `holtrace-20261122` | 133.129 | 65.065 | 0 | 14,472,460 | 0.0000% |
| 6 | `typed-compact-thp` | 90.957 | 65.065 | 14,804,992 | 14,805,316 | 99.9978% |

| Program | Median s | Range s | User s | System s | Peak RSS KiB | Coverage range |
|---|---:|---:|---:|---:|---:|---:|
| `build/holtrace-20261122/holtrace-verify` | 132.765 | 131.972–134.900 | 116.980 | 15.621 | 23,052,332 | 0.0000%–0.0000% |
| `build/typed-wide-thp` | 107.644 | 107.018–108.509 | 103.704 | 3.808 | 22,120,220 | 99.9976%–99.9977% |
| `build/typed-compact-thp` | 91.851 | 90.793–92.325 | 87.973 | 3.818 | 22,064,924 | 99.9978%–99.9979% |
