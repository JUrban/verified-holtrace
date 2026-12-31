# What must the loader supply to holtrace-goals?

Start with [`ht_goals_flat`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_flat.ml#L220). It describes a snapshot
**before the first instruction**. An auditor can check registers,
addresses and memory in that snapshot without computing the result of
the descriptor builder or the declaration scan.

```text
HT_GOALS_FLAT_ENTRY
  ht_goals_flat stream pc r ra gs files s
  ==> ht_goals_entry stream pc r ra gs files s

HT_GOALS_FLAT_MACHINE
  hoare x86 (ht_goals_flat stream pc r ra gs files)
            (ht_goals_return stream r ra gs)
```

Here `gs` and `files` are the original bytes of the goals file and the
list of proof files. The call returns to `ra`. A zero in `RAX` makes no
claim. Otherwise the count plus one is in `RAX` in general mode and in
`R12` in streaming mode. [`ht_requests_proved`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/request_answer.ml#L5)
says how the count, the meanings of shared symbols and the derivation
of each request relate to `gs`. See [the proof guide](MANY.md#what-should-i-read-in-the-proof)
for the logic.

For [`holtrace-statements`](STATEMENTS.md) use the same register and
descriptor layout with its own two instruction tables, selected engine
and return predicate. The stack interval changes with the engine.
The [ELF check](scripts/statement_stacks.py) covers every continuation.
The [live entry check](tests/goals-entry.py) takes `--statements` and
checks the stack interval for the current soft limit.

On `main` after v4 the streaming [instruction table](src/sheet.inc)
uses [checked archive entries](proof/reader_local.ml). The
[assembler proof](scripts/catalog.patch) checks all 9,637 generated
rows and the 138 zero rows that keep the same layout. The [replay
log](benchmark/prove-goals-local.txt) identifies the new table.
Use the table from the revision you build. The [INT_NEG_0 audit](benchmark/goals-local.txt)
checks the loader on both original files.

The default launcher now supplies the [larger proved stack](benchmark/prove-large.txt).
The earlier `holtrace-goals-v3` tag and `make holtrace-goals-small`
use the previous stack size. Both ranges and the formula for a
[custom build](LIMITS.md) are given below.

Use the [v4 checkout](MANY.md#which-revision-should-i-audit) to read
this page offline. Build from the repository root. The `audit/` directory
contains a reading copy of the files after specialization.

Proof and assembly links on this page open the [exact v4 sources](https://github.com/JUrban/verified-holtrace/tree/holtrace-goals-v4/audit)
from the clean replay. The [source manifest](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/REPLAY.sha256)
covers the generated modules as well. The [replay record](benchmark/prove-holtrace-goals-v4.txt)
contains the printed statements. The checklist below uses a simple sufficient
layout. It keeps whole buffers separate where the theorem sometimes
needs only parts of them to be disjoint.

## Which registers and bytes do both modes use?

Use little-endian words. A descriptor consists of a 64-bit pointer
followed by a 64-bit count. Lengths are in bytes unless specified.
Take all ranges half open and keep them within the address space.

| At entry | General mode | Streaming mode |
|---|---|---|
| `RIP = pc` | `rq_check` | `ht_deck_start` |
| `RSP = r+16` | Word at `RSP` is `ra` | Word at `RSP` is `ip`, the address of `ht_reserve`. Next word is `ra` |
| `RDI = f` | Directory of file descriptors | Same first slot, room for the rest and scratch |
| `RSI` | Number of proof files | Arbitrary |
| `RDX = l`, `RCX = d` | Writable reader memory `[l,d)` | Same |
| `R8 = t` | General instruction table | Streaming instruction table |
| `R9 = n` | Unsigned 64-bit tick budget | Same |

* Put `(g, LENGTH gs)` at `f` with exactly `gs` at `g`. In general mode
  follow it with one such descriptor per proof, in order, and provide
  each proof's bytes. This completes the general-mode inputs.
* Supply the 940 bytes of `rq_check`. In streaming mode place the
  173-byte builder and 183-byte scan immediately before it, starting
  at `pc` and `pc+173`. The runtime starts at `pc+356`.
* Reserve 9,775 rows of eight bytes at `t`. The [decoder](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/rq_io.ml#L5)
  reads three 16-bit fields at offsets 0, 2 and 4. Use the exact
  [9,318 general rows](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/src/intro_general.inc) or [9,775 streaming rows](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/src/sheet.inc).
  The native build pads the general table with zeros. The theorem
  constrains the three fields in each active row.
* Require `l` even, `l ≤ d ≤ 2^63` and `r+24 < 2^64`. Keep `[r,r+24)`
  outside the reader memory. Provide two writable save words at
  `[r,r+16)`. Separate the code, table, directory and input bytes
  from those writes. The reader memory and save words can start with arbitrary contents.

The general branch is [`ht_request_call`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/rq_machine.ml#L20) plus the
return word. Its register and range checks are [`rq_native_entry`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/rq_abi.ml#L8)
and [`rq_layout`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/rq_layout.ml#L14). The streaming branch uses
[`ht_flat_args`, `ht_flat_vm` and `ht_flat_fd`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_directory.ml).

## What else does streaming need?

There is one proof `bs`. Let `m` be its byte length and `extra` the
proposed appendix. The following are inputs even when the hints are wrong.

| Register | Initial contents |
|---|---|
| `RBX = a` | Pointer to the bytes of `bs` followed immediately by `extra` |
| `R14` | `m` |
| `R12` | Combined byte length, strictly less than `2^64 − 1` |
| `R13 = ctx` | Base of a writable 60 GiB reservation |
| `RBP = cfg` | Pointer to six descriptors occupying 96 bytes |
| `R15` | Either choice in the model. On hardware use zero unless the CPU and OS support AVX |

At `ip` load the 920-byte reservation routine, then the 23-byte relay
at `ip+920` and the 26,621-byte engine image at `ip+984`. The image
starts with 515 bytes of data, followed by 125 bytes of startup and
the typed checker. The [image check](scripts/check-requests-image.py)
compares the linked components with their proof inputs.

The [six descriptors](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/reserve_code.ml#L78) at `cfg` have these meanings.

| Offset | Target | Unit of count |
|---|---|---|
| 0 | Proposed final comparison | 16-bit words |
| 16 | Name directory at `root` | 48-byte rows |
| 32, 48, 64 | Three axiom comparisons | 16-bit words |
| 80 | `k` additional comparisons at `vr` | 16-byte descriptors, each counting 16-bit words |

Each [name row](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/outer_pins.ml#L87) has three descriptors. The first
names a byte string. The other two have length zero in this build.
The name bytes may point inside the original input. Supply the actual
vector contents and ensure all counts, including doubled word counts,
fit in 64 bits. No premise says these proposals prove the requests.

### What can the program overwrite?

* Reserve `112 + 16*k` bytes at `f` for descriptors, then `m` bytes
  immediately following them for scratch. Keep their sum and endpoints
  in range. The first 16 bytes are the goals descriptor. **All remaining
  bytes may be arbitrary.** The builder writes `6+k` descriptors starting
  at `f+16`. The scan writes scratch and the length at `f+40`.
* Keep this output area separate from the code and instruction table,
  first descriptor, goals, proof and appendix, configuration, name and
  comparison data, stack, reader memory and engine reservation. The
  precise checks are [`ht_flat_space`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_flat.ml) and
  [`ht_flat_hold`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_frame.ml#L75).
* Give the default engine `[r+24−3146264, r+32)`, a total of 3,146,272
  bytes including the caller's return word. For the small engine the
  range is `[r+24−49688, r+32)`, totaling 49,696 bytes. A specialization
  with F binder frames needs `48*F+536` bytes below `r+24` and eight
  bytes at that address. This can reuse the reader's stack. Keep the
  stack, engine reservation and reader memory separate from one another
  and from the code and input data. See [`ht_mapped_initial`,
  `ht_vm_external` and `ht_arena_external`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/arena_layout.ml#L342).

### What has to start at zero?

These are the [required zeros](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/reserve_store.ml#L18) inside the
reservation. The [head arrays](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/build/outer-proof/stores.ml#L121) and [tail](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/startup_preserve.ml#L60)
cover `2^28` words per array, skipping the first word for the tail.
The native launcher uses anonymous
zero-filled memory.

| Offset from `ctx` | Bytes required to be zero |
|---|---|
| 2, 16, 43 and 54 GiB | 2 GiB at each offset |
| 5 GiB + 8 bytes | 2 GiB minus 8 bytes |
| 30 GiB | 8 bytes |
| 57 GiB | 128 MiB |

The 512-byte context at `ctx` itself can be arbitrary. The reservation
routine writes it. The scan's scratch length can also be arbitrary.

## Can this layout actually exist?

**Yes, in the x86 model.** [`HT_GOALS_ENTRY_EXISTS`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_example.ml#L241)
quantifies over either mode, every return address, any goals bytes of
length at most 1 GiB and any single proof of length strictly below 8 GiB.
It constructs a state satisfying both entry conditions from which the
call returns. There is no assumption that a table, memory image or
suitable state already exists. With `pc` equal to `0x100000` for
streaming or `0x100164` for general mode, and `r = 0x7000000`, the
conclusion is

```text
∃s. ht_goals_flat stream pc r ra gs [bs] s ∧
    ht_goals_entry stream pc r ra gs [bs] s ∧
    eventually x86 (ht_goals_return stream r ra gs) s
```

| Address in the construction | Contents |
|---|---|
| `0x100000`, `0x100164` | Streaming start, runtime start |
| `0x110000` | Reservation routine, relay and engine as above |
| `0x200000` | Instruction table for the chosen mode |
| `0x300000`, `0x310000`, `0x320000`, `0x330000` | Configuration, one name row, one comparison descriptor, byte `x` |
| `0x400000` through `0x440000` in 64 KiB steps | Starts of five vector slots |
| `0x7000000` | `r`, with initial `RSP = r+16` |
| `0x10000000`, `0x80000000` | Goals, proof |
| `0x400000000` | File directory |
| `[0x800000000,0x900000000)` | Reader memory |
| `0x8000000000` | Start of the 60 GiB reservation |

The tick budget here is `2^40`. The more general `HT_GOALS_STREAM_EXAMPLE`
allows any appendix with combined length at most 8 GiB, any five vectors
of at most 32,768 halfwords each and either scan choice. The joint
example uses one LF byte and five one-word vectors. General mode needs
none of the engine data and `HT_GOALS_GENERAL_EXAMPLE` allows a full
8 GiB proof. These size bounds and addresses belong to the examples.
`HT_GOALS_FLAT_MACHINE` applies to any layout satisfying its premise.

The [table proof](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_table.ml) checks the indices and field
widths from the actual instruction definitions and constructs bytes that
decode to them. The [memory proof](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_memory.ml) places disjoint
byte lists, supplies the zero tail and sets the registers. In the other
direction, [`HT_GOALS_FLAT_ENTRY`](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_flat.ml) uses the
[write bounds](https://github.com/JUrban/verified-holtrace/blob/holtrace-goals-v4/audit/proof/goals_frame.ml) to preserve all later inputs.
The proof handles every permitted result of the builder and scan
internally.

This establishes that the premise is satisfiable. Acceptance still
depends on the input, hints and available resources. Linux mapping
success, the ABI adapter and reporting are outside the theorem.

The [current launcher](MANY.md#which-process-reads-my-proof) runs
automatic search in a child that installs a Linux filter before parsing
and exits before this snapshot. The [v4 comparison](benchmark/holtrace-goals-v4.txt)
checks all eight components against v3. Only the streaming proof engine
changed. The reader and both instruction tables are identical.

## How can I check it?

```sh
make test-holtrace-goals
python3 scripts/check-requests-image.py --goals
make test-holtrace-goals-entry
HT_SCALAR=1 python3 tests/goals-entry.py
# With the HOL Light proof dependencies
make prove-holtrace-goals
```

The [native checks](benchmark/holtrace-goals-v4.txt) sample real
calls with GDB on Linux. Before the builder runs, the [test](tests/goals-entry.py)
reads the input bytes and required zeros, checks the code and ranges,
then overwrites the output descriptors and clears the count. It follows
the program through the scan, engine and return. The [clean HOL Light
replay](benchmark/prove-holtrace-goals-v4.txt) checks the theorem.
See [reproduction instructions](REPRODUCE.md#build-and-prove-the-checker)
for the dependencies.
