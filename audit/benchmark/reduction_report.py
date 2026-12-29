"""Cross-check the archived native proof chain and balanced measurements."""
import json
from pathlib import Path
from statistics import median

from reduce import stages

ROOT = Path(__file__).parent
IMAGE = "a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f"
VERDICT = "accepted fermat statement with 26 declaration checks"
ORDER = ("0132", "1203", "2310", "3021", "0213", "3120")


def reference(row):
    return ("verified {bytes} bytes, {lines} lines, {types} types, {terms} terms, "
            "{inferences} infs, {claims} thms, {subsets} typedefs").format(**row)


def require(cond, label):
    if not cond:
        raise ValueError(f"inconsistent records for {label}")


def paired(path, first, last):
    data = json.loads(path.read_text())
    c, x = data["programs"]
    require(c["binary"] == "build/holtrace-20261122/holtrace-verify"
            and x["binary"] == "build/verified-holtrace" and x["image"] == IMAGE
            and not data["page_advice"] and data["sample_delay"] == 45, path)
    for record, row in zip(data["inputs"], (first, last), strict=True):
        require((record["claims"], record["size"], record["sha256"])
                == (row["claims"], row["bytes"], row["sha256"]), path)
    values = [[], []]
    for group, order in zip(data["groups"], ORDER, strict=True):
        times = {}
        for r, k in zip(group, order, strict=True):
            i, j = divmod(int(k), 2)
            verdict = VERDICT if j else reference((first,last)[i])
            page = r["pages"]
            require((r["input"], r["program"], r["verdict"]) == (i,j,verdict)
                    and 45 <= page["elapsed_s"] < r["wall_s"]
                    and 0 < page["anonymous_kib"] <= r["rss_kib"]
                    and page["anon_huge_kib"] == 0, path)
            times[i,j] = r["wall_s"]
        for j in range(2):
            values[j].append(times[1,j]/times[0,j])
    return [median(v) for v in values]


def report():
    chain = stages("fermat", "data")
    original = chain[0][1]
    first = dict(**original["sequents"], sha256=original["source"],
                 inferences=109639393, lines=432453897, subsets=25)
    rows = [("pruned", first)]
    print("""# Native Fermat proof reductions

The [reproduction command](../REPRODUCE.md#reproduce-a-shorter-native-proof)
builds one certificate per stage. Every retained file is independently
checkable from the beginning with the same goal, three allowed axioms
and 26 declaration checks. The untrusted producer can be discarded.

| Stage | Claims | Terms | Bytes | Claims removed in this pass | Terms removed in this pass |
|---|---:|---:|---:|---:|---:|""")
    print(f"| Original | {first['claims']:,} | {first['terms']:,} | {first['bytes']:,} | — | — |")
    for name, run, after in chain:
        prev = rows[-1][1]
        before = run.get("before", first)
        require(run["source"] == prev["sha256"] and run["image"] == IMAGE
                and all(before[k] == prev[k] for k in ("bytes","terms","types","claims"))
                and reference(after) == after["reference"] and after["checker"] == VERDICT
                and after["subsets"] == 25 and after["inferences"] == after["claims"]+1
                and len(bytes.fromhex(after["sha256"])) == 32, name)
        stem = {"shortened":"shortening", "subsumed":"subsume"}.get(name,name)
        src = stem+"-fermat.json"
        print(f"| [{name}]({src}) | {after['claims']:,} | {after['terms']:,} | {after['bytes']:,} | "
              f"{prev['claims']-after['claims']:,} | {prev['terms']-after['terms']:,} |")
        rows.append((name,after))
    print()
    print("Cumulative reduction in claims, terms and bytes, respectively, was " +
          ", ".join(f"{1-rows[-1][1][k]/first[k]:.2%}" for k in ("claims","terms","bytes"))+".")
    layout = stages("fermat", "atoms-partitioned")
    name, run, after = layout[-1]
    require(layout[:-1] == chain[:-1] and reference(after) == after["reference"]
            and after["checker"] == VERDICT and run["before"]["terms"] == after["terms"]
            and all(after[key] == rows[-2][1][key] for key in ("types","inferences","subsets"))
            and len(bytes.fromhex(after["sha256"])) == 32, name)
    rows.append((name,after))
    print(f"""
### Alternative term layout

[Term placement](partition-atoms-fermat.json) branches from `atoms`.
It adds {run['before']['pads']:,} unused variable declarations to separate constant
and variable bits. The result has {after['claims']:,} claims, {after['terms']:,} terms
and {after['bytes']:,} bytes. Pruning again would remove the padding.
Use `THROUGH=atoms-partitioned make reduce-fermat` to reproduce the
[file used for timing](../RESULTS.md#partitioned-atomic-proof).""")
    print("""
## Effect on checking time

Each ratio compares the named proof to the original in six balanced
groups on the same core. Each group includes both files on both
programs. A ratio below one means the rewritten proof was faster.
These are medians of within-group ratios with no page advice and
unmodified C. The files are warm and proof production is excluded.
[Times and caveats](../RESULTS.md#matched-runs-on-shorter-native-proofs)
include the separate experiments with huge pages.

| Stage | C ratio | Verified x86 ratio |
|---|---:|---:|""")
    for name, row in rows[1:]:
        path = ROOT/(name+"-pairs.json")
        if path.exists():
            c, x = paired(path, first, row)
            print(f"| [{name}]({path.name}) | {c:.3f} | {x:.3f} |")
    print("""
## File identity

| File in `build/` | SHA-256 |
|---|---|""")
    for name, row in rows:
        print(f"| `fermat-{name}.50` | `{row['sha256']}` |")
    print("""
`make test-reduction-report` checks the archived counts, digest chain,
verdict strings and timing records. It reads no proof files. A digest
identifies a run and cannot replace checking the proof.""")


if __name__ == "__main__":
    report()
