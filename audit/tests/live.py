"""Cross-check live.cpp with forward graph reachability on generated records.

These are dependency fixtures, not mathematical certificates. This test
builds the graph before serialization and never parses an index.
"""
import array
import json
from pathlib import Path
import random
import subprocess
import tempfile


def fixture(seed):
    rng = random.Random(seed)
    rows = ["HOLTrace 1", "b0bool"]
    children, claims = [], []
    tb, tt, hb, ht = [], [], [], []
    pinned, active = {}, {}

    def ref(i, ends):
        ends[i] = len(rows)+1
        back = len(ends)-i
        if back <= 10 and rng.randrange(2):
            return "!@#$%^&*()"[back-1]
        neg = rng.randrange(2)
        n = back if neg else i
        digits = ""
        while not digits or n:
            digits = "0123456789ABCDEFGHIJKLMNOPQRSTUV"[n % 32] + digits
            n //= 32
        return ("-" if neg else "") + digits + " "

    def term():
        if not children or rng.randrange(5) == 0:
            row = "d!x"
            pair = []
        else:
            pair = rng.choices(range(len(children)), k=2)
            row = rng.choice("ef")+"!"+"".join(ref(i, tt) for i in pair)
        children.append(pair)
        rows.append(row)
        tb.append(len(rows))
        tt.append(len(rows))

    for _ in range(10):
        term()
    for _ in range(25):
        if rng.randrange(4) == 0:
            i = rng.randrange(len(children))
            pinned.setdefault(i, len(rows)+1)
            rows.append("C"+ref(i, tt)+"name")
        parents, args = [], []
        if not claims:
            args = [rng.randrange(len(children))]
            rows.append("R"+ref(args[0], tt))
        else:
            parents = [rng.randrange(len(claims))]
            args = rng.choices(range(len(children)), k=2)
            rows.append("S"+ref(parents[0], ht)+"".join(ref(j, tt) for j in args))
        start = len(rows)
        for _ in range(rng.randrange(6)):
            term()
        roots = rng.choices(range(len(children)), k=rng.randrange(1, 5))
        rows.append("t"+"".join(ref(i, tt) for i in roots))
        claims.append(roots)
        hb.append(len(rows))
        ht.append(len(rows))
        for when in range(start, len(rows)+1):
            active[when] = (set(args), set(parents))
    rows.append("/"+ref(len(claims)-1, ht)+"final")
    return rows, tb, tt, hb, ht, pinned, active, children, claims


def oracle(rows, tb, tt, hb, ht, pinned, active, children, claims):
    history = {k: [] for k in ("term_slots", "theorem_slots", "theorems",
                               "sequent_cells", "term_nodes")}
    active_graph = []
    for when in range(1, len(rows)+2):
        terms = {i for i in range(len(tb)) if tb[i] <= when <= tt[i]}
        proofs = {i for i in range(len(hb)) if hb[i] <= when <= ht[i]}
        history["term_slots"].append(len(terms))
        history["theorem_slots"].append(len(proofs))
        if when == len(rows)+1:
            proofs.add(len(claims)-1)
        if when in active:
            args, parents = active[when]
            terms.update(args)
            proofs.update(parents)
        history["theorems"].append(len(proofs))
        history["sequent_cells"].append(sum(len(claims[i]) for i in proofs))
        terms.update(i for i, t in pinned.items() if t <= when)
        for h in proofs:
            terms.update(claims[h])
        todo = list(terms)
        while todo:
            for i in children[todo.pop()]:
                if i not in terms:
                    terms.add(i)
                    todo.append(i)
        history["term_nodes"].append(len(terms))
        active_graph.append(terms)
    return history, active_graph


with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp)/"graph.50"
    for seed in range(12):
        data = fixture(seed)
        path.write_text("\n".join(data[0])+"\n")
        hints = path.with_suffix(".slots")
        result = json.loads(subprocess.check_output(["build/live", path, hints],
                                                    stderr=subprocess.PIPE))
        counts_by_kind, graphs = oracle(*data)
        capacity, *physical = array.array("I", hints.read_bytes())
        assert len(physical) == len(data[1])
        assert all(1 <= i <= capacity for i in physical)
        assert capacity == max(counts_by_kind["term_nodes"])
        for graph in graphs:
            assert len({physical[i] for i in graph}) == len(graph)
        for key, counts in counts_by_kind.items():
            value = result[key]
            assert value["peak"] == max(counts), (seed, key, value)
            assert value["line"] == counts.index(max(counts))+1, (seed, key, value)
            assert value["eof"] == counts[-1], (seed, key, value)
print("PASS: live sets match per-record reachability on 12 generated shared graphs")
