"""One warm input on one CPU. Each binary runs in each position twice."""
from itertools import permutations
import json
from pathlib import Path
from statistics import median
import sys
from run import digest, machine, run

info = machine()
c, wide, filtered, path = sys.argv[1:]
# Keep historical field names when comparing the original three programs.
label = "compact" if Path(filtered).name.startswith("typed-compact") else "filtered"
if c == "build/reference-thp/holtrace-verify":
    if (wide, filtered) != ("build/typed-wide-thp", "build/typed-start"):
        raise ValueError("use the wide and linked compact programs with page advice")
    label = "start"
    info["c_variant"] = "reference-thp.py"
fingerprint = digest(path)
if fingerprint != '6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36':
    raise ValueError('unexpected pruned FLT input')
programs = [dict(binary=b, sha256=digest(b)) for b in (c, wide, filtered)]
expected_c = ('97dec35e3a5f6e6d41f7e48db13c1801a9f438859cb7b94f2593ed6a958dce94' if label == "start"
              else '89f5ba894c30aabfec4fdee70f940fbb6b2d94d1f5803225e4c3915ff60ef0b4')
if programs[0]['sha256'] != expected_c:
    raise ValueError('unexpected C build')
orders = [(0,1,2), (1,2,0), (2,0,1), (0,2,1), (2,1,0), (1,0,2)]
assert sorted(orders) == list(permutations(range(3)))
triples = []
for number, order in enumerate(orders, 1):
    samples = []
    wall = {}
    for j in order:
        cfg = programs[j]
        verdict, timing = run(cfg['binary'], path, j != 0, faults=label != "filtered")
        if verdict != cfg.setdefault('verdict', verdict):
            raise ValueError('inconsistent verdict')
        samples.append(dict(program=j, **timing))
        wall[j] = timing['wall_s']
        print(number, samples[-1], file=sys.stderr, flush=True)
    triples.append({"samples": samples, "wide_over_c": wall[1]/wall[0],
                    label+"_over_c": wall[2]/wall[0], label+"_over_wide": wall[2]/wall[1]})
for j, cfg in enumerate(programs):
    if digest(cfg['binary']) != cfg['sha256']:
        raise ValueError('binary changed')
    values = [r['wall_s'] for t in triples for r in t['samples'] if r['program'] == j]
    cfg.update(median_s=median(values), range_s=[min(values), max(values)])
if digest(path) != fingerprint:
    raise ValueError('input changed')
ratios = {key: median(t[key] for t in triples) for key in triples[0] if key != 'samples'}
print(json.dumps(dict(**info, programs=programs, triples=triples, median_ratios=ratios,
                      file=path, size=Path(path).stat().st_size, sha256=fingerprint), indent=2))
