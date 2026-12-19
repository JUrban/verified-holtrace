"""Single pass at each width with the same logical DAG and projected store."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import run


def main():
    report = run.machine()
    binary, proof, hints = map(Path, ("build/reuse", "build/fermat-pruned.50", "build/pruned.slots"))
    report["hashes"] = {str(f): run.digest(f) for f in (binary, proof, hints)}
    if (report["hashes"][str(proof)] != "6d3942209d3e2e2cb8d2246680143f5c9c3f28807f57dfbbaa12dfc5879eed36" or
        report["hashes"][str(hints)] != "3f21593ba2b44a65a411a60f49d15243d45abf71eb4062794eeedcba3e7b9b2b"):
        raise ValueError("unexpected proof or slot file")
    samples = report["samples"] = []
    for bits in (25, 23, 29, 28, None):
        env = os.environ.copy()
        env.pop("HT_REUSE", None)
        if bits:
            env["HT_REUSE"] = str(bits)
        r = subprocess.run(["build/counters", binary, "fermat", proof], env=env,
                           capture_output=True, text=True)
        record = re.fullmatch(r"named=(\d+) slots=(\d+) lookup_steps=(\d+) unlink_steps=(\d+)\n", r.stdout)
        if r.returncode or not record:
            sys.exit(f"probe failed at width {bits}: {r.returncode} {r.stdout} {r.stderr}")
        named, slots, probes, unlinks = map(int, record.groups())
        if named != 212606319 or slots != (7384673 if bits else 0):
            raise ValueError("unexpected named graph")
        sample = dict(bits=bits, head_bytes=4<<bits if bits else 8<<28,
                      named=named, slots=slots, lookup_steps=probes, unlink_steps=unlinks,
                      **json.loads(r.stderr))
        samples.append(sample)
        print(json.dumps(sample), file=sys.stderr, flush=True)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
