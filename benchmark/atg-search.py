#!/usr/bin/env python3
"""Time the Linux search child and cross-check with untraced saved-hint pairs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
from statistics import median
import struct
import subprocess
import sys
import tempfile
import time


def describe(path):
    with open(path, "rb") as f:
        return dict(bytes=os.fstat(f.fileno()).st_size,
                    sha256=hashlib.file_digest(f, "sha256").hexdigest())


def describe_hints(path):
    data = path.read_bytes()
    magic, count, size = struct.unpack_from("<8sQQ", data)
    if magic != b"HTECHO01" or not 0 < size < len(data):
        raise ValueError("unexpected hint header")
    appendix = data[-size:]
    claims = [1 + int(line[1:], 32) for line in appendix.splitlines() if line.startswith(b"S")]
    return dict(**describe(path), vectors=count, appendix_bytes=size, claims_one_based=claims)


def search_interval(log):
    # Trace the launcher only. It drains the search pipe *before* waitpid,
    # so the duration of wait4 alone would miss almost the entire search.
    lines = log.read_text()
    (start, pid), = re.findall(
        r"^([0-9.]+) clone3?\(.*\) += (\d+) <", lines, re.M)
    (wait, duration), = re.findall(
        rf"^([0-9.]+) wait4\({pid}, .*WEXITSTATUS\(s\) == 0.*\) += {pid} <([0-9.]+)>",
        lines, re.M)
    return round(float(wait) - float(start) + float(duration), 6)


def measure(command, log=None):
    if log is not None:
        command = ["strace", "-qq", "-ttt", "-T", "-e", "trace=clone,clone3,wait4",
                   "-o", log, *command]
    with tempfile.TemporaryFile() as output:
        start = time.monotonic()
        proc = subprocess.Popen(command, stdout=output, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(proc.pid, 0)
        elapsed = time.monotonic() - start
        proc.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        result = output.read().decode().strip()
    if proc.returncode or result != "accepted 1 requests":
        raise RuntimeError((command, proc.returncode, result))
    run = dict(seconds=round(elapsed, 6), peak_kib=usage.ru_maxrss,
               major_faults=usage.ru_majflt, verdict=result)
    if log is not None:
        interval = search_interval(log)
        if not 0 < interval < elapsed:
            raise RuntimeError((interval, elapsed))
        run.update(search_seconds=interval, search_fraction=round(interval/elapsed, 6))
    print(command[0], "saved" if "--hints" in command else "automatic", run,
          file=sys.stderr, flush=True)
    return run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path, help="decompressed flt-atg.50")
    proof = parser.parse_args().proof.resolve()
    os.chdir(Path(__file__).resolve().parents[1])
    cpu, = os.sched_getaffinity(0)  # taskset -c N
    reader = "build/holtrace-goals"
    goal = "tests/fermat-goals.50"
    files = {f: describe(f) for f in (reader, reader+"-search", goal)}
    files[proof.name] = describe(proof)
    compressed = Path(str(proof)+".zst")
    if compressed.exists():
        files[compressed.name] = describe(compressed)
    prefix = [reader, "--expect", "1"]
    inputs = [goal, proof]
    with tempfile.TemporaryDirectory(dir="build") as directory:
        hints = Path(directory)/"hints"
        log = Path(directory)/"times"
        warmup = measure([*prefix, "--save-hints", hints, *inputs])
        info = describe_hints(hints)

        auto = [*prefix, *inputs]
        saved = [*prefix, "--hints", hints, *inputs]
        traced = [measure(auto, log) for _ in range(3)]
        commands = {"automatic": auto, "saved": saved}
        pairs = []
        for i in range(4):
            order = list(commands) if i % 2 == 0 else list(reversed(commands))
            pairs.append({key: measure(commands[key]) for key in order})

    summary = {k: median(r[k] for r in traced)
               for k in ("seconds", "search_seconds", "search_fraction")}
    ordinary = {k+"_seconds": median(r[k]["seconds"] for r in pairs) for k in commands}
    ordinary["paired_saving_seconds"] = median(
        r["automatic"]["seconds"]-r["saved"]["seconds"] for r in pairs)
    ordinary["paired_saving_fraction"] = median(
        1-r["saved"]["seconds"]/r["automatic"]["seconds"] for r in pairs)
    result = dict(revision=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                  cpu=cpu, kernel=os.uname().release,
                  model=next(s.split(": ", 1)[1] for s in Path("/proc/cpuinfo").read_text().splitlines()
                             if s.startswith("model name")),
                  conditions="Warm files, default page policy. Timings exclude download and decompression.",
                  files=files, hints=info, save_hints_warmup=warmup,
                  interval="Parent clone entry to successful wait4 return. Child untraced.",
                  traced=traced, traced_medians=summary, untraced_pairs=pairs,
                  untraced_medians={k: round(v, 6) for k, v in ordinary.items()})
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
