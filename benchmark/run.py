"""Fresh execs of a single-threaded checker on warm local files, Linux."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import statistics
import subprocess
import sys
import time
import tempfile


def digest(path):
    with open(path, 'rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def check_reference(binary, variant):
    # The upstream Makefile uses -g. Absolute build paths affect both
    # debug information and the GNU build ID. Compare allocated contents
    # without that note, and always record the actual ELF digest too.
    expected = {
        "original": "e96ed5f01adbe5edd791340e8ee3d161664484ccdaa49ea58775b64bb8850877",
        "hint": "70fc18ddebfa5eb5b838fc7feda07ee890ac5c5a08e859b0efff0618db6464d9",
        "snapshot": "9d16235f8d5d7f03758a4361c9981711e1a774644376c0a5866d7d6d283f595c",
        "reserve": "12581213165018fbd609172fd797b84e5d5e7705e6a078fa401aec2980a6da05",
    }
    with tempfile.TemporaryDirectory() as work:
        image = Path(work)/"image"
        subprocess.run(["objcopy", "-O", "binary", "--remove-section=.note.gnu.build-id",
                        binary, image], check=True)
        actual = digest(image)
    if actual != expected[variant]:
        raise ValueError(f"unexpected {variant} reference image {actual}")
    return actual


def read_pages(pid):
    # The measure wrapper forks exactly one checker. Read its aggregate
    # mapping statistics once while the two processes share the same CPU.
    checker, = Path(f"/proc/{pid}/task/{pid}/children").read_text().split()
    fields = Path(f"/proc/{checker}/smaps_rollup").read_text().splitlines()
    sizes = {k.rstrip(":"): int(n) for k, n, unit in
             (line.split() for line in fields if line.startswith(("Anonymous:", "AnonHugePages:")))
             if unit == "kB"}
    return dict(anonymous_kib=sizes["Anonymous"], anon_huge_kib=sizes["AnonHugePages"])


def run(binary, path, typed, faults=False, sample_pages=False, sample_delay=65, target="fermat", huge_pages=False,
        reference_verdict=None):
    with open(path, 'rb') as stream:
        start = time.monotonic_ns()
        command = ['build/measure', binary]
        if typed or faults:
            command.append('--latency')
        if typed:
            if huge_pages:
                command.append("--huge-pages")
            command.extend([target, path])
        if sample_pages:
            with subprocess.Popen(command, stdin=stream, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE) as proc:
                try:
                    output = proc.communicate(timeout=sample_delay)
                except subprocess.TimeoutExpired:
                    sampled_at = (time.monotonic_ns() - start) / 1e9
                    pages = read_pages(proc.pid)
                    output = proc.communicate()
                else:
                    raise RuntimeError("checker exited before the page sample", output)
                child = subprocess.CompletedProcess(command, proc.returncode, *output)
        else:
            child = subprocess.run(command, stdin=stream, capture_output=True)
        verdict = child.stdout.decode().strip()
        if not typed and reference_verdict is not None:
            accepted = verdict == reference_verdict
        elif target == "framer":
            accepted = verdict == "accepted framer statement in trace context" if typed else verdict.startswith("verified ")
        elif target == "fermat":
            accepted = (verdict == "accepted fermat statement with 26 declaration checks"
                        if typed else verdict.startswith("verified "))
        else:
            c_verdict = {
                "prime": ("verified 2398513 bytes, 359399 lines, 597 types, 176338 terms, "
                          "91068 infs, 91068 thms, 6 typedefs"),
                "multi": ("verified 878049841 bytes, 114150258 lines, 235641 types, 57722762 terms, "
                          "28085600 infs, 28085600 thms, 26 typedefs"),
            }[target]
            accepted = verdict == (f"accepted {target} statement in trace context" if typed else c_verdict)
        if child.returncode or not accepted:
            raise RuntimeError((child.returncode, verdict, child.stderr))
        elapsed = (time.monotonic_ns() - start) / 1e9
        user, system, rss = child.stderr.split()[-3:]
        result = dict(wall_s=elapsed, user_s=float(user), sys_s=float(system), rss_kib=int(rss))
        if sample_pages:
            result["pages"] = dict(elapsed_s=sampled_at, **pages)
        if typed or faults:
            result["minor_faults"] = int(child.stderr.split()[-4])
        return verdict, result


def bench(binary, path, typed):
    sha = digest(path)  # warm the file before timing
    records = []
    for i in range(5):
        records.append(run(binary, path, typed))
        if typed:
            print(path, i+1, records[-1], file=sys.stderr, flush=True)
    verdict, = {v for v, _ in records}
    results = [r for _, r in records]
    wall = [r["wall_s"] for r in results]
    return dict(file=path, size=Path(path).stat().st_size, sha256=sha, verdict=verdict,
                samples=results, median_s=statistics.median(wall),
                range_s=[min(wall), max(wall)])


def machine():
    cpu = int(os.environ.get("CPU", min(os.sched_getaffinity(0))))
    os.sched_setaffinity(0, {cpu})
    proc = Path('/proc/cpuinfo').read_text()
    return dict(cpu=cpu, model=re.search(r'model name\s*: (.*)', proc)[1],
                cores=len(set(re.findall(r'physical id\s*: (\d+).*?core id\s*: (\d+)', proc, re.S))),
                threads=proc.count('processor\t'), memory=Path('/proc/meminfo').read_text().splitlines()[0],
                os=platform.platform(), gcc=subprocess.check_output(['gcc', '--version'], text=True).splitlines()[0])


if __name__ == "__main__":
    typed = sys.argv[1] == "--typed"
    if typed:
        del sys.argv[1]
    binary = sys.argv[1]
    print(json.dumps(dict(**machine(), binary=binary, sha256=digest(binary),
                          inputs=[bench(binary, path, typed) for path in sys.argv[2:]]), indent=2))
