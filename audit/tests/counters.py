"""Check exit status, output forwarding and event availability reporting."""
import json
import subprocess

for code in (0, 100, 111):
    p = subprocess.run(["build/counters", "python3", "-c",
                        f"print(sum(range(100000))); exit({code})"], capture_output=True)
    assert p.returncode == code and p.stdout == b"4999950000\n"
    r = json.loads(p.stderr)
    assert r["wall_s"] > 0 and r["rss_kib"] > 0 and r["minor_faults"] > 0
    for event in ("cycles", "instructions", "llc_load_misses", "dtlb_load_misses"):
        item = r[event]
        if "errno" in item:
            assert item["errno"] > 0
        else:
            assert 0 <= item["running_ns"] <= item["enabled_ns"] and item["raw"] >= 0
print("PASS: child exit statuses, stdout and per-process counter reports")
print(p.stderr.decode().strip())
