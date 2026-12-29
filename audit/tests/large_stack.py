"""Both large launchers supply workspace independent of the process stack."""
from pathlib import Path
import resource
import subprocess
import tempfile

from task_limits import HEADER, binder, repeated


def small_stack():
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    size = 512 * 1024
    if soft == resource.RLIM_INFINITY or soft > size:
        resource.setrlimit(resource.RLIMIT_STACK, (size, hard))


with tempfile.TemporaryDirectory() as tmp:
    goals = Path(tmp)/"empty.50"
    goals.write_text(HEADER)
    proof = Path(tmp)/"proof.50"
    for depth in (16625, 65536, 65537):
        text = binder(depth)
        proof.write_text(text)
        r = subprocess.run(["build/diagnose-goals-small", "--stream", "--expect", "0", goals, proof],
                           capture_output=True, text=True, timeout=30)
        assert r.returncode == 100 and not r.stdout, r
        assert f"needs {depth} frames (stack limit 1024)" in r.stderr, r
        assert ("try make holtrace-goals-large" in r.stderr) == (depth <= 65536), r
        for wrong in (False, True):
            proof.write_text(text[:-3]+"t0\n" if wrong else text)
            for cmd in (["build/check-large"], ["build/holtrace-goals", "--stream"],
                        ["build/diagnose-goals", "--stream"]):
                r = subprocess.run(cmd+["--expect", "0", goals, proof], preexec_fn=small_stack,
                                   capture_output=True, text=True, timeout=30)
                accepted = not wrong and depth <= 65536
                assert r.returncode == (0 if accepted else 100), r
                assert ("accepted" in r.stdout) == accepted, r
                if cmd[0] == "build/diagnose-goals":
                    assert "try make holtrace-goals-large" not in r.stderr, r
                    if accepted:
                        assert "diagnosis:" not in r.stderr, r
                if cmd[0] != "build/holtrace-goals" and not wrong and not accepted:
                    assert "needs 65537 frames (stack limit 65536)" in r.stderr, r
    for rule, n, budget in [("T", 24, 1 << 26), ("S", 23, 1 << 24),
                            ("F", 23, 1 << 24), ("C", 22, 1 << 24)]:
        proof.write_text(repeated(n, rule))
        r = subprocess.run(["build/diagnose-goals", "--stream", "--expect", "0", goals, proof],
                           preexec_fn=small_stack, capture_output=True, text=True, timeout=30)
        assert r.returncode == 100 and not r.stdout, r
        assert f"at claim 2, {rule}" in r.stderr and "exceeds visit limit" in r.stderr, r
        assert f"visits, limit {budget}" in r.stderr, r
print("PASS: default diagnostic at 65536 frames and T/S/F/C visit limits, small at 1024")
print("PASS: large stack boundaries and false conclusions under a 512 KiB process stack")
