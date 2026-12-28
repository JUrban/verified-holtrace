"""Both large launchers supply workspace independent of the process stack."""
from pathlib import Path
import resource
import subprocess
import tempfile

from task_limits import HEADER, binder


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
        r = subprocess.run(["build/diagnose-goals", "--stream", "--expect", "0", goals, proof],
                           capture_output=True, text=True, timeout=30)
        assert r.returncode == 100 and not r.stdout, r
        assert f"needs {depth} frames (stack limit 1024)" in r.stderr, r
        assert ("try make holtrace-goals-large" in r.stderr) == (depth <= 65536), r
        for wrong in (False, True):
            proof.write_text(text[:-3]+"t0\n" if wrong else text)
            for cmd in (["build/check-large"], ["build/holtrace-goals-large", "--stream"]):
                r = subprocess.run(cmd+["--expect", "0", goals, proof], preexec_fn=small_stack,
                                   capture_output=True, text=True, timeout=30)
                accepted = not wrong and depth <= 65536
                assert r.returncode == (0 if accepted else 100), r
                assert ("accepted" in r.stdout) == accepted, r
                if len(cmd) == 1 and not wrong and not accepted:
                    assert "needs 65537 frames (stack limit 65536)" in r.stderr, r
print("PASS: large stack boundaries and false conclusions under a 512 KiB process stack")
