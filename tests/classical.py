"""X requests must match the independent policy even when the goal is exact."""
from pathlib import Path
import subprocess


def check(target, data, ok=False):
    p = subprocess.run(["build/" + target], input=data, capture_output=True, timeout=10)
    export = {"excluded-middle": b"EXCLUDED_MIDDLE", "pair-exists": b"PAIR_EXISTS_THM"}
    want = (0, b"accepted " + export[target] + b"\n") if ok else (100, b"")
    assert (p.returncode, p.stdout) == want and not p.stderr, (target, data[-90:], p)


middle = Path("build/excluded-middle.50").read_bytes()
pair = Path("build/pair-exists.50").read_bytes()
assert pair.startswith(middle)
check("pair-exists", pair, True)
check("excluded-middle", middle, True)
check("pair-exists", middle)
check("excluded-middle", pair)
check("pair-exists", pair.replace(b"C!I\n", b"C!T\n"))
check("pair-exists", pair.replace(b"C!mk_pair\n", b"C!mk_Pair\n"))
assert middle.count(b"X!\nt!\n") == 2
for i in [middle.index(b"X!\n"), middle.rindex(b"X!\n")]:
    before, after = middle[:i], middle[i + 6:]
    for n in range(7):
        check("excluded-middle", middle[:i + n])
    for bad in [b"X!\n", b"X!\nt@\n", b"X!\nt!!\n", b"X!\nt!x\n",
                b"X!\n/!FAKE\nt!\n", b"X@\nt@\n", b"X\nt!\n", b"X!!\nt!\n",
                b"R!\nX!\nt!\n", b"X!\nX!\nt!\n", b"X!\nt!\nt!\n"]:
        check("excluded-middle", before + bad + after)
# Names have no authority over the policy or the requested statement.
check("excluded-middle", middle.replace(b"/!ETA_AX", b"/!NOT_AN_AXIOM"), True)
check("excluded-middle", middle.replace(b"/!SELECT_AX", b"/!ETA_AX"))
# Rebuild the exact final term at the latest slot and replace its last
# inference with a demand to trust the goal. The C trace checker allows
# general X statements here. Only the P version should pass this policy.
end = b"P!@\nt@\n/!EXCLUDED_MIDDLE\n"
assert middle.endswith(end)
prefix = middle[:-len(end)] + b"e0 E7&\n"
check("excluded-middle", prefix + b"P!@\nt!\n", True)
forged = prefix + b"X!\nt!\n"
subprocess.run(["build/holtrace-20261122/holtrace-verify"], input=forged,
               capture_output=True, check=True, timeout=10)
check("excluded-middle", forged)
print("PASS: eta and choice, classical goals, malformed pairs and unauthorized goal as axiom")
