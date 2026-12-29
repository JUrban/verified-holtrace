#!/usr/bin/env python3
"""Check the automatic streaming search boundary with disposable executables."""
import fcntl
import hashlib
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
loader = root/"build/holtrace-goals"
search = root/"build/holtrace-goals-search"
coin = [root/"tests/requests-coin-goals.50", root/"tests/requests-coin-proof.50"]
if not __debug__:
    raise RuntimeError("Python assertions must be enabled")


def symbols(binary):
    return {line.split()[-1] for line in subprocess.check_output(["nm", binary], text=True).splitlines() if line.strip()}


main, child = symbols(loader), symbols(search)
assert "ht_echo_propose" in child and "ht_echo_propose" not in main
for label in ("ht_deck_start", "ht_sheet_start", "rq_check", "ht_class_data"):
    assert label in main and label not in child
assert b"libstdc++" not in subprocess.check_output(["readelf", "-d", loader])
print("search and checker linked separately")

with tempfile.TemporaryDirectory(dir=root/"build") as directory:
    d = Path(directory)
    helper = d/search.name
    exe = d/"check"
    link = d/"link"
    shutil.copy2(loader, exe)
    link.symlink_to(exe)
    proposal = d/"saved"
    flag = d/"observed"

    def run(label, *args, status=0, count=2, diagnostic=b"", inherit=()):
        with subprocess.Popen([link, *args], cwd=root, pass_fds=inherit,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
            out, err = p.communicate(timeout=30)
        expected = b"" if status else f"accepted {count} requests\n".encode()
        assert (p.returncode, out) == (status, expected) and diagnostic in err, (label, p.returncode, out, err)
        print(label, "exit", status)
        return p.pid

    if sys.argv[1:] == ["--filter"]:
        # This stand-in replaces only the C++ entry point. The loader,
        # search startup, file mappings and filter are the release objects.
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        shutil.copy2(root/"build/test-goals-filter", helper)
        probe = d/"operation"
        probe.write_bytes(b"a")
        run("filtered heap allocation and pipe writes", "--stream", probe, coin[1],
            status=100, diagnostic=b"hint search: pipe output")
        for op, label in [(b"p", "getpid"), (b"o", "open"), (b"w", "write to fd 3"),
                          (b"m", "shared mmap"), (b"r", "read-only mmap")]:
            probe.write_bytes(op)
            run("filter stopped "+label, "--stream", probe, coin[1], status=111,
                diagnostic=f"hint search stopped by signal {int(signal.SIGSYS)}".encode())
        helper.unlink()

    def install(body):
        helper.write_text(f"#!{sys.executable}\nimport os, sys\n"+body+"\n")
        helper.chmod(0o700)

    # The original inputs and child process are observed by a shim that
    # then execs the real search. An unrelated inherited file must be closed.
    with open(__file__, "rb") as stream:
        sentinel = fcntl.fcntl(stream, fcntl.F_DUPFD, 32)
    try:
        install(f"""
import fcntl, stat
for fd, path in [(0, {str(coin[0])!r}), (3, {str(coin[1])!r})]:
    assert os.path.samestat(os.fstat(fd), os.stat(path))
    assert fcntl.fcntl(fd, fcntl.F_GETFL) & os.O_ACCMODE == os.O_RDONLY
assert stat.S_ISFIFO(os.fstat(1).st_mode)
assert os.path.samestat(os.fstat(1), os.fstat(2))
assert not os.path.exists('/proc/self/fd/{sentinel}')
assert len(sys.argv) == 1
with open({str(flag)!r}, 'w') as f:
    print(os.getpid(), os.getppid(), file=f)
os.execl({str(search)!r}, {str(search)!r})
""")
        pid = run("search through symlink, same read-only files, private pipe",
                  "--save-hints", proposal, *coin, inherit=(sentinel,))
    finally:
        os.close(sentinel)
    worker, parent = map(int, flag.read_text().split())
    assert parent == pid and worker != pid
    # The earlier in-process v2 build generated exactly these bytes.
    digest = hashlib.sha256(proposal.read_bytes()).hexdigest()
    assert digest == "b4f805918b8935b1a98fb9efdc71a2bd0a9f7b23f774c12565251b9129778474", digest
    print("coin HTECHO01 matches v2", digest)
    helper.unlink()
    run("general without helper", "--general", *coin)
    run("saved hints without helper", "--hints", proposal, *coin)
    run("forced stream without helper", "--stream", *coin, status=111, diagnostic=search.name.encode())

    # Automatic routing must also use the companion next to the executable.
    goals, proof = d/"header.50", d/"large.50"
    goals.write_bytes(b"HOLTrace 1\n")
    proof.write_bytes((root/"tests/stream-proof.50").read_bytes()+b"b0bool\n"*20000)
    run("automatic without helper", goals, proof, status=111)
    shutil.copy2(search, helper)
    run("automatic with helper", goals, proof, count=0)

    send = f"sys.stdout.buffer.write(open({str(proposal)!r}, 'rb').read())\nsys.stdout.flush()"
    install(send)
    run("proposal replayed by parent", "--stream", *coin)
    damaged = d/"incomplete.50"
    damaged.write_bytes(coin[1].read_bytes()+b"R!\n")
    run("good proposal, incomplete proof", "--stream", coin[0], damaged, status=100)
    for reason, line, code in [
        ("nonzero child after valid output", "sys.exit(100)", 100),
        ("child setup failure after valid output", "sys.exit(111)", 111),
        ("child signal after valid output", "os.kill(os.getpid(), 15)", 111),
    ]:
        install(send+"\n"+line)
        target = d/"not-created"
        run(reason, "--save-hints", target, *coin, status=code)
        assert not target.exists()
    for reason, reply in [
        ("empty reply", "b''"),
        ("truncated proposal", f"open({str(proposal)!r}, 'rb').read()[:-1]"),
        ("text on both channels", "b'accepted 2 requests\\n'"),
        ("long invalid reply", "b'x'*(2**20)"),
    ]:
        install(f"sys.stdout.buffer.write({reply})" + ("\nprint('accepted', file=sys.stderr)" if "text" in reason else ""))
        run(reason, "--stream", *coin, status=100, diagnostic=b"no usable comparison hints")
