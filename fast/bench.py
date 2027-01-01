#!/usr/bin/env python3
"""Alternating single-core wall times of whole processes (file in page cache).

usage: bench.py [-n RUNS] [-c CPU] [-o OUT.json] NAME=COMMAND ...

Each command is run with 'taskset -c CPU'. Medians over RUNS rounds; within a
round the programs alternate. Wall time covers fork, exec, the check and exit.
"""
import argparse, json, os, platform, resource, shlex, statistics, subprocess, sys, time

def run(cmd, cpu):
    out = open("/tmp/bench.%d.out" % os.getpid(), "w+b")
    t = time.perf_counter()
    pid = os.fork()
    if pid == 0:
        os.sched_setaffinity(0, {cpu})
        os.dup2(out.fileno(), 1); os.dup2(out.fileno(), 2)
        os.execvp(cmd[0], cmd)
    _, status, ru = os.wait4(pid, 0)
    t = time.perf_counter() - t
    out.seek(0); text = out.read().decode(errors="replace"); out.close(); os.unlink(out.name)
    return dict(wall=t, user=ru.ru_utime, sys=ru.ru_stime, rss_kib=ru.ru_maxrss,
                status=os.waitstatus_to_exitcode(status), tail=text.strip()[-160:])

def main():
    p = argparse.ArgumentParser()
    p.add_argument("-n", type=int, default=5); p.add_argument("-c", type=int, default=40)
    p.add_argument("-o"); p.add_argument("cmds", nargs="+")
    a = p.parse_args()
    cmds = [(c.split("=", 1)[0], shlex.split(c.split("=", 1)[1])) for c in a.cmds]
    res = {n: [] for n, _ in cmds}
    for i in range(a.n):
        for n, c in (cmds if i % 2 == 0 else cmds[::-1]):
            res[n].append(run(c, a.c))
    rep = dict(date=time.strftime("%FT%TZ", time.gmtime()), cpu=a.c, load=os.getloadavg(),
               kernel=platform.release(), commands={n: c for n, c in cmds}, runs=res)
    for n, r in res.items():
        w = [x["wall"] for x in r]
        print("%-22s wall median %.3f  [%.3f-%.3f]  user %.3f sys %.3f  rss %.2f GB  exit %s | %s" % (
            n, statistics.median(w), min(w), max(w), statistics.median(x["user"] for x in r),
            statistics.median(x["sys"] for x in r), max(x["rss_kib"] for x in r) / 1e6,
            {x["status"] for x in r}, r[-1]["tail"].splitlines()[-1] if r[-1]["tail"] else ""))
    if a.o: json.dump(rep, open(a.o, "w"), indent=1)
main()
