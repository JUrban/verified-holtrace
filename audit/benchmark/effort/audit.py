"""Audit the public aggregates with Python 3.11+ and the local Git history."""
from collections import Counter
from datetime import datetime, timedelta, timezone
from decimal import Decimal as D
from io import BytesIO
import json
from pathlib import Path
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
START = datetime.fromisoformat('2026-12-17T15:57:46.949Z')
STOP = datetime.fromisoformat('2026-12-20T07:51:45.181Z')
REV = 'c51d02a5ff7450970011f755d38aeca809b6ab46'
MILESTONES = {
    'e622a00': 'Ten rules through return, fixed goal',
    '1c0e731': 'Five full Fermat runs with 26 declarations',
    '204b2b3': 'Clean replay of the typed Fermat theorem',
    'be2ba02': 'Generic call including startup, clean replay',
    '5dc214a': 'Combined checker promoted',
    'd16acd1': 'Reproducible 52.6M-claim certificate',
    '32b5e39': 'Download, paired timings and technical report',
    'b09e488': 'Both complete machine proofs published',
    REV[:7]: 'Follow-up checks, small-machine fix and paper update',
}
FIELDS = ('input_tokens', 'cached_input_tokens', 'output_tokens', 'total_tokens')


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def boundaries():
    # Commit timestamps have whole-second resolution. Include that second.
    ends = {}
    for key in MILESTONES:
        stamp = int(git('show', '-s', '--format=%ct', key))
        ends[key] = datetime.fromtimestamp(stamp + 1, timezone.utc)
    assert START < min(ends.values()) and max(ends.values()) < STOP
    assert list(ends.values()) == sorted(ends.values())
    ends[REV[:7]] = STOP + timedelta(milliseconds=1)
    return ends


def buckets(row):
    cached = row['cached_input_tokens']
    assert 0 <= cached <= row['input_tokens']
    assert row['total_tokens'] == row['input_tokens'] + row['output_tokens']
    return row['input_tokens'] - cached, cached, row['output_tokens']


RATES = ('8', '0.40', '40')  # Standard USD per million, 2026-12-20


def price(row, rates=RATES):
    return sum(count * D(rate) for count, rate in zip(buckets(row), rates, strict=True)) / 1_000_000


def charges(total):
    names = ('Uncached input', 'Cached input', 'Output')
    for name, count, rate in zip(names, buckets(total), RATES, strict=True):
        cost = D(rate) * count / 1_000_000
        yield f'| {name} | {count:,} | {rate} | {cost:,.2f} |'
    yield f"| **Total** | **{total['total_tokens']:,}** | | **{price(total):,.2f}** |"


def resources():
    host = json.loads((HERE / 'host.json').read_text())
    server = host['command_server']
    user, system = (server[k] / server['clk_tck'] / 3600 for k in ('child_user_ticks', 'child_system_ticks'))
    ck = host['checkpoints']
    yield f'| CPU hours of finished child processes | {user + system:.2f} ({user:.2f} user, {system:.2f} system) |'
    yield f"| Allocated space under `build/` | {host['build_directory']['du_bytes']/2**30:.2f} GiB |"
    yield f"| DMTCP images with manifests | {ck['manifests_with_image']:,} ({ck['apparent_bytes']/2**30:.2f} GiB of files) |"


def sources():
    archive = git('archive', REV, 'proof', 'src', 'scripts', 'tests', 'benchmark')
    files, lines = Counter(), Counter()
    suffixes = {'.ml', '.S', '.h', '.c', '.cpp', '.hpp', '.py', '.sh', '.inc'}
    with tarfile.open(fileobj=BytesIO(archive)) as tar:
        for item in tar:
            path = Path(item.name)
            if item.isfile() and path.suffix in suffixes:
                group = path.parts[0]
                files[group] += 1
                lines[group] += tar.extractfile(item).read().count(b'\n')
    for group in ('proof', 'src', 'scripts', 'tests', 'benchmark'):
        yield f'| `{group}/` | {files[group]:,} | {lines[group]:,} |'


def timeline(data):
    ends = boundaries()
    windows = data['windows']
    assert list(ends) == list(windows)
    commits, merges = Counter(), 0
    history = git('log', '--format=%ct %H %P', REV).decode().splitlines()
    for entry in history:
        stamp, sha, *parents = entry.split()
        time = datetime.fromtimestamp(int(stamp), timezone.utc)
        assert START.replace(microsecond=0) <= time < STOP
        commits[next(k for k, end in ends.items() if time < end)] += 1
        merges += int(len(parents) > 1)
    assert all(any(line.split()[1].startswith(key) for line in history) for key in ends)
    assert len(history) == 944 and merges == 20
    total = sum((Counter(w) for w in windows.values()), Counter())
    assert abs(total['open_ms'] - data['duration_ms']) < 100
    assert total['compactions'] == 76 and total['responses'] == 16660
    assert data['max_input'] <= 272000
    assert data['task_intervals'] == 11 and total['user_events'] == 47
    assert total['command_events'] == 32017 and total['nonzero_exits'] == 373
    for field in FIELDS[:-1]:
        assert sum(data['hourly'][field]) == total[field]
    for field in FIELDS:
        assert total[field] == data['thread_token_usage'][field]
        assert total[field] == data['token_count'][field] + data['compaction_usage'][field]
    assert price(total) == price(data['token_count']) + price(data['compaction_usage'])
    for key, row in [*windows.items(), ('total', total)]:
        if key == 'total':
            label, n = '**Whole session**', len(history)
        else:
            link = 'https://github.com/JUrban/verified-holtrace/commit/' + key
            label, n = f'[{MILESTONES[key]}]({link})', commits[key]
        yield (f"| {label} | {row['open_ms']/3_600_000:.2f} | {n} | {row['responses']:,} | "
               f"{row['output_tokens']:,} | {price(row):,.2f} |")


def main():
    data = json.loads((HERE / 'session.json').read_text())
    total = sum((Counter(w) for w in data['windows'].values()), Counter())
    lines = [*charges(total), *timeline(data), *resources(), *sources()]
    for line in lines:
        print(line)
    print('Totals', dict(total))
    print('Non-merge commits touching proof/', git('rev-list', '--count', '--no-merges', REV, '--', 'proof').decode().strip())
    print('Uncached, cached, output', buckets(total))
    print('Standard USD', price(total), 'Standard credits', price(total, ('200', '10', '1000')))
    print('Without context summaries, USD', price(data['token_count']))
    print('Elapsed', STOP - START, 'Open tasks', timedelta(milliseconds=data['duration_ms']))
    if '--check' in sys.argv:
        doc = (ROOT / 'EFFORT.md').read_text().splitlines()
        for line in lines:
            assert doc.count(line) == 1, line


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so the consistency checks are active")
    main()
