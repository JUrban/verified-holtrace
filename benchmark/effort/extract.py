"""Private cross-check for the historical session, never needed to run the checker.

Read only the specified Codex JSONL prefix. Output a fixed list of counters.
Do not publish the source file, which includes conversation and tool contents.
"""
from collections import Counter
from datetime import datetime
import json
from math import ceil
from pathlib import Path
from statistics import median
import sys

from audit import MILESTONES, START, STOP, FIELDS, boundaries


def extract(path):
    ends = boundaries()
    windows = {key: Counter() for key in MILESTONES}
    hours = [Counter() for _ in range(ceil((STOP - START).total_seconds() / 3600))]
    seen = set()
    commands = set()
    inputs, outputs = [], []
    total, compact, per_turn = Counter(), Counter(), Counter()
    ordinary = None
    opened = None
    previous = None
    turns = active_ms = 0

    with path.open('rb') as stream:
        for line in stream:
            row = json.loads(line)
            stamp = datetime.fromisoformat(row['timestamp'])
            kind, body = row['type'], row['payload']
            if stamp > STOP:
                break
            if stamp < START:
                continue
            window = windows[next(key for key, end in ends.items() if stamp < end)]
            if kind == 'turn_context':
                assert (body['model'], body['effort']) == ('gpt-6.3-astra', 'xhigh')
            elif kind == 'token_usage_record':
                assert opened is not None and body['turn_id'] == opened[0]
                assert body['model'] == 'gpt-6.3-astra'
                identity = body['response_id']
                assert identity and identity not in seen
                seen.add(identity)
                u = body['usage']
                assert all(isinstance(u[k], int) and u[k] >= 0 for k in FIELDS)
                assert u['input_tokens'] + u['output_tokens'] == u['total_tokens']
                assert u['cached_input_tokens'] <= u['input_tokens']
                assert u['cache_write_input_tokens'] == 0
                inputs.append(u['input_tokens'])
                outputs.append(u['output_tokens'])
                previous = {k: u[k] for k in FIELDS}
                total.update(previous)
                per_turn.update(previous)
                assert all(body['turn_token_usage'][k] == per_turn[k] for k in FIELDS)
                assert all(body['thread_token_usage'][k] == total[k] for k in FIELDS)
                window.update(previous)
                hours[int((stamp - START).total_seconds() // 3600)].update(previous)
                window['responses'] += 1
                continue
            elif kind == 'compacted':
                # Each summary immediately follows a metered response.
                assert previous is not None
                compact.update(previous)
                window['compactions'] += 1
            elif kind == 'event_msg':
                event = body['type']
                if event == 'token_count' and body.get('info'):
                    usage = body['info']['total_token_usage']
                    ordinary = {k: usage[k] for k in FIELDS}
                elif event == 'task_started':
                    assert opened is None and (turns or stamp == START)
                    opened = body['turn_id'], stamp
                    per_turn.clear()
                elif event == 'task_complete':
                    assert opened and opened[0] == body['turn_id']
                    # Split an open task at commit times. The recorded duration
                    # can differ by milliseconds from the two event timestamps.
                    begin = opened[1]
                    for key, end in ends.items():
                        if begin < min(stamp, end):
                            windows[key]['open_ms'] += round((min(stamp, end) - begin).total_seconds() * 1000)
                            begin = end
                    turns += 1
                    active_ms += body['duration_ms']
                    opened = None
                    if stamp == STOP:
                        break
                elif event == 'item_completed':
                    item = body['item']
                    if item['type'] == 'CommandExecution':
                        assert item['id'] not in commands
                        commands.add(item['id'])
                        window['command_events'] += 1
                        window['nonzero_exits'] += int(item['exit_code'] != 0)
                    elif item['type'] == 'UserMessage':
                        window['user_events'] += 1
            previous = None

    assert stamp == STOP and opened is None and turns == 11
    assert total == Counter(ordinary) + compact
    assert abs(sum(w['open_ms'] for w in windows.values()) - active_ms) < 100
    return dict(task_intervals=turns, duration_ms=active_ms,
                median_input=int(median(inputs)), max_input=max(inputs),
                median_output=int(median(outputs)), max_output=max(outputs),
                thread_token_usage={k: total[k] for k in FIELDS}, token_count=ordinary,
                compaction_usage=dict(compact), windows=windows,
                hourly={field: [h[field] for h in hours] for field in FIELDS[:-1]})


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Use python3 extract.py PRIVATE_JSONL with checks enabled")
    session = extract(Path(sys.argv[1]))
    print(json.dumps(session, indent=2))
