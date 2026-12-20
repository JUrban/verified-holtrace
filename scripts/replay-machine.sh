#!/bin/bash
# Replay the same pruned file with the same independent task throughout.
set -euo pipefail
cd "$(dirname "$0")/.."
ulimit -s 262144
export LC_ALL=C
export CPU=${CPU:-18}
unset HOLTRACE_SAVE
checker=build/verified-holtrace
case "$1" in
    machine|machine-deep)
        dir=build/self
        prefix=$dir/machine
        elf=$dir/check-machine
        theorem=HT_START_TASK_MACHINE
        proof=$dir/machine-pruned.50
        checker=build/checker-deep
        flags=(--deep)
        ;;
    pinned-frame)
        dir=build/self/test-framer
        prefix=$dir/task
        elf=$dir/std/check-machine
        theorem=HT_FRAME_SUBROUTINE
        proof=$dir/pinned.50
        flags=(--framer)
        ;;
    *) exit 2 ;;
esac
case "$2" in
    check)
        make build/depth build/measure
        options=()
        if [[ $1 != pinned-frame ]]; then
            options=(--deep)
        fi
        make link-machine-task MACHINE_DIR="$(dirname "$elf")" MACHINE_TASK="$prefix.task" MACHINE_CHECKER="$checker"
        python3 benchmark/machine_proof.py "${flags[@]}" >"$dir/check.json"
        taskset -c "$CPU" python3 tests/entry.py --compact --startup "${options[@]}" --target machine \
            --machine-task "$prefix.task" "$elf" "$proof" | tee "$dir/entry.log"
        grep -q '^ENTRY_CHECKED ' "$dir/entry.log"
        taskset -c "$CPU" python3 tests/machine_task.py "$dir/check.json" "$prefix" | tee "$dir/control.log"
        ;;
    hol|shared)
        replay=build/self/replay
        flags=()
        if [[ $2 = shared ]]; then
            replay+=-compare
            flags=(--compare)
        fi
        make "$replay"
        taskset -c "$CPU" /usr/bin/time -v -o "$dir/$2.time" \
            "$replay" "$proof" "$theorem" "$prefix.goal" >"$dir/$2.log" 2>&1
        python3 benchmark/machine_hol.py "${flags[@]}" "$dir/check.json" \
            "$prefix" "$dir/$2" "$CPU" | tee "$dir/$2.json"
        if [[ $2 = shared && $1 = pinned-frame ]]; then
            head -20 "$proof" | sed '20s/^t!$/t@/' >"$dir/wrong.50"
            if taskset -c "$CPU" "$replay" "$dir/wrong.50" "$theorem" "$prefix.goal" >"$dir/wrong.log" 2>&1; then
                exit 1
            fi
            grep -q 'File "shared.ml", line 413, .*Assertion failed' "$dir/wrong.log"
        fi
        ;;
    candle)
        python3 benchmark/candle/probe.py "$1" | tee "$dir/candle.json"
        python3 benchmark/candle/check_machine.py "build/candle-$1.log" "$prefix" | tee "$dir/update-check.json"
        ;;
    *) exit 2 ;;
esac
