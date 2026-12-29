#!/bin/bash
# Check published proofs on x86-64 Linux. No HOL Light installation needed.
set -euo pipefail
cd "$(dirname "$0")/.."
base=https://github.com/JUrban/verified-holtrace/releases/download/self-check-v1
check() (
    set -euo pipefail
    case "$1" in
        release) dir=build/self; asset=machine-pruned.50 ;;
        deep) dir=build/self-deep; asset=machine-deep-pruned.50 ;;
        *) exit 2 ;;
    esac
    scripts/self-task.sh "$1"
    verify() {
        local expected
        expected=$(awk -v file="$1" '$2 == file { print $1 }' benchmark/self/SHA256SUMS)
        [[ $expected =~ ^[0-9a-f]{64}$ ]]
        echo "$expected  $2" | sha256sum -c -
    }
    tmp=$(mktemp -d "$dir/.download-XXXXXXXX")
    trap 'rm -rf "$tmp"' EXIT
    proof=$dir/machine-pruned.50
    if [[ -e $proof ]]; then
        verify "$asset" "$proof"
    else
        if [[ ! -e $proof.zst ]]; then
            curl --proto '=https' --proto-redir '=https' --retry 3 -fL "$base/$asset.zst" -o "$tmp/$asset.zst"
            verify "$asset.zst" "$tmp/$asset.zst"
            mv "$tmp/$asset.zst" "$proof.zst"
        else
            verify "$asset.zst" "$proof.zst"
        fi
        zstd -dc "$proof.zst" >"$tmp/$asset"
        verify "$asset" "$tmp/$asset"
        mv "$tmp/$asset" "$proof"
    fi
    make -s link-machine-task MACHINE_DIR="$dir" MACHINE_TASK="$dir/machine.task" MACHINE_CHECKER=build/checker-deep
    echo "f07f130415120878937e38c1dde33c5f4f29f7956b6c633ca33ad3d466775b99  $dir/check-machine.image" | sha256sum -c -
    echo "Checking HT_START_TASK_MACHINE for the $1 image"
    verdict=$("$dir/check-machine" machine "$proof")
    echo "$verdict"
    [[ $verdict = "accepted machine statement with 1814 declaration checks" ]]
)
make -s deep-checker
for variant in "$@"; do check "$variant"; done
