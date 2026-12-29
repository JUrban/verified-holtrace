#!/bin/bash
# Optional proof-development tool. The ordinary proof gates do not use DMTCP.
set -euo pipefail
cd "$(dirname "$0")/../build"
pin=f8009ce7b4ad211311ca2f72a929b975e4aa1155
if [[ ! -d dmtcp/.git ]]; then
    git init -q dmtcp
    git -C dmtcp fetch --depth 1 https://github.com/dmtcp/dmtcp "$pin"
    git -C dmtcp checkout -q --detach FETCH_HEAD
fi
test "$(git -C dmtcp rev-parse HEAD)" = "$pin"
git -C dmtcp diff --exit-code HEAD
prefix=$PWD/dmtcp-local
cd dmtcp
./configure --prefix="$prefix"
make -j4
make install
"$prefix/bin/dmtcp_launch" --version
