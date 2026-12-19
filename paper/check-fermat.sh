#!/usr/bin/env bash
(
set -eu
rev=a636f236b123dbb12b2444fcba726f950b029131
url=https://github.com/JUrban/verified-holtrace
git clone -q "$url.git" verified-holtrace
cd verified-holtrace
git checkout -q --detach "$rev"
make checker
objcopy -O binary -j .ht_start build/verified-holtrace build/image
cd build
image=a34525426b61c8e6d311fba8c787ca9b26275486c8f5d06e0f3669c84706b90f
echo "$image *image" | sha256sum -c -
file=fermat-sparse.50
curl -fL --retry 3 -o "$file.zst" \
  "$url/releases/download/fermat-sparse-v1/$file.zst"
zst=0855db88317c7b866f121e678625fe30aeecb068cf89a2a91ca0bc1a4fbd576b
raw=edd76851f0e83fb99f1ed6760b74310fd32272a9cd6bed0a85b91611e5c12dac
echo "$zst *$file.zst" | sha256sum -c -
zstd -d "$file.zst"
echo "$raw *$file" | sha256sum -c -
time ./verified-holtrace --huge-pages fermat "$file"
)
