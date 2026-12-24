#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build
cd build
checkout() {
    local dir=$1 repo=$2 pin=$3
    if [[ ! -d $dir/.git ]]; then
        git init -q "$dir"
        git -C "$dir" remote add origin "https://github.com/$repo"
        git -C "$dir" fetch --depth=1 origin "$pin"
        git -C "$dir" checkout -q --detach FETCH_HEAD
    fi
    test "$(git -C "$dir" rev-parse HEAD)" = "$pin"
    git -C "$dir" diff --exit-code HEAD
}
fetch() {
    if [[ ! -f $1 ]]; then
        curl --retry 3 -fsSL "https://holtrace.cr.yp.to/$1" -o "$1.tmp"
        mv "$1.tmp" "$1"
    fi
    echo "$2  $1" | sha256sum -c -
}

set -- "${1:-all}"
case ${1:-all} in
  all|reference)
    fetch holtrace-20261122.tar.gz 7e6cf89f7482cfebbd405d5e87fd26e14771872c17eb3707f87fdfa02ea8c878
    tar -xzf holtrace-20261122.tar.gz
    make -C holtrace-20261122 -B -j4 DSECCOMP= LIBSECCOMP= holtrace-verify holtrace-prune
    fetch prime.50.gz dbe3ba80bcdf5f76978b45762e78478f685187cbe6283e457c212c4d64d84226
    fetch hol_lib.50.zst 75add4792ada5385bd7b06e2495c070565fa3f6ce2b2e6bffe1a429429e33bc9
    fetch multi.50.zst 2aee18334d54bd0469304152d3dfd11c5d10b2f321bb4479eb5105307aa3470e
    zstd -dc multi.50.zst > multi.50
    gzip -dc prime.50.gz > prime.50
    zstd -dc hol_lib.50.zst > hol_lib.50
    sha256sum -c <<'HASH'
7d5960716543bdd12c7e2aaddbf97073527f657e8c5f9527a796b6dafc3a8710  multi.50
dc599c79208c6d90934680bfe99c1a973fcf9ab1c011af730e40251689c12631  prime.50
96c2a80e050b34d34357cb69d5010d521e0c1f8f58067c73ea46082cd733e93e  hol_lib.50
HASH
    holtrace-20261122/holtrace-prune ONE_OR_PRIME <prime.50 | cmp - prime.50
    ;;
  fermat|proof) ;;
  *) exit 2 ;;
esac
if [[ $1 == reference ]]; then exit; fi
if [[ $1 == fermat || $1 == all ]]; then
    checkout Fermat hol-light-family/Fermat 65219203458bc475f762099ebee7ca2dec060843
fi
checkout hol-light jrh13/hol-light 18bf208633d206f69a63d7691630ed5ade0626fb
checkout s2n-bignum awslabs/s2n-bignum 662afc22c16f59e8c75d58b126958dc07be496a3
checkout Zarith ocaml/Zarith 667d742948914aa1f80d5ad5abb98bc412335e51
mkdir -p local/zarith
(cd Zarith && ./configure && make -j4)
# Local findlib tree avoids writing to the system stublibs directory.
cp Zarith/{META,*.cmi,*.cma,*.cmx,*.cmxa,*.a,*.so} local/zarith/
export OCAMLPATH=$PWD/local CAML_LD_LIBRARY_PATH=$PWD/local/zarith
make -C hol-light
hol-light/ocaml-hol -version
