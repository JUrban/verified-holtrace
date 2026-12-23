"""Prune a HOL Light coin export to the two answers and their streaming pins."""
from pathlib import Path
import subprocess
import argparse
import tempfile

# The exporter used by tests/coin-proof.ml always puts the definition
# operand in the newest slot. Keep exactly these nine C claims and
# the following D claim for htcoin, alongside the named answers.

basis = {b'C!'+s+b'\n' for s in (b'T', b'/\\', b'==>', b'!', b'?', b'F', b'~', b'ONE_ONE', b'ONTO')}


def main(source, target):
    retain = coin = False
    names = []
    with tempfile.TemporaryFile() as f, open(source, 'rb') as src:
        for line in src:
            f.write(line)
            if line.startswith(b'A'):
                coin = b']htcoin]' in line
            if line in basis or (coin and line == b'D!\n'):
                retain = True
            if line.startswith(b't'):
                if retain:
                    label = 'HT_PIN_'+str(len(names))
                    names.append(label)
                    f.write(('/!'+label+'\n').encode())
                retain = False
        if len(names)!=10:
            raise ValueError(f'expected nine definitions and the htcoin equation, found {len(names)}')
        f.seek(0)
        data = subprocess.check_output(['build/holtrace-20261122/holtrace-prune',
                                       'COIN_EVAL','COIN_INJECTIVE',*names], stdin=f)
        with target.open('xb') as out:
            out.writelines(line for line in data.splitlines(keepends=True)
                           if not line.startswith(b'/!HT_PIN_'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("target", type=Path)
    args = parser.parse_args()
    main(args.source, args.target)
