"""Compare identical, uncompressed input bytes. Keep the synthetic class separate."""
from pathlib import Path
import os
import subprocess
import sys

path = Path('build/chain.50')
v = b'V!!\nt%\n'
path.write_bytes(Path('tests/derive.50').read_bytes().replace(v, v * 1000000))
for tag, exe in [('native', 'build/holtrace-20261122/holtrace-verify'),
                 ('slice', 'build/slice')]:
    with open(f'build/{tag}.json', 'w') as stream:
        subprocess.run([sys.executable, 'benchmark/run.py', exe, 'tests/derive.50', path],
                       env={'CPU': '18', **os.environ}, check=True, stdout=stream)
