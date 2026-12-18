"""Count set sizes and upper bounds on pairwise comparisons in decoded claims."""
from array import array
import json
from pathlib import Path
import sys


def widths(path):
    data = array('I')
    assert sys.byteorder == "little" and data.itemsize == 4 and path.stat().st_size % 4 == 0
    with path.open("rb") as stream:
        data.fromfile(stream, path.stat().st_size//4)
    seen = array('I')
    buckets = [0]*6
    comparisons = binary = p = 0
    while data[p] != 0:
        op, left, right, _, n = data[p:p+5]
        if chr(op) in "EPVZ":
            a, b = seen[left], seen[right]
            binary += 1
            buckets[min(5, n)] += 1
            # One scan in each direction and pairwise distinctness of the claim.
            comparisons += 2*(a+b)*n + n*(n-1)//2
        seen.append(n)
        p += 5+n
    assert data[p+2] == len(seen) and p+3+2*data[p+1] == len(data)
    return dict(input=path.stem, claims=len(seen), max_hypotheses=max(seen),
                binary=binary, binary_widths_0_1_2_3_4_5plus=buckets,
                comparison_bound=comparisons)


if __name__ == "__main__":
    print(json.dumps([widths(Path(arg)) for arg in sys.argv[1:]], indent=2))
