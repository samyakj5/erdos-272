"""Independent arithmetic and input checks for the certificate on 21 points."""
from gzip import open as open_gzip
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("enable assertions")

base = Path(__file__).resolve().parent
proof = base / 'certified21'


def mask(points):
    return sum(1 << j for j in points)


def mirror(x):
    return int(f'{x:021b}'[::-1], 2)


def witness():
    family = {frozenset([0, *xs]) for h in range(3)
              for xs in combinations([i for i in range(-10, 11) if i], h)}
    for d in range(1, 6):
        for sign in (-1, 1):
            family.remove(frozenset([0, sign*d, -2*sign*d]))
        window = frozenset(i*d for i in range(-2, 3))
        family.update((window, window - {-2*d}, window - {2*d}))
    assert len(family) == 216
    count = 0
    for s, t in combinations(family, 2):
        y = s & t
        assert y
        if len(y) > 1:
            step, extra = divmod(max(y)-min(y), len(y)-1)
            assert not extra and set(range(min(y), max(y)+1, step)) == y
        count += 1
    assert count == 23220
    print('PASS witness', len(family), 'intersections', count)


def masks_of_size(k):
    return {mask(t) for t in combinations(range(21), k)}


def read_json(path):
    return json.loads(path.read_text())


def orbit_check(summary):
    roots = read_json(proof / 'roots21.json')
    assert roots == read_json(proof / 'branch166/roots21.json')
    short = set.union(*(masks_of_size(k) for k in range(4)))
    for seq, space, count in ((roots, short, 792),
                              (read_json(proof / 'tail21.json'), masks_of_size(4), 3015)):
        reps = {min(x, mirror(x)) for x in seq}
        assert len(reps) == len(seq) == count
        assert reps == {min(x, mirror(x)) for x in space}
    assert set(roots[:122] + list(map(mirror, roots[:122]))) == {
        x for x in short if x.bit_count() < 3}
    x = mask((0, 10, 17))
    assert roots[166] == x == 132097
    excluded = set(roots[:166]) | set(map(mirror, roots[:166]))
    # A nonempty proper intersection with the prescribed crooked triple is regular.
    good = {y for y in short if 0 < (y & x) < x}
    large = 6*(1 << 18) - len(good)
    expected = {c: large + sum(bool(y & (1 << c)) for y in good - excluded)
                for c in (0, 10, 17)}
    assert len(summary['centers']) == 3
    actual = {}
    for file, c, lo, hi, length, nodes, classes in summary['centers']:
        assert file in ('b10.gz', 'a0.gz', 'b17.gz') and (lo, hi) == ('0', '17')
        assert (proof / 'branch166' / file).is_file()
        actual[int(c)] = int(length)
    assert actual == expected and (int(nodes), int(classes)) == (340, 119114)
    print('PASS orbit counts 792 3015 and common-point candidate counts', actual)


def empty_case(summary):
    amounts = [3**3 - 3, 2*18**2 - 2, 18**3 - 18, 18**3 - 18]
    total = comb(3, 2)*comb(18, 2) + 18
    total += sum(comb(3, i)*comb(18, 3-i)*q for i, q in enumerate(amounts))
    assert summary['empty'] == [132097, total, 97847, 0] and total == 636345
    values = {gcd(b-a, c-a) for a, b, c in combinations(range(21), 3)}
    assert values == set(range(1, 11))
    for g in values:
        divs = [i for i in range(1, g+1) if g % i == 0]
        width = max(len(s) for k in range(1, len(divs)+1) for s in combinations(divs, k)
                    if all(v % u for u, v in combinations(s, 2)))
        assert width == (2 if g in (6, 10) else 1)
    print('PASS configurations', total, 'and divisor widths')


def inventory(summary, hash_files):
    jobs = {}
    for line in (proof / 'jobs21.txt').read_text().splitlines():
        j, name = line.split()
        assert j not in jobs and name.startswith('evidence/') and '..' not in Path(name).parts
        jobs[j] = name
    reference = read_json(proof / 'map21.json')
    keys = {str(j) for j in range(-34, 792) if j != 166}
    assert set(jobs) == keys == set(reference) == set(summary['main'])
    assert len(set(jobs.values())) == 825
    nodes = classes = size = 0
    for j, name in jobs.items():
        v, c, length, digest, file = summary['main'][j]
        assert [name, digest] == reference[j] and name == file
        assert (proof / name).is_file() and v >= 0 and c > 0 and length > 0
        nodes += v
        classes += c
        size += length
        if hash_files:
            opener = open_gzip if file.endswith('.gz') else open
            state = sha256()
            total = 0
            with opener(proof / name, 'rb') as source:
                while block := source.read(1 << 20):
                    state.update(block)
                    total += len(block)
            assert total == length and state.hexdigest() == digest
    assert (nodes, classes, size) == (386629, 94147979, 2395185679)
    assert len(summary['batches']) == 3016 and set(summary['batches']) == set(range(-34, 0))
    print('PASS recorded jobs', len(jobs), 'tails 3016, main nodes', nodes, 'classes', classes)
    if hash_files:
        print('PASS uncompressed evidence hashes', size, 'bytes')
    print('The Go proof checks require a separate replay.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hash-evidence', action='store_true')
    options = parser.parse_args()
    data = read_json(base / 'board21.json')
    witness()
    orbit_check(data)
    empty_case(data)
    inventory(data, options.hash_evidence)
