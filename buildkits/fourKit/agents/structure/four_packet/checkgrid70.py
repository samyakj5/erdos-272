"""Independent domain and stdout checks for the four-point audit.

Run from agents/structure/four_packet as
    python3 -IBu checkgrid70.py AUDIT_STDOUT
after a successful python3 -IBu edition3.py audit --out FRESH.
Use an unfiltered audit's stdout alone, captured in a newly created file.
This checks the transcript structure. It cannot authenticate an execution,
match price generators across machines or replace independent arithmetic.
"""
import argparse
import csv
import hashlib
import re
from functools import cache
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def records(packet):
    """Read the original index and the two sets of partner prices."""
    root = packet.parents[2]
    algebra = root/'independent/next279/fjord/algebra'
    copy = root/'independent/evo01'
    sha = {
        packet/'runs.tsv': '75a3fb04719527ff699da25614a66d23773eef726cd1d7325ed7c0209c7974b7',
        packet/'grid70audit.py': '81b672fbd48504e4356e0c73df71e8a8eb8af68771c1f2ebd14cc096fee59574',
        packet/'edition3.py': '007b74c02dacf09e8c07dfa21ba3ed53735c341ab683484cb4364e12833d8c1b',
        packet.parent/'tab4259.log': '683e08d98d65eac2af4eaa4811d72101542e6d51bb389113cbf095ab929853fa',
        algebra/'tab51.log': '11d7cddcfc8fcb2c5966b47af94abec7584f30dcb6495a37a0b59356beacced1',
        algebra/'multigrid70.py': '6b0624d50e518fe5522e7c2c2383ba4eccf5a36fc96c1a249764db3eaed7f6b9',
    }
    for source, expected in sha.items():
        require(hashlib.sha256(source.read_bytes()).hexdigest() == expected,
                f'Unexpected source {source.name}')
    for source in [packet.parent/'tab4259.log', *(
        algebra/name for name in (
            'tab51.log', 'multigrid70.py', 'multigrid64.py', 'jetpay61.py',
            'jetpay63.py', 'lattice58.py', 'toll.py', 'plus.py', 'fern70.py',
            'fern76.py'))]:
        require(source.read_bytes() == (copy/source.relative_to(root)).read_bytes(),
                f'Differing roots for {source.name}')
    prices = {}
    for source in (packet.parent/'tab4259.log', algebra/'tab51.log'):
        for line in source.read_text().splitlines():
            n, t, k, *p = map(int, line.split())
            require(len(p) == 11 and p[0] == 0 and (n,t,k) not in prices,
                    'Missing or duplicate partner price')
            prices[n,t,k] = p
    require(set(prices) == {(n,t,k) for n in range(42,70)
                            for t in (1,2) for k in range(4,11)}, 'Price domain')
    with (packet/'runs.tsv').open() as stream:
        index = list(csv.DictReader(stream, delimiter='\t'))
    require([int(row['id']) for row in index] == list(range(1,4205)), 'Index order')
    jobs = {int(row['id']):row for row in index
            if row['family'].startswith('fern') and int(row['family'][4:6]) >= 70}
    require(set(jobs) == set(range(2699,2852)), 'Grid job IDs')
    return prices, jobs


def eta(prices,n,t,k,m):
    if k == 3:
        return n-2
    f = prices[n,t,k]
    return min(f[i+1]-f[i]+i for i in range(m))


def domain(prices, jobs):
    """Include every possible call at the applicable branch and both cutoffs."""
    vectors = set()
    for row in jobs.values():
        cmd = row['command'].split()
        n,k,hj = map(int, cmd[-3:])
        h,j = divmod(hj,10)
        require(k == 4 and 5 <= h <= 10 and j in (1,2,3), 'Branch domain')
        modes = ((3,7),(4,6),(4,7)) if j == 1 else ((5,9),) if j == 2 else ((4,7),)
        for K,Y in modes:
            for u in (n-2, eta(prices,n,1,K,h)):
                for L in (h,4 if j == 1 else 5):
                    for t in (1,2):
                        vectors.add((n,L,h,t,u,eta(prices,n,t,h,3),h,Y))
    require(len(vectors) == 1380, 'Price vector domain')
    require({x[0] for x in vectors} == {*range(48,60),61}, 'Board domain')
    return sorted(vectors)


@cache
def omega(d):
    count = 0
    for prime in range(2,d+1):
        if d % prime == 0:
            count += 1
            while d % prime == 0:
                d //= prime
    return count


def extension(n,g,t):
    """For the full ideal b_0 = g-1-delta. Count all delta extra trials."""
    R = n-1-g
    delta = 0
    for d in range(2,g+1):
        if g % d:
            continue
        r = min(2*t, R//d)
        delta += (omega(d)-1)*r
        if t == 2 and (g//d) % 2 == 0:
            delta += r//2
    # m=g+1 has suffix price >=R and positive ordinary capacity when g>=2.
    require(not delta or (g >= 2 and delta-1 <= R), 'Extension feasibility')
    return delta


@cache
def length(n,t):
    return sum(extension(n,g,t) for g in range(1,n))


def checkpoints(vectors):
    expected = {}
    total = 0
    for i,(n,L,h,t,u,v,X,Y) in enumerate(vectors,1):
        total += length(n,1) + length(n,t)
        if i % 200 == 0 or i == len(vectors):
            expected[i] = total
    require(expected.get(1380) == 171344, 'Extension row count')
    return expected


def validate_grid(lines, expected):
    require(len(lines) == len(expected), 'Expected one complete grid transcript')
    low = 10**10
    for line,(i,count) in zip(lines,expected.items()):
        start = (f'checked {i} {count} ' if i < 1380 else
                 f'PASS {i} price vectors {count} supplemental inequalities, minimum slack ')
        require(line.startswith(start), f'Missing progress at vector {i}')
        slack = line[len(start):]
        require(re.fullmatch(r'0|[1-9][0-9]*', slack) and int(slack) <= low,
                f'Invalid cumulative minimum at vector {i}')
        low = int(slack)
    return low


def validate_audit(lines, expected):
    require(len(lines) == len(expected)+3, 'Expected exactly one edition 3 audit')
    low = validate_grid(lines[:-3], expected)
    require(lines[-3] == 'JOBS 9814 of 9814 historical_hours 174.96', 'Job count')
    require(re.fullmatch(r"TOTAL \{'PASS': 9814\} time [0-9]+\.[0-9]{1,2}", lines[-2]),
            'Audit must pass all 9814 jobs')
    require(lines[-1] == 'COMPLETE all k4 local arithmetic. Separate companions required for high h at n>=70.',
            'Missing completion line')
    return low


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stdout', type=Path, help='stdout of edition3.py audit --out FRESH')
    args = parser.parse_args()
    packet = Path.cwd()
    if not (packet/'runs.tsv').is_file():
        packet = Path(__file__).resolve().parent
    prices, jobs = records(packet)
    expected = checkpoints(domain(prices,jobs))
    low = validate_audit(args.stdout.read_text(encoding='ascii').splitlines(),expected)
    print('Audit transcript matches the domain of 1380 price vectors and 171344 inequalities.')
    print('Reported minimum slack',low)
    print('This checks transcript structure only. Separate arithmetic and provenance checks are required.')


if __name__ == '__main__':
    main()
