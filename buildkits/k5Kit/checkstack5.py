"""Select the accepted receipt for each pivot in the short or split branch."""
from collections import Counter
import hashlib
import json


def selection(index):
    wanted = {(n,p) for n in range(25,50) for p in range((n+1)//2)}
    rows = json.loads(index.read_text())
    assert Counter(r['group'] for r in rows)=={'freshFiveA':452,'willow5A':12,'willow5B':4,'willow5C':1}
    out = {}
    for row in rows:
        n,p,tag = row['n'],row['pivot'],row['group']
        assert type(n) is type(p) is int
        wanted.remove((n,p))
        out[tag,f'{n}:13:{p}'] = row
    assert not wanted and len(out)==469
    return out


def audit(selected, results, reader, archived):
    trials = Counter()
    for (tag,task),row in selected.items():
        path = results/tag/(task+'.log')
        if archived:
            assert hashlib.sha256(path.read_bytes()).hexdigest()==row['sha256'], path
        count = reader.audit(path, row['n'], 13, row['pivot'])
        assert count==row['trials'], path
        trials[tag] += count
    assert sum(trials.values())==476027
    print('Short or split, h = 5,',len(selected),'pivots,',sum(trials.values()),'trials')
