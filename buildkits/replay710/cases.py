"""The nominal and reduced upper schedules in ledger6.tex."""
VARIANTS = ('beach6','shore6','inlet6','tide6','sail6','skiff6','surf6',
            'foam6','ebb6','rope6','fleet6','tack6','helm6','wake6','cut6','keel6')
ONLY_SEVEN = {'rope6','fleet6','tack6','helm6','wake6','keel6'}
ONLY_SIX = {'cut6'}
SKIP_HIGH = ONLY_SEVEN | {'ebb6','cut6'}
EXACT_SCHEDULE = {'cut6','wake6','keel6'}
MODES4 = (20,30,41,42,43)
MODES5 = MODES4 + (51,52,53,54)
MODES6 = MODES5 + (62,63,64)
FIRST = {6:54, 7:37, 8:48, 9:59}

def nominal():
    for n in range(34,60):
        lo = 7 if n<=53 else 6
        hi = 7 if n<=42 else 8 if n<=52 else 9
        for K in ([6] if n<=53 else [6,7]):
            for p in range((n+1)//2):
                yield (n,lo,hi,p,K)

def required():
    # The k=6 Penthouse comparison in ledger6.tex covers 34..36 at h=7.
    yield from (key for key in nominal() if key[0]>=37)

def keystring(key):
    return ":".join(map(str,key))

def modes(key):
    n,lo,hi,p,K = key
    active = {}
    for h in range(lo,hi+1):
        if n < FIRST[h]:
            continue
        if K == 7:
            # K=7 occurs only at n>=54. Penthouse covers minimum six at h=9.
            if h != 9:
                active[h] = (0,71,72) if h==6 else (71,72)
        elif (h,n) in {(7,37),(8,48),(9,59)}:
            active[h] = MODES4
        elif (h,n) in {(7,38),(7,39),(8,49)}:
            active[h] = MODES5
        else:
            active[h] = MODES6
    return active

def validate_variant(name,key):
    assert name in VARIANTS
    n,lo,hi,p,K=key
    assert K in (6,7) and (name not in ONLY_SEVEN or K==7)
    assert name not in ONLY_SIX or K==6
    if name in EXACT_SCHEDULE:
        assert 37<=n<=59 and (K==6 or n>=54) and 0<=2*p<n
        assert (lo,hi)==(7 if n<=53 else 6, 7 if n<=42 else 8 if n<=52 else 9)
        assert modes(key)

def reduced_program(name,key):
    # Independent transcription of the new programs' height and index guards.
    validate_variant(name,key)
    n,lo,hi,p,K=key
    assert name in EXACT_SCHEDULE
    if name in {'wake6','keel6'}:
        return {6:(0,71,72), 7:(71,72), 8:(71,72)}
    hhi=7 if n<=47 else 8 if n<=58 else 9
    actual={}
    for h in range(lo,hhi+1):
        omit_five=(h,n) in {(7,37),(8,48),(9,59)}
        omit_split=(h==7 and n<=39) or (h==8 and n<=49) or h==9
        assert not omit_five or omit_split
        actual[h]=MODES4 if omit_five else MODES5 if omit_split else MODES6
    return actual

def check_reduced_bound(name,key,X):
    if name not in EXACT_SCHEDULE:
        return
    active=modes(key)
    assert all(X[2+h]>=0 if h in active else X[2+h]==0 for h in range(6,10)),(key,X)
    if X[0]:
        assert X[1] in active and X[5] in active[X[1]],(key,X)

def describe(key):
    return '|'.join(f"{h}:" + ','.join(map(str, indices))
                   for h,indices in modes(key).items()) or '-'

def check_partition():
    raw = list(nominal())
    req = list(required())
    assert len(raw)==len(set(raw))==782 and len(req)==len(set(req))==729
    assert req==[key for key in raw if modes(key)]
    assert [sum(key[-1]==K for key in req) for K in (6,7)]==[558,171]
    expected = {(n,h,p,K) for h,start in FIRST.items() for n in range(start,60)
                for p in range((n+1)//2) for K in ([6,7] if n>=54 and h<=8 else [6])}
    actual = {(n,h,p,K) for n,lo,hi,p,K in req for h in modes((n,lo,hi,p,K))}
    assert expected==actual
    assert len({(n,h) for n,h,_,_ in actual}) == 42
    for key in req:
        for variant in (['cut6'] if key[-1]==6 else ['wake6','keel6']):
            assert reduced_program(variant,key)==modes(key),(variant,key)
    return req
