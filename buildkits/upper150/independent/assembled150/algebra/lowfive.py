"""Direct k=5 checks at h=12..15. See sixhigh.py."""
from low_joint import check,small
if __name__=='__main__':
    assert __debug__
    for n in range(210,244):
        for h in range(12,16):
            assert all(check(n,5,h,br) for br in (1,2)) or small(n,5,h),(n,h)
    print('k=5, n=210..243, h=12..15 passed')
