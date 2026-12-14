"""A stricter reserve on branch 3 at k=h=4."""
def extra(n,goal):
    assert 42<=n<=69
    # With m>30 measured four-sets choose a large class at P.
    # When a second anchored pair exists, the cost net of n-m
    # is <=9n−1. Otherwise m<=t+9 gives <=10n−19−m.
    if goal<9*n-1:return 0
    return max(0,n-max(30,10*n-20-goal))
