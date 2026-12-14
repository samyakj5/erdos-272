"""Budget bound on one-label rows avoiding c, n=61, k=6, h=7 or 8, j=1."""
H = {7: (9, 6, 5, 4, 4, 2, 1, 0, 0, 0, 0),
     8: (15, 9, 7, 6, 5, 2, 1, 0, 0, 0, 0)}
F = {7: (0, 0, 0, 0, 103, 190, 244, 293, 299, 316, 335, 353, 399, 428,
         437, 447, 453, 476, 504, 538, 552, 582, 611, 633, 664, 682, 695,
         702, 740, 784, 853, 928, 964),
     8: (0, 0, 0, 0, 0, 35, 64, 77, 148, 156, 156, 170, 229, 229, 237, 249,
         271, 284, 331, 361, 372, 380, 380, 382, 382, 386, 386, 388, 402,
         442, 453, 473, 509, 551, 617, 672)}

def scalar(h, loss_max, charges):
    """Requires D_b >= charges[b] and sum_{b>=2} D_b <= loss_max."""
    assert len(charges)==13 and all(u>=0 for u in charges)
    idx=loss_max-sum(min(x,y) for x,y in zip(H[h],charges[2:]))
    if idx<0:
        return 0
    return F[h][idx] if idx<len(F[h]) else 10**9

if __name__=='__main__':
    import sys
    if not __debug__ or len(sys.argv)!=3:
        raise SystemExit('Run python3 -IB scalar61.py scalar7.log scalar8.log')
    for h,path in zip((7,8),sys.argv[1:]):
        pairs=['%d:%d'%(sum(H[h])+i,x)for i,x in enumerate(F[h])]
        with open(path) as f:
            assert f.read().splitlines()[-1].split()==['FULL',str(h)]+pairs
        print('Verified',h,len(pairs),'entries.')

