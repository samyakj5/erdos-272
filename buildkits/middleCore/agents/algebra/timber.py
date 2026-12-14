from walnut import *
import walnut, gum, cedar, witnesses
import limb
prior_cost=star

def cut(M,t,q):
    if t not in (2,3) or q>8:return prior_cost(M,t,q)
    return (M-2)*q-q*(q-1)//2+limb.direct(M,t)[q]

for item in (walnut,gum,cedar,witnesses):
    item.star=cut
