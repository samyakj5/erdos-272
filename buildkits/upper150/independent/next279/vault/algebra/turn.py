"""Use the most economical proof of the clipped cost first."""
from ribbon import *
import ribbon,trio
if '--boost' in sys.argv:trio.seat_slots=center.seat_slots
ribbon.rung=trio.priced
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
