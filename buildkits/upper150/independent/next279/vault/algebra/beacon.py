"""Central partners for intersection witnesses and short crooked reserve."""
from shield import *
import lantern,blade
blade.lensgrid=lantern
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
