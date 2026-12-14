"""Combine the geometric cuts of mosaic with the slot estimates of spindle."""
from mosaic import *
import spindle
spindle.install()
if __name__=='__main__':
    if march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()]):raise SystemExit(2)
