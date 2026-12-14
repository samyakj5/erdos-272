"""Single exact-board replay. Run in this directory's import configuration."""
import sys
if not __debug__:raise RuntimeError("assertions required")

if __name__=="__main__":
    assert '--simple' in sys.argv
    n,k,g,*rest=[int(x)for x in sys.argv if x.isdigit()]
    assert 120<=n<=149 and k in (6,7,8) and g>=1
    upgrade='--spindle' in sys.argv or (k==7 and n>122) or (k==8 and n not in (120,130,140,149))
    if '--spectrum' in sys.argv or upgrade:
        from spectrum import *
    else:
        from maskgrid import *
    if upgrade:
        import spindle
        spindle.install()
    if k==8 and (n not in (120,125,130,135,140,149) or "--spruce" in sys.argv):
        import fir
        verifier.estimate=fir.lean
    if k==7 and n>120:g=1
    budget=rest[0]if rest else 4500
    br=rest[1]if len(rest)>1 else 0
    code=march.sweep_group(n,n,k,10,budget,g,br)
    if code:raise SystemExit(2)
