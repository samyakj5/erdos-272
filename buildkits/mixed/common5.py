"""Single first-time obligation. Run in middleCore/agents/algebra with
python3 -Bu /path/to/common5.py N [--plain]. One fresh process for each N.
The only output constituting acceptance is COMMON5 PASS ... and exit 0.
"""
import os
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise RuntimeError("Assertions required")
BOARDS = (*range(66, 104), 105, 106, 109)
if len(sys.argv) not in (2, 3) or sys.argv[2:] not in ([], ["--plain"]):
    raise SystemExit("usage: common5.py N [--plain]")
board = int(sys.argv[1])
assert board in BOARDS and len(BOARDS) == 41
alg = Path.cwd().resolve()
plan = (alg / "check42/coreplan.txt").read_text().splitlines()
[(line, cmd)] = [(i, row[3:]) for i, row in
                 enumerate((s.split() for s in plan), 1)
                 if row[:2] == [str(board), "8"] and "81" in row[2].split(",")]
script = (alg / cmd[0]).resolve()
assert script.parent == alg / ("check80" if board >= 80 else "check70" if board >= 70 else "check60")
assert cmd[1:4] == ["--simple", "--boost", "--gap"] and script.stem.endswith("run")
sys.path[:0] = [str(script.parent), str(alg), str((alg / "../../independent/next279/algebra").resolve())]
plain = "--plain" in sys.argv
sys.argv = [str(script), "--simple", "--gap"] + ([] if plain else ["--boost"])
if sys.platform == "darwin" and not plain:
    sys.argv.append("--side")
sys.argv += [str(board), "8", "81"] if board >= 80 else [str(board),str(board),"8","350000","81"]
# Same import-time choices as the target row, with its solver entry point disabled.
launch = runpy.run_path(str(script), run_name="audit_import")
assert "hazel" in sys.modules
import hazel as H
import blade
import verify_lower as V
assert launch["verifier"] is H.verifier is V
assert Path(V.__file__).resolve() == alg / "verify_lower.py"
B0 = launch["march"].Slender(board, board, 8, 8, 8, 8, False, 1, False)
assert B0.lower() == 8

def common(B, G, limit=8, level=2, refined=True, dbg=False, early=None):
    assert B == B0 and limit >= 3
    n = B.N
    budget = B.budget4()
    if not level:
        return H.INF, 0, "defer"
    need = G.minimum(n)
    assert early == (budget + need) // 4
    if G.lo == G.hi and G.hi < n and G.la == G.ha and (n-G.hi+1-G.la) % 2:
        return early, 0, "parity"
    goal = max(early, (budget + G.D - max(1, (G.D-need)//3))//4)
    region = H.tariff.projected(n, n, G)
    if not region:
        return -1, 0, "empty"
    X = H.Geometry(B, G, level)
    # Apply geometric label count to the seven-members alone.
    s = min(n-4, 8 + max(8, H.walnut.short_limit(B, X)))
    given = H.gain(B) - s
    assert given >= 0 and s >= 9
    raw = blade.skyline(B,G) - given
    if raw <= goal:
        return raw, 0, "spacing"
    U = H.nr.inner_near(X,1)
    W = [0, U, U + H.nr.inner_near(X,2)]
    rho = H.lantern.bounty(X)
    D = [0] + [H.rawcover(n,8,8,8,t,5,6,7)-rho for t in (1,2,3)]
    short = s-5
    cap = min(raw, min((D[t]-short+w)//t - given for t,w in enumerate(W,1)))
    if cap <= goal:
        return cap, 0, "cover"
    # No call to any previous estimator, hazel.credit or its early return.
    # Local q=32,42 rates, as in stitch.rates at L=8, h=8, branch=1.
    fee = H.stitch.fee(n,8)
    if "woodbine" in sys.modules:
        fee = min(fee, sys.modules["woodbine"].profile8(X,42))
    T = D[2] - short
    eights = 3*(n-2)-11-short
    private = max(6*short, 11*short-40)
    charges = ((32,11*U), (42,min(5*T+16*U, 10*eights+21*U)))
    held = []
    for i in range(8):
        ans = cap-sum(held)
        for q, surcharge in charges:
            units = region[0]+fee+q*s+surcharge-private-H.tariff.baseline(B,8,q,held)
            ans = min(ans, (4*(units//q+2)+1+budget)//4+1)
        if ans <= goal or i == 7:
            break
        allow = [(goal+given+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
        vals = H.stepcosts(B,G,8,allow)
        if held:
            assert len(vals) == len(held)
            vals = [max(x,y) for x,y in zip(held,vals)]
        if vals == held:
            break
        held = vals
    return max(goal, ans), 0, "common5"

V.estimate = common
original = H.Geometry.near
H.Geometry.near = H.nr.inner_near
try:
    stats, failure = V.prove(B0, maxboxes=500000)
finally:
    H.Geometry.near = original
if failure is not None:
    print("COMMON5 FAIL", board, 8, 8, 1, line, dict(stats), failure, flush=True)
    raise SystemExit(2)
print("COMMON5 PASS", board, 8, 8, 1, line, dict(stats), flush=True)

