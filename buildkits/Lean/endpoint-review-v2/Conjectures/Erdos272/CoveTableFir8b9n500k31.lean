module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 537 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir8b9n500k31 : Mid.Policy := ⟨500, 537, 31, 10, 17271, 92145, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir8b9n500k31_31 : Covers policyFir8b9n500k31 31 31 := by
  refine ⟨[(95855,1,1),
    (58259,2,998),
    (41487,3,998),
    (31978,4,998),
    (27476,4,998),
    (25031,5,998),
    (23911,5,998),
    (23373,5,998),
    (22417,5,998),
    (21958,5,998),
    (21762,5,998),
    (21043,4,0),
    (20188,4,0),
    (19076,4,0),
    (16804,4,0),
    (13864,4,0),
    (9866,4,0),
    (5112,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir8b9n500k31 : Table policyFir8b9n500k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir8b9n500k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
