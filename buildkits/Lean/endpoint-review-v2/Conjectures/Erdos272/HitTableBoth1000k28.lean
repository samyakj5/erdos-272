module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 28 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k28 : Mid.Policy := ⟨1000, 1099, 8, 5, 8657, 98626, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k28 : WorstPoint.checkGains 28 60708 1000 100 = true := by decide +kernel

theorem cBoth1000k28_28 : Covers policyBoth1000k28 28 30 := by
  refine ⟨[(201284,5,2),
    (177287,5,4),
    (164978,6,4),
    (156876,6,4),
    (150945,6,4),
    (146790,6,4),
    (138452,6,6),
    (132404,6,6),
    (120872,5,9),
    (116371,5,4),
    (109974,5,4),
    (102760,5,4),
    (95004,5,4),
    (86042,5,4),
    (74568,5,4),
    (60725,5,4),
    (48044,4,4),
    (33272,4,4),
    (14987,4,4),
    (0,2,4)],?_⟩
  decide +kernel

theorem tableBoth1000k28 : Table policyBoth1000k28 28 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k28_28⟩

end Conjectures.Erdos272.ShortBound.HitCheck
