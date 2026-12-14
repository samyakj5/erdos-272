module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 31 to 71. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k31 : Mid.Policy := ⟨1100, 1199, 7, 5, 12653, 98921, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k31 : WorstPoint.checkGains 31 67172 1100 100 = true := by decide +kernel

theorem cBoth1100k31_31 : Covers policyBoth1100k31 31 36 := by
  refine ⟨[(177267,5,2),
    (166242,6,2),
    (159685,6,2),
    (154990,6,2),
    (151197,6,2),
    (148823,6,2),
    (127746,5,4),
    (112386,5,4),
    (90602,5,4),
    (66582,5,4),
    (45136,4,4),
    (21889,4,4),
    (6715,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1100k31_37 : Covers policyBoth1100k31 37 43 := by
  refine ⟨[(137149,4,2),
    (94566,5,2),
    (63694,4,2),
    (39019,4,2),
    (21669,3,2),
    (4964,2,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1100k31_44 : Covers policyBoth1100k31 44 51 := by
  refine ⟨[(117369,3,2),
    (50045,4,2),
    (9838,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1100k31_52 : Covers policyBoth1100k31 52 60 := by
  refine ⟨[(81801,3,2),
    (12681,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1100k31_61 : Covers policyBoth1100k31 61 71 := by
  refine ⟨[(88910,2,2),
    (16652,2,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableBoth1100k31 : Table policyBoth1100k31 31 71 := by
  intro h hh hm
  by_cases h31 : h ≤ 36
  · exact ⟨_,_,by omega,h31,cBoth1100k31_31⟩
  by_cases h37 : h ≤ 43
  · exact ⟨_,_,by omega,h37,cBoth1100k31_37⟩
  by_cases h44 : h ≤ 51
  · exact ⟨_,_,by omega,h44,cBoth1100k31_44⟩
  by_cases h52 : h ≤ 60
  · exact ⟨_,_,by omega,h52,cBoth1100k31_52⟩
  exact ⟨_,_,by omega,by omega,cBoth1100k31_61⟩

end Conjectures.Erdos272.ShortBound.Ascent
