module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1319 with witness sizes from 31 to 79. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k31 : Mid.Policy := ⟨1200, 1319, 7, 5, 14567, 98015, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k31 : WorstPoint.checkGains 31 68594 1200 120 = true := by decide +kernel

theorem cBoth1200k31_31 : Covers policyBoth1200k31 31 36 := by
  refine ⟨[(188072,5,2),
    (183158,6,2),
    (179069,6,2),
    (153394,6,4),
    (136691,6,4),
    (124808,6,4),
    (110618,6,4),
    (97078,5,4),
    (82621,5,4),
    (64945,5,4),
    (46581,5,4),
    (30140,4,4),
    (10067,4,4),
    (3585,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1200k31_37 : Covers policyBoth1200k31 37 43 := by
  refine ⟨[(147152,4,2),
    (108478,5,2),
    (76511,5,2),
    (55868,4,2),
    (38877,4,2),
    (24293,4,2),
    (10497,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1200k31_44 : Covers policyBoth1200k31 44 51 := by
  refine ⟨[(127388,3,2),
    (68494,4,2),
    (30811,3,2),
    (4819,2,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1200k31_52 : Covers policyBoth1200k31 52 60 := by
  refine ⟨[(90268,3,2),
    (24192,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1200k31_61 : Covers policyBoth1200k31 61 71 := by
  refine ⟨[(98597,2,2),
    (9742,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1200k31_72 : Covers policyBoth1200k31 72 79 := by
  refine ⟨[(67396,2,2),
    (0,2,2)],?_⟩
  decide +kernel

theorem tableBoth1200k31 : Table policyBoth1200k31 31 79 := by
  intro h hh hm
  by_cases h31 : h ≤ 36
  · exact ⟨_,_,by omega,h31,cBoth1200k31_31⟩
  by_cases h37 : h ≤ 43
  · exact ⟨_,_,by omega,h37,cBoth1200k31_37⟩
  by_cases h44 : h ≤ 51
  · exact ⟨_,_,by omega,h44,cBoth1200k31_44⟩
  by_cases h52 : h ≤ 60
  · exact ⟨_,_,by omega,h52,cBoth1200k31_52⟩
  by_cases h61 : h ≤ 71
  · exact ⟨_,_,by omega,h61,cBoth1200k31_61⟩
  exact ⟨_,_,by omega,by omega,cBoth1200k31_72⟩

end Conjectures.Erdos272.ShortBound.Slope
