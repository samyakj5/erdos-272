module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 11 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k11 : Mid.Policy := ⟨1000, 1099, 8, 5, 5415, 90424, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k11 : WorstPoint.checkGains 11 24649 1000 100 = true := by decide +kernel

theorem cBoth1000k11_11 : Covers policyBoth1000k11 11 12 := by
  refine ⟨[(49576,1,1),
    (32708,2,999),
    (21038,2,999),
    (11438,2,999),
    (926,2,999),
    (0,1,1)],?_⟩
  decide +kernel

theorem cBoth1000k11_13 : Covers policyBoth1000k11 13 13 := by
  refine ⟨[(73576,1,1),
    (45187,2,999),
    (31525,2,999),
    (23801,2,999),
    (9384,3,999),
    (0,3,999)],?_⟩
  decide +kernel

theorem tableBoth1000k11 : Table policyBoth1000k11 11 13 := by
  intro h hh hm
  by_cases h11 : h ≤ 12
  · exact ⟨_,_,by omega,h11,cBoth1000k11_11⟩
  exact ⟨_,_,by omega,by omega,cBoth1000k11_13⟩

end Conjectures.Erdos272.ShortBound.HitCheck
