module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS740k8h9 : Mid.Policy := ⟨740, 799, 8, 5, 5793, 89724, false⟩

private theorem gainS740k8h9 : WorstPoint.Gram.checkGain true 8 17104 740 60 = true := by
  decide +kernel

private theorem tollS740k8h9 : WorstPoint.hitToll policyS740k8h9 10 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS740k8h9_0 : entry true policyS740k8h9 8 9 254000 15682 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS740k8h9_1 : entry true policyS740k8h9 8 9 15682 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverS740k8h9 : Covers true policyS740k8h9 8 9 :=
  ChainAt.cons partS740k8h9_0 (ChainAt.endAt partS740k8h9_1)

theorem rangeS740k8h9 : Section true 740 799 8 9 :=
  section_of (p:=5793) (u:=89724) (P:=17104) coverS740k8h9 tollS740k8h9 gainS740k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
