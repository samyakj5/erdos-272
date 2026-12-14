module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 8 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k8h9 : Mid.Policy := ⟨690, 739, 8, 5, 6185, 89912, false⟩

private theorem gainS690k8h9 : WorstPoint.Gram.checkGain true 8 16765 690 50 = true := by
  decide +kernel

private theorem tollS690k8h9 : WorstPoint.hitToll policyS690k8h9 10 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k8h9_0 : entry true policyS690k8h9 8 9 254000 23132 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS690k8h9_1 : entry true policyS690k8h9 8 9 23132 9460 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k8h9_2 : entry true policyS690k8h9 8 9 9460 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverS690k8h9 : Covers true policyS690k8h9 8 9 :=
  ChainAt.cons partS690k8h9_0 (ChainAt.cons partS690k8h9_1 (ChainAt.endAt partS690k8h9_2))

theorem rangeS690k8h9 : Section true 690 739 8 9 :=
  section_of (p:=6185) (u:=89912) (P:=16765) coverS690k8h9 tollS690k8h9 gainS690k8h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
