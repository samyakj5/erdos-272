module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 26 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k26h28 : Mid.Policy := ⟨850, 899, 7, 5, 9913, 103964, false⟩

private theorem gainS850k26h28 : WorstPoint.Gram.checkGain true 26 69800 850 50 = true := by
  decide +kernel

private theorem tollS850k26h28 : WorstPoint.hitToll policyS850k26h28 29 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k26h28_0 : entry true policyS850k26h28 26 28 254000 136039 7 0 = true := by
  decide +kernel

private theorem partS850k26h28_1 : entry true policyS850k26h28 26 28 136039 94670 6 0 = true := by
  decide +kernel

private theorem partS850k26h28_2 : entry true policyS850k26h28 26 28 94670 47519 6 0 = true := by
  decide +kernel

private theorem partS850k26h28_3 : entry true policyS850k26h28 26 28 47519 0 5 0 = true := by
  decide +kernel

private theorem coverS850k26h28 : Covers true policyS850k26h28 26 28 :=
  ChainAt.cons partS850k26h28_0 (ChainAt.cons partS850k26h28_1 (ChainAt.cons partS850k26h28_2 (ChainAt.endAt partS850k26h28_3)))

theorem rangeS850k26h28 : Section true 850 899 26 28 :=
  section_of (p:=9913) (u:=103964) (P:=69800) coverS850k26h28 tollS850k26h28 gainS850k26h28
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
