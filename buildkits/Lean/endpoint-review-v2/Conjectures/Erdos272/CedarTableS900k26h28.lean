module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 26 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k26h28 : Mid.Policy := ⟨900, 999, 8, 5, 9535, 102178, false⟩

private theorem gainS900k26h28 : WorstPoint.Gram.checkGain true 26 69849 900 100 = true := by
  decide +kernel

private theorem tollS900k26h28 : WorstPoint.hitToll policyS900k26h28 29 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k26h28_0 : entry true policyS900k26h28 26 28 254000 153968 6 0 = true := by
  decide +kernel

private theorem partS900k26h28_1 : entry true policyS900k26h28 26 28 153968 129194 6 0 = true := by
  decide +kernel

private theorem partS900k26h28_2 : entry true policyS900k26h28 26 28 129194 110635 6 0 = true := by
  decide +kernel

private theorem partS900k26h28_3 : entry true policyS900k26h28 26 28 110635 81761 6 0 = true := by
  decide +kernel

private theorem partS900k26h28_4 : entry true policyS900k26h28 26 28 81761 42503 6 0 = true := by
  decide +kernel

private theorem partS900k26h28_5 : entry true policyS900k26h28 26 28 42503 0 4 0 = true := by
  decide +kernel

private theorem coverS900k26h28 : Covers true policyS900k26h28 26 28 :=
  ChainAt.cons partS900k26h28_0 (ChainAt.cons partS900k26h28_1 (ChainAt.cons partS900k26h28_2 (ChainAt.cons partS900k26h28_3 (ChainAt.cons partS900k26h28_4 (ChainAt.endAt partS900k26h28_5)))))

theorem rangeS900k26h28 : Section true 900 999 26 28 :=
  section_of (p:=9535) (u:=102178) (P:=69849) coverS900k26h28 tollS900k26h28 gainS900k26h28
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
