module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 9 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k9h11 : Mid.Policy := ⟨900, 999, 8, 5, 5555, 90017, false⟩

private theorem gainS900k9h11 : WorstPoint.Gram.checkGain true 9 21252 900 100 = true := by
  decide +kernel

private theorem tollS900k9h11 : WorstPoint.hitToll policyS900k9h11 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k9h11_0 : entry true policyS900k9h11 9 11 254000 39983 1 1 = true := by
  decide +kernel

private theorem partS900k9h11_1 : entry true policyS900k9h11 9 11 39983 22031 2 999 = true := by
  decide +kernel

private theorem partS900k9h11_2 : entry true policyS900k9h11 9 11 22031 11227 2 999 = true := by
  decide +kernel

private theorem partS900k9h11_3 : entry true policyS900k9h11 9 11 11227 0 2 999 = true := by
  decide +kernel

private theorem coverS900k9h11 : Covers true policyS900k9h11 9 11 :=
  ChainAt.cons partS900k9h11_0 (ChainAt.cons partS900k9h11_1 (ChainAt.cons partS900k9h11_2 (ChainAt.endAt partS900k9h11_3)))

theorem rangeS900k9h11 : Section true 900 999 9 11 :=
  section_of (p:=5555) (u:=90017) (P:=21252) coverS900k9h11 tollS900k9h11 gainS900k9h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
