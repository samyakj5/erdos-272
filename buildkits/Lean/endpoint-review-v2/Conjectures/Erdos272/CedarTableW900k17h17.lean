module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k17h17 : Mid.Policy := ⟨900, 949, 8, 5, 6998, 94879, false⟩

private theorem gainW900k17h17 : WorstPoint.Gram.checkGain false 17 38908 900 50 = true := by
  decide +kernel

private theorem tollW900k17h17 : WorstPoint.hitToll policyW900k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k17h17_0 : entry false policyW900k17h17 17 17 254000 127767 3 999 = true := by
  decide +kernel

private theorem partW900k17h17_1 : entry false policyW900k17h17 17 17 127767 109997 3 999 = true := by
  decide +kernel

private theorem partW900k17h17_2 : entry false policyW900k17h17 17 17 109997 75251 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_3 : entry false policyW900k17h17 17 17 75251 54876 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_4 : entry false policyW900k17h17 17 17 54876 42433 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_5 : entry false policyW900k17h17 17 17 42433 34758 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_6 : entry false policyW900k17h17 17 17 34758 29623 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_7 : entry false policyW900k17h17 17 17 29623 26165 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_8 : entry false policyW900k17h17 17 17 26165 23852 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_9 : entry false policyW900k17h17 17 17 23852 20841 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_10 : entry false policyW900k17h17 17 17 20841 18928 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_11 : entry false policyW900k17h17 17 17 18928 16487 4 999 = true := by
  decide +kernel

private theorem partW900k17h17_12 : entry false policyW900k17h17 17 17 16487 9402 4 0 = true := by
  decide +kernel

private theorem partW900k17h17_13 : entry false policyW900k17h17 17 17 9402 0 3 0 = true := by
  decide +kernel

private theorem coverW900k17h17 : Covers false policyW900k17h17 17 17 :=
  ChainAt.cons partW900k17h17_0 (ChainAt.cons partW900k17h17_1 (ChainAt.cons partW900k17h17_2 (ChainAt.cons partW900k17h17_3 (ChainAt.cons partW900k17h17_4 (ChainAt.cons partW900k17h17_5 (ChainAt.cons partW900k17h17_6 (ChainAt.cons partW900k17h17_7 (ChainAt.cons partW900k17h17_8 (ChainAt.cons partW900k17h17_9 (ChainAt.cons partW900k17h17_10 (ChainAt.cons partW900k17h17_11 (ChainAt.cons partW900k17h17_12 (ChainAt.endAt partW900k17h17_13)))))))))))))

theorem rangeW900k17h17 : Section false 900 949 17 17 :=
  section_of (p:=6998) (u:=94879) (P:=38908) coverW900k17h17 tollW900k17h17 gainW900k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
