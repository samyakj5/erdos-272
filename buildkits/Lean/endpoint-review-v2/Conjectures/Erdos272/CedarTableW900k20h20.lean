module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 912, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k20h20 : Mid.Policy := ⟨900, 912, 8, 5, 7559, 97018, false⟩

private theorem gainW900k20h20 : WorstPoint.Gram.checkGain false 20 45396 900 13 = true := by
  decide +kernel

private theorem tollW900k20h20 : WorstPoint.hitToll policyW900k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k20h20_0 : entry false policyW900k20h20 20 20 254000 138163 4 999 = true := by
  decide +kernel

private theorem partW900k20h20_1 : entry false policyW900k20h20 20 20 138163 117519 4 999 = true := by
  decide +kernel

private theorem partW900k20h20_2 : entry false policyW900k20h20 20 20 117519 102035 4 999 = true := by
  decide +kernel

private theorem partW900k20h20_3 : entry false policyW900k20h20 20 20 102035 78021 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_4 : entry false policyW900k20h20 20 20 78021 65052 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_5 : entry false policyW900k20h20 20 20 65052 57749 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_6 : entry false policyW900k20h20 20 20 57749 53606 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_7 : entry false policyW900k20h20 20 20 53606 51170 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_8 : entry false policyW900k20h20 20 20 51170 49639 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_9 : entry false policyW900k20h20 20 20 49639 48770 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_10 : entry false policyW900k20h20 20 20 48770 48302 5 999 = true := by
  decide +kernel

private theorem partW900k20h20_11 : entry false policyW900k20h20 20 20 48302 47860 5 0 = true := by
  decide +kernel

private theorem partW900k20h20_12 : entry false policyW900k20h20 20 20 47860 47148 5 0 = true := by
  decide +kernel

private theorem partW900k20h20_13 : entry false policyW900k20h20 20 20 47148 45880 5 0 = true := by
  decide +kernel

private theorem partW900k20h20_14 : entry false policyW900k20h20 20 20 45880 43553 5 0 = true := by
  decide +kernel

private theorem partW900k20h20_15 : entry false policyW900k20h20 20 20 43553 39659 5 0 = true := by
  decide +kernel

private theorem partW900k20h20_16 : entry false policyW900k20h20 20 20 39659 32795 5 0 = true := by
  decide +kernel

private theorem partW900k20h20_17 : entry false policyW900k20h20 20 20 32795 20364 5 0 = true := by
  decide +kernel

private theorem partW900k20h20_18 : entry false policyW900k20h20 20 20 20364 0 3 0 = true := by
  decide +kernel

private theorem coverW900k20h20 : Covers false policyW900k20h20 20 20 :=
  ChainAt.cons partW900k20h20_0 (ChainAt.cons partW900k20h20_1 (ChainAt.cons partW900k20h20_2 (ChainAt.cons partW900k20h20_3 (ChainAt.cons partW900k20h20_4 (ChainAt.cons partW900k20h20_5 (ChainAt.cons partW900k20h20_6 (ChainAt.cons partW900k20h20_7 (ChainAt.cons partW900k20h20_8 (ChainAt.cons partW900k20h20_9 (ChainAt.cons partW900k20h20_10 (ChainAt.cons partW900k20h20_11 (ChainAt.cons partW900k20h20_12 (ChainAt.cons partW900k20h20_13 (ChainAt.cons partW900k20h20_14 (ChainAt.cons partW900k20h20_15 (ChainAt.cons partW900k20h20_16 (ChainAt.cons partW900k20h20_17 (ChainAt.endAt partW900k20h20_18))))))))))))))))))

theorem rangeW900k20h20 : Section false 900 912 20 20 :=
  section_of (p:=7559) (u:=97018) (P:=45396) coverW900k20h20 tollW900k20h20 gainW900k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
