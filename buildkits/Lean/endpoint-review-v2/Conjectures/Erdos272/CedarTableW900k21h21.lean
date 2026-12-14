module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 924, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k21h21 : Mid.Policy := ⟨900, 924, 8, 5, 7919, 97408, false⟩

private theorem gainW900k21h21 : WorstPoint.Gram.checkGain false 21 47364 900 25 = true := by
  decide +kernel

private theorem tollW900k21h21 : WorstPoint.hitToll policyW900k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k21h21_0 : entry false policyW900k21h21 21 21 254000 141953 4 999 = true := by
  decide +kernel

private theorem partW900k21h21_1 : entry false policyW900k21h21 21 21 141953 123176 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_2 : entry false policyW900k21h21 21 21 123176 111095 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_3 : entry false policyW900k21h21 21 21 111095 102354 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_4 : entry false policyW900k21h21 21 21 102354 82680 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_5 : entry false policyW900k21h21 21 21 82680 72762 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_6 : entry false policyW900k21h21 21 21 72762 67568 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_7 : entry false policyW900k21h21 21 21 67568 64880 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_8 : entry false policyW900k21h21 21 21 64880 63466 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_9 : entry false policyW900k21h21 21 21 63466 62615 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_10 : entry false policyW900k21h21 21 21 62615 62174 5 999 = true := by
  decide +kernel

private theorem partW900k21h21_11 : entry false policyW900k21h21 21 21 62174 61573 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_12 : entry false policyW900k21h21 21 21 61573 60680 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_13 : entry false policyW900k21h21 21 21 60680 59224 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_14 : entry false policyW900k21h21 21 21 59224 57032 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_15 : entry false policyW900k21h21 21 21 57032 53719 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_16 : entry false policyW900k21h21 21 21 53719 48427 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_17 : entry false policyW900k21h21 21 21 48427 39999 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_18 : entry false policyW900k21h21 21 21 39999 26286 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_19 : entry false policyW900k21h21 21 21 26286 1532 5 0 = true := by
  decide +kernel

private theorem partW900k21h21_20 : entry false policyW900k21h21 21 21 1532 0 1 1 = true := by
  decide +kernel

private theorem coverW900k21h21 : Covers false policyW900k21h21 21 21 :=
  ChainAt.cons partW900k21h21_0 (ChainAt.cons partW900k21h21_1 (ChainAt.cons partW900k21h21_2 (ChainAt.cons partW900k21h21_3 (ChainAt.cons partW900k21h21_4 (ChainAt.cons partW900k21h21_5 (ChainAt.cons partW900k21h21_6 (ChainAt.cons partW900k21h21_7 (ChainAt.cons partW900k21h21_8 (ChainAt.cons partW900k21h21_9 (ChainAt.cons partW900k21h21_10 (ChainAt.cons partW900k21h21_11 (ChainAt.cons partW900k21h21_12 (ChainAt.cons partW900k21h21_13 (ChainAt.cons partW900k21h21_14 (ChainAt.cons partW900k21h21_15 (ChainAt.cons partW900k21h21_16 (ChainAt.cons partW900k21h21_17 (ChainAt.cons partW900k21h21_18 (ChainAt.cons partW900k21h21_19 (ChainAt.endAt partW900k21h21_20))))))))))))))))))))

theorem rangeW900k21h21 : Section false 900 924 21 21 :=
  section_of (p:=7919) (u:=97408) (P:=47364) coverW900k21h21 tollW900k21h21 gainW900k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
