module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 925 to 949, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW925k21h21 : Mid.Policy := ⟨925, 949, 8, 5, 7714, 97278, false⟩

private theorem gainW925k21h21 : WorstPoint.Gram.checkGain false 21 48013 925 25 = true := by
  decide +kernel

private theorem tollW925k21h21 : WorstPoint.hitToll policyW925k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW925k21h21_0 : entry false policyW925k21h21 21 21 254000 138660 4 999 = true := by
  decide +kernel

private theorem partW925k21h21_1 : entry false policyW925k21h21 21 21 138660 118762 5 999 = true := by
  decide +kernel

private theorem partW925k21h21_2 : entry false policyW925k21h21 21 21 118762 103761 5 999 = true := by
  decide +kernel

private theorem partW925k21h21_3 : entry false policyW925k21h21 21 21 103761 79861 5 999 = true := by
  decide +kernel

private theorem partW925k21h21_4 : entry false policyW925k21h21 21 21 79861 67674 5 999 = true := by
  decide +kernel

private theorem partW925k21h21_5 : entry false policyW925k21h21 21 21 67674 61370 5 999 = true := by
  decide +kernel

private theorem partW925k21h21_6 : entry false policyW925k21h21 21 21 61370 57970 5 999 = true := by
  decide +kernel

private theorem partW925k21h21_7 : entry false policyW925k21h21 21 21 57970 55683 5 0 = true := by
  decide +kernel

private theorem partW925k21h21_8 : entry false policyW925k21h21 21 21 55683 52143 5 0 = true := by
  decide +kernel

private theorem partW925k21h21_9 : entry false policyW925k21h21 21 21 52143 46480 5 0 = true := by
  decide +kernel

private theorem partW925k21h21_10 : entry false policyW925k21h21 21 21 46480 37363 5 0 = true := by
  decide +kernel

private theorem partW925k21h21_11 : entry false policyW925k21h21 21 21 37363 22279 5 0 = true := by
  decide +kernel

private theorem partW925k21h21_12 : entry false policyW925k21h21 21 21 22279 0 4 0 = true := by
  decide +kernel

private theorem coverW925k21h21 : Covers false policyW925k21h21 21 21 :=
  ChainAt.cons partW925k21h21_0 (ChainAt.cons partW925k21h21_1 (ChainAt.cons partW925k21h21_2 (ChainAt.cons partW925k21h21_3 (ChainAt.cons partW925k21h21_4 (ChainAt.cons partW925k21h21_5 (ChainAt.cons partW925k21h21_6 (ChainAt.cons partW925k21h21_7 (ChainAt.cons partW925k21h21_8 (ChainAt.cons partW925k21h21_9 (ChainAt.cons partW925k21h21_10 (ChainAt.cons partW925k21h21_11 (ChainAt.endAt partW925k21h21_12))))))))))))

theorem rangeW925k21h21 : Section false 925 949 21 21 :=
  section_of (p:=7714) (u:=97278) (P:=48013) coverW925k21h21 tollW925k21h21 gainW925k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
