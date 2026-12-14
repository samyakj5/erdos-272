module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k18h18 : Mid.Policy := ⟨900, 949, 8, 5, 7160, 95474, false⟩

private theorem gainW900k18h18 : WorstPoint.Gram.checkGain false 18 41164 900 50 = true := by
  decide +kernel

private theorem tollW900k18h18 : WorstPoint.hitToll policyW900k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k18h18_0 : entry false policyW900k18h18 18 18 254000 131578 3 999 = true := by
  decide +kernel

private theorem partW900k18h18_1 : entry false policyW900k18h18 18 18 131578 115623 3 999 = true := by
  decide +kernel

private theorem partW900k18h18_2 : entry false policyW900k18h18 18 18 115623 98938 4 999 = true := by
  decide +kernel

private theorem partW900k18h18_3 : entry false policyW900k18h18 18 18 98938 71670 4 999 = true := by
  decide +kernel

private theorem partW900k18h18_4 : entry false policyW900k18h18 18 18 71670 56778 4 999 = true := by
  decide +kernel

private theorem partW900k18h18_5 : entry false policyW900k18h18 18 18 56778 48425 4 999 = true := by
  decide +kernel

private theorem partW900k18h18_6 : entry false policyW900k18h18 18 18 48425 42840 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_7 : entry false policyW900k18h18 18 18 42840 38819 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_8 : entry false policyW900k18h18 18 18 38819 35637 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_9 : entry false policyW900k18h18 18 18 35637 33382 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_10 : entry false policyW900k18h18 18 18 33382 31555 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_11 : entry false policyW900k18h18 18 18 31555 29863 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_12 : entry false policyW900k18h18 18 18 29863 28641 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_13 : entry false policyW900k18h18 18 18 28641 27743 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_14 : entry false policyW900k18h18 18 18 27743 26673 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_15 : entry false policyW900k18h18 18 18 26673 25619 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_16 : entry false policyW900k18h18 18 18 25619 24458 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_17 : entry false policyW900k18h18 18 18 24458 23226 5 999 = true := by
  decide +kernel

private theorem partW900k18h18_18 : entry false policyW900k18h18 18 18 23226 20421 4 0 = true := by
  decide +kernel

private theorem partW900k18h18_19 : entry false policyW900k18h18 18 18 20421 12496 4 0 = true := by
  decide +kernel

private theorem partW900k18h18_20 : entry false policyW900k18h18 18 18 12496 0 3 0 = true := by
  decide +kernel

private theorem coverW900k18h18 : Covers false policyW900k18h18 18 18 :=
  ChainAt.cons partW900k18h18_0 (ChainAt.cons partW900k18h18_1 (ChainAt.cons partW900k18h18_2 (ChainAt.cons partW900k18h18_3 (ChainAt.cons partW900k18h18_4 (ChainAt.cons partW900k18h18_5 (ChainAt.cons partW900k18h18_6 (ChainAt.cons partW900k18h18_7 (ChainAt.cons partW900k18h18_8 (ChainAt.cons partW900k18h18_9 (ChainAt.cons partW900k18h18_10 (ChainAt.cons partW900k18h18_11 (ChainAt.cons partW900k18h18_12 (ChainAt.cons partW900k18h18_13 (ChainAt.cons partW900k18h18_14 (ChainAt.cons partW900k18h18_15 (ChainAt.cons partW900k18h18_16 (ChainAt.cons partW900k18h18_17 (ChainAt.cons partW900k18h18_18 (ChainAt.cons partW900k18h18_19 (ChainAt.endAt partW900k18h18_20))))))))))))))))))))

theorem rangeW900k18h18 : Section false 900 949 18 18 :=
  section_of (p:=7160) (u:=95474) (P:=41164) coverW900k18h18 tollW900k18h18 gainW900k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
