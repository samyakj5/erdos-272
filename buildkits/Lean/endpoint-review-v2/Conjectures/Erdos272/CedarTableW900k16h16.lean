module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k16h16 : Mid.Policy := ⟨900, 999, 8, 5, 6821, 93848, false⟩

private theorem gainW900k16h16 : WorstPoint.Gram.checkGain false 16 36563 900 100 = true := by
  decide +kernel

private theorem tollW900k16h16 : WorstPoint.hitToll policyW900k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k16h16_0 : entry false policyW900k16h16 16 16 254000 123587 2 999 = true := by
  decide +kernel

private theorem partW900k16h16_1 : entry false policyW900k16h16 16 16 123587 102767 3 999 = true := by
  decide +kernel

private theorem partW900k16h16_2 : entry false policyW900k16h16 16 16 102767 70334 3 999 = true := by
  decide +kernel

private theorem partW900k16h16_3 : entry false policyW900k16h16 16 16 70334 52505 4 999 = true := by
  decide +kernel

private theorem partW900k16h16_4 : entry false policyW900k16h16 16 16 52505 40443 4 999 = true := by
  decide +kernel

private theorem partW900k16h16_5 : entry false policyW900k16h16 16 16 40443 31834 4 999 = true := by
  decide +kernel

private theorem partW900k16h16_6 : entry false policyW900k16h16 16 16 31834 25281 4 999 = true := by
  decide +kernel

private theorem partW900k16h16_7 : entry false policyW900k16h16 16 16 25281 19682 4 999 = true := by
  decide +kernel

private theorem partW900k16h16_8 : entry false policyW900k16h16 16 16 19682 13438 4 999 = true := by
  decide +kernel

private theorem partW900k16h16_9 : entry false policyW900k16h16 16 16 13438 6005 4 999 = true := by
  decide +kernel

private theorem partW900k16h16_10 : entry false policyW900k16h16 16 16 6005 0 2 0 = true := by
  decide +kernel

private theorem coverW900k16h16 : Covers false policyW900k16h16 16 16 :=
  ChainAt.cons partW900k16h16_0 (ChainAt.cons partW900k16h16_1 (ChainAt.cons partW900k16h16_2 (ChainAt.cons partW900k16h16_3 (ChainAt.cons partW900k16h16_4 (ChainAt.cons partW900k16h16_5 (ChainAt.cons partW900k16h16_6 (ChainAt.cons partW900k16h16_7 (ChainAt.cons partW900k16h16_8 (ChainAt.cons partW900k16h16_9 (ChainAt.endAt partW900k16h16_10))))))))))

theorem rangeW900k16h16 : Section false 900 999 16 16 :=
  section_of (p:=6821) (u:=93848) (P:=36563) coverW900k16h16 tollW900k16h16 gainW900k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
