module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 12 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k12h13 : Mid.Policy := ⟨900, 999, 8, 5, 6035, 91290, false⟩

private theorem gainW900k12h13 : WorstPoint.Gram.checkGain false 12 26340 900 100 = true := by
  decide +kernel

private theorem tollW900k12h13 : WorstPoint.hitToll policyW900k12h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k12h13_0 : entry false policyW900k12h13 12 13 254000 90933 1 1 = true := by
  decide +kernel

private theorem partW900k12h13_1 : entry false policyW900k12h13 12 13 90933 55454 2 999 = true := by
  decide +kernel

private theorem partW900k12h13_2 : entry false policyW900k12h13 12 13 55454 38313 2 999 = true := by
  decide +kernel

private theorem partW900k12h13_3 : entry false policyW900k12h13 12 13 38313 26717 3 999 = true := by
  decide +kernel

private theorem partW900k12h13_4 : entry false policyW900k12h13 12 13 26717 17549 3 999 = true := by
  decide +kernel

private theorem partW900k12h13_5 : entry false policyW900k12h13 12 13 17549 7136 3 999 = true := by
  decide +kernel

private theorem partW900k12h13_6 : entry false policyW900k12h13 12 13 7136 0 3 999 = true := by
  decide +kernel

private theorem coverW900k12h13 : Covers false policyW900k12h13 12 13 :=
  ChainAt.cons partW900k12h13_0 (ChainAt.cons partW900k12h13_1 (ChainAt.cons partW900k12h13_2 (ChainAt.cons partW900k12h13_3 (ChainAt.cons partW900k12h13_4 (ChainAt.cons partW900k12h13_5 (ChainAt.endAt partW900k12h13_6))))))

theorem rangeW900k12h13 : Section false 900 999 12 13 :=
  section_of (p:=6035) (u:=91290) (P:=26340) coverW900k12h13 tollW900k12h13 gainW900k12h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
