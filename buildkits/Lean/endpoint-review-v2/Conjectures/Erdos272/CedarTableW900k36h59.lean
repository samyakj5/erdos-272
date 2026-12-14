module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 36 to 59. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k36h59 : Mid.Policy := ⟨900, 999, 8, 5, 12787, 100273, false⟩

private theorem gainW900k36h59 : WorstPoint.Gram.checkGain false 36 62235 900 100 = true := by
  decide +kernel

private theorem tollW900k36h59 : WorstPoint.hitToll policyW900k36h59 59 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k36h59_0 : entry false policyW900k36h59 36 59 254000 84530 7 0 = true := by
  decide +kernel

private theorem partW900k36h59_1 : entry false policyW900k36h59 36 59 84530 7665 6 0 = true := by
  decide +kernel

private theorem partW900k36h59_2 : entry false policyW900k36h59 36 59 7665 0 1 1 = true := by
  decide +kernel

private theorem coverW900k36h59 : Covers false policyW900k36h59 36 59 :=
  ChainAt.cons partW900k36h59_0 (ChainAt.cons partW900k36h59_1 (ChainAt.endAt partW900k36h59_2))

theorem rangeW900k36h59 : Section false 900 999 36 59 :=
  section_of (p:=12787) (u:=100273) (P:=62235) coverW900k36h59 tollW900k36h59 gainW900k36h59
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
