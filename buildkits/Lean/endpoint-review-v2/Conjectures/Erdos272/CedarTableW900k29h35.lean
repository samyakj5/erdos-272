module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 29 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k29h35 : Mid.Policy := ⟨900, 999, 8, 5, 10426, 99477, false⟩

private theorem gainW900k29h35 : WorstPoint.Gram.checkGain false 29 59057 900 100 = true := by
  decide +kernel

private theorem tollW900k29h35 : WorstPoint.hitToll policyW900k29h35 35 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k29h35_0 : entry false policyW900k29h35 29 35 254000 136001 7 0 = true := by
  decide +kernel

private theorem partW900k29h35_1 : entry false policyW900k29h35 29 35 136001 101428 6 0 = true := by
  decide +kernel

private theorem partW900k29h35_2 : entry false policyW900k29h35 29 35 101428 52840 6 0 = true := by
  decide +kernel

private theorem partW900k29h35_3 : entry false policyW900k29h35 29 35 52840 4565 6 0 = true := by
  decide +kernel

private theorem partW900k29h35_4 : entry false policyW900k29h35 29 35 4565 0 1 1 = true := by
  decide +kernel

private theorem coverW900k29h35 : Covers false policyW900k29h35 29 35 :=
  ChainAt.cons partW900k29h35_0 (ChainAt.cons partW900k29h35_1 (ChainAt.cons partW900k29h35_2 (ChainAt.cons partW900k29h35_3 (ChainAt.endAt partW900k29h35_4))))

theorem rangeW900k29h35 : Section false 900 999 29 35 :=
  section_of (p:=10426) (u:=99477) (P:=59057) coverW900k29h35 tollW900k29h35 gainW900k29h35
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
