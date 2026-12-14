module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 9 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k9h11 : Mid.Policy := ⟨900, 999, 8, 5, 5320, 89147, false⟩

private theorem gainW900k9h11 : WorstPoint.Gram.checkGain false 9 17776 900 100 = true := by
  decide +kernel

private theorem tollW900k9h11 : WorstPoint.hitToll policyW900k9h11 11 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k9h11_0 : entry false policyW900k9h11 9 11 254000 40853 1 1 = true := by
  decide +kernel

private theorem partW900k9h11_1 : entry false policyW900k9h11 9 11 40853 26702 2 999 = true := by
  decide +kernel

private theorem partW900k9h11_2 : entry false policyW900k9h11 9 11 26702 16572 2 999 = true := by
  decide +kernel

private theorem partW900k9h11_3 : entry false policyW900k9h11 9 11 16572 6873 2 999 = true := by
  decide +kernel

private theorem partW900k9h11_4 : entry false policyW900k9h11 9 11 6873 0 2 999 = true := by
  decide +kernel

private theorem coverW900k9h11 : Covers false policyW900k9h11 9 11 :=
  ChainAt.cons partW900k9h11_0 (ChainAt.cons partW900k9h11_1 (ChainAt.cons partW900k9h11_2 (ChainAt.cons partW900k9h11_3 (ChainAt.endAt partW900k9h11_4))))

theorem rangeW900k9h11 : Section false 900 999 9 11 :=
  section_of (p:=5320) (u:=89147) (P:=17776) coverW900k9h11 tollW900k9h11 gainW900k9h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
