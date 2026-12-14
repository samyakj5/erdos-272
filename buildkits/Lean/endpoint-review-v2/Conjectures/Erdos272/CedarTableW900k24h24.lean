module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 901, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW900k24h24 : Mid.Policy := ⟨900, 901, 8, 5, 8363, 99159, false⟩

private theorem gainW900k24h24 : WorstPoint.Gram.checkGain false 24 52626 900 2 = true := by
  decide +kernel

private theorem tollW900k24h24 : WorstPoint.hitToll policyW900k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW900k24h24_0 : entry false policyW900k24h24 24 24 254000 150876 5 999 = true := by
  decide +kernel

private theorem partW900k24h24_1 : entry false policyW900k24h24 24 24 150876 130899 6 999 = true := by
  decide +kernel

private theorem partW900k24h24_2 : entry false policyW900k24h24 24 24 130899 127722 6 999 = true := by
  decide +kernel

private theorem partW900k24h24_3 : entry false policyW900k24h24 24 24 127722 126638 6 0 = true := by
  decide +kernel

private theorem partW900k24h24_4 : entry false policyW900k24h24 24 24 126638 125712 6 0 = true := by
  decide +kernel

private theorem partW900k24h24_5 : entry false policyW900k24h24 24 24 125712 124836 6 0 = true := by
  decide +kernel

private theorem partW900k24h24_6 : entry false policyW900k24h24 24 24 124836 117353 6 0 = true := by
  decide +kernel

private theorem partW900k24h24_7 : entry false policyW900k24h24 24 24 117353 106591 6 0 = true := by
  decide +kernel

private theorem partW900k24h24_8 : entry false policyW900k24h24 24 24 106591 84687 6 0 = true := by
  decide +kernel

private theorem partW900k24h24_9 : entry false policyW900k24h24 24 24 84687 59709 6 0 = true := by
  decide +kernel

private theorem partW900k24h24_10 : entry false policyW900k24h24 24 24 59709 29435 5 0 = true := by
  decide +kernel

private theorem partW900k24h24_11 : entry false policyW900k24h24 24 24 29435 0 3 0 = true := by
  decide +kernel

private theorem coverW900k24h24 : Covers false policyW900k24h24 24 24 :=
  ChainAt.cons partW900k24h24_0 (ChainAt.cons partW900k24h24_1 (ChainAt.cons partW900k24h24_2 (ChainAt.cons partW900k24h24_3 (ChainAt.cons partW900k24h24_4 (ChainAt.cons partW900k24h24_5 (ChainAt.cons partW900k24h24_6 (ChainAt.cons partW900k24h24_7 (ChainAt.cons partW900k24h24_8 (ChainAt.cons partW900k24h24_9 (ChainAt.cons partW900k24h24_10 (ChainAt.endAt partW900k24h24_11)))))))))))

theorem rangeW900k24h24 : Section false 900 901 24 24 :=
  section_of (p:=8363) (u:=99159) (P:=52626) coverW900k24h24 tollW900k24h24 gainW900k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
