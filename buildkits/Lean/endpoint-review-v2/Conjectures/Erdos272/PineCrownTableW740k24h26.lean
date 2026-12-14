module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k24h26 : Mid.Policy := ⟨740, 799, 8, 5, 10843, 99879, false⟩

private theorem gainW740k24h26 : WorstPoint.Gram.checkGain false 24 49558 740 60 = true := by
  decide +kernel

private theorem tollW740k24h26 : WorstPoint.hitToll policyW740k24h26 26 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k24h26_0 : entry false policyW740k24h26 24 26 254000 177141 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_1 : entry false policyW740k24h26 24 26 177141 166847 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_2 : entry false policyW740k24h26 24 26 166847 157495 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_3 : entry false policyW740k24h26 24 26 157495 148509 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_4 : entry false policyW740k24h26 24 26 148509 139701 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_5 : entry false policyW740k24h26 24 26 139701 131063 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_6 : entry false policyW740k24h26 24 26 131063 122417 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_7 : entry false policyW740k24h26 24 26 122417 108243 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_8 : entry false policyW740k24h26 24 26 108243 89749 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_9 : entry false policyW740k24h26 24 26 89749 67451 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_10 : entry false policyW740k24h26 24 26 67451 37518 5 1045964 0 1000000 = true := by
  decide +kernel

private theorem partW740k24h26_11 : entry false policyW740k24h26 24 26 37518 0 4 777584 0 1000000 = true := by
  decide +kernel

private theorem coverW740k24h26 : Covers false policyW740k24h26 24 26 :=
  ChainAt.cons partW740k24h26_0 (ChainAt.cons partW740k24h26_1 (ChainAt.cons partW740k24h26_2 (ChainAt.cons partW740k24h26_3 (ChainAt.cons partW740k24h26_4 (ChainAt.cons partW740k24h26_5 (ChainAt.cons partW740k24h26_6 (ChainAt.cons partW740k24h26_7 (ChainAt.cons partW740k24h26_8 (ChainAt.cons partW740k24h26_9 (ChainAt.cons partW740k24h26_10 (ChainAt.endAt partW740k24h26_11)))))))))))

theorem rangeW740k24h26 : Section false 740 799 24 26 :=
  section_of (p:=10843) (u:=99879) (P:=49558) coverW740k24h26 tollW740k24h26 gainW740k24h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
