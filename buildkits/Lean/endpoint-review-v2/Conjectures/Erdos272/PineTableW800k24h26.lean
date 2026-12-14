module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k24h26 : Mid.Policy := ⟨800, 849, 3, 2, 9980, 99507, false⟩

private theorem gainW800k24h26 : WorstPoint.Gram.checkGain false 24 51070 800 50 = true := by
  decide +kernel

private theorem tollW800k24h26 : WorstPoint.hitToll policyW800k24h26 26 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k24h26_0 : entry false policyW800k24h26 24 26 254000 176880 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_1 : entry false policyW800k24h26 24 26 176880 166241 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_2 : entry false policyW800k24h26 24 26 166241 157817 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_3 : entry false policyW800k24h26 24 26 157817 150038 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_4 : entry false policyW800k24h26 24 26 150038 142684 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_5 : entry false policyW800k24h26 24 26 142684 135406 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_6 : entry false policyW800k24h26 24 26 135406 128228 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_7 : entry false policyW800k24h26 24 26 128228 121147 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_8 : entry false policyW800k24h26 24 26 121147 108236 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_9 : entry false policyW800k24h26 24 26 108236 90166 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_10 : entry false policyW800k24h26 24 26 90166 68492 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_11 : entry false policyW800k24h26 24 26 68492 41914 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_12 : entry false policyW800k24h26 24 26 41914 6795 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW800k24h26_13 : entry false policyW800k24h26 24 26 6795 0 2 1000 0 1000000 = true := by
  decide +kernel

private theorem coverW800k24h26 : Covers false policyW800k24h26 24 26 :=
  ChainAt.cons partW800k24h26_0 (ChainAt.cons partW800k24h26_1 (ChainAt.cons partW800k24h26_2 (ChainAt.cons partW800k24h26_3 (ChainAt.cons partW800k24h26_4 (ChainAt.cons partW800k24h26_5 (ChainAt.cons partW800k24h26_6 (ChainAt.cons partW800k24h26_7 (ChainAt.cons partW800k24h26_8 (ChainAt.cons partW800k24h26_9 (ChainAt.cons partW800k24h26_10 (ChainAt.cons partW800k24h26_11 (ChainAt.cons partW800k24h26_12 (ChainAt.endAt partW800k24h26_13)))))))))))))

theorem rangeW800k24h26 : Section false 800 849 24 26 :=
  section_of (p:=9980) (u:=99507) (P:=51070) coverW800k24h26 tollW800k24h26 gainW800k24h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
