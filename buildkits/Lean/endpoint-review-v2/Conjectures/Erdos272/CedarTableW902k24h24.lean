module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 902 to 903, witness sizes 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW902k24h24 : Mid.Policy := ⟨902, 903, 8, 5, 8341, 99436, false⟩

private theorem gainW902k24h24 : WorstPoint.Gram.checkGain false 24 53734 902 2 = true := by
  decide +kernel

private theorem tollW902k24h24 : WorstPoint.hitToll policyW902k24h24 24 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW902k24h24_0 : entry false policyW902k24h24 24 24 254000 150290 5 999 = true := by
  decide +kernel

private theorem partW902k24h24_1 : entry false policyW902k24h24 24 24 150290 130536 6 999 = true := by
  decide +kernel

private theorem partW902k24h24_2 : entry false policyW902k24h24 24 24 130536 127350 6 999 = true := by
  decide +kernel

private theorem partW902k24h24_3 : entry false policyW902k24h24 24 24 127350 126467 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_4 : entry false policyW902k24h24 24 24 126467 125697 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_5 : entry false policyW902k24h24 24 24 125697 125107 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_6 : entry false policyW902k24h24 24 24 125107 124487 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_7 : entry false policyW902k24h24 24 24 124487 116703 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_8 : entry false policyW902k24h24 24 24 116703 105728 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_9 : entry false policyW902k24h24 24 24 105728 83660 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_10 : entry false policyW902k24h24 24 24 83660 58359 6 0 = true := by
  decide +kernel

private theorem partW902k24h24_11 : entry false policyW902k24h24 24 24 58359 27558 5 0 = true := by
  decide +kernel

private theorem partW902k24h24_12 : entry false policyW902k24h24 24 24 27558 0 3 0 = true := by
  decide +kernel

private theorem coverW902k24h24 : Covers false policyW902k24h24 24 24 :=
  ChainAt.cons partW902k24h24_0 (ChainAt.cons partW902k24h24_1 (ChainAt.cons partW902k24h24_2 (ChainAt.cons partW902k24h24_3 (ChainAt.cons partW902k24h24_4 (ChainAt.cons partW902k24h24_5 (ChainAt.cons partW902k24h24_6 (ChainAt.cons partW902k24h24_7 (ChainAt.cons partW902k24h24_8 (ChainAt.cons partW902k24h24_9 (ChainAt.cons partW902k24h24_10 (ChainAt.cons partW902k24h24_11 (ChainAt.endAt partW902k24h24_12))))))))))))

theorem rangeW902k24h24 : Section false 902 903 24 24 :=
  section_of (p:=8341) (u:=99436) (P:=53734) coverW902k24h24 tollW902k24h24 gainW902k24h24
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
