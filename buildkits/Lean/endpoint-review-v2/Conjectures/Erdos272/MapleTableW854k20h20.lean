module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 854 to 856, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW854k20h20 : Mid.Policy := ⟨854, 856, 7, 5, 7929, 97965, false⟩

private theorem gainW854k20h20 : WorstPoint.Gram.checkGain false 20 46171 854 3 = true := by
  decide +kernel

private theorem tollW854k20h20 : WorstPoint.hitToll policyW854k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW854k20h20_0 : entry false policyW854k20h20 20 20 254000 122510 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_1 : entry false policyW854k20h20 20 20 122510 93411 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_2 : entry false policyW854k20h20 20 20 93411 75345 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_3 : entry false policyW854k20h20 20 20 75345 65556 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_4 : entry false policyW854k20h20 20 20 65556 60142 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_5 : entry false policyW854k20h20 20 20 60142 57048 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_6 : entry false policyW854k20h20 20 20 57048 55147 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_7 : entry false policyW854k20h20 20 20 55147 54117 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_8 : entry false policyW854k20h20 20 20 54117 53433 5 999 = true := by
  decide +kernel

private theorem partW854k20h20_9 : entry false policyW854k20h20 20 20 53433 52611 5 0 = true := by
  decide +kernel

private theorem partW854k20h20_10 : entry false policyW854k20h20 20 20 52611 51339 5 0 = true := by
  decide +kernel

private theorem partW854k20h20_11 : entry false policyW854k20h20 20 20 51339 49293 5 0 = true := by
  decide +kernel

private theorem partW854k20h20_12 : entry false policyW854k20h20 20 20 49293 45806 5 0 = true := by
  decide +kernel

private theorem partW854k20h20_13 : entry false policyW854k20h20 20 20 45806 40055 5 0 = true := by
  decide +kernel

private theorem partW854k20h20_14 : entry false policyW854k20h20 20 20 40055 30290 5 0 = true := by
  decide +kernel

private theorem partW854k20h20_15 : entry false policyW854k20h20 20 20 30290 12476 5 0 = true := by
  decide +kernel

private theorem partW854k20h20_16 : entry false policyW854k20h20 20 20 12476 0 2 0 = true := by
  decide +kernel

private theorem coverW854k20h20 : Covers false policyW854k20h20 20 20 :=
  ChainAt.cons partW854k20h20_0 (ChainAt.cons partW854k20h20_1 (ChainAt.cons partW854k20h20_2 (ChainAt.cons partW854k20h20_3 (ChainAt.cons partW854k20h20_4 (ChainAt.cons partW854k20h20_5 (ChainAt.cons partW854k20h20_6 (ChainAt.cons partW854k20h20_7 (ChainAt.cons partW854k20h20_8 (ChainAt.cons partW854k20h20_9 (ChainAt.cons partW854k20h20_10 (ChainAt.cons partW854k20h20_11 (ChainAt.cons partW854k20h20_12 (ChainAt.cons partW854k20h20_13 (ChainAt.cons partW854k20h20_14 (ChainAt.cons partW854k20h20_15 (ChainAt.endAt partW854k20h20_16))))))))))))))))

theorem rangeW854k20h20 : Section false 854 856 20 20 :=
  section_of (p:=7929) (u:=97965) (P:=46171) coverW854k20h20 tollW854k20h20 gainW854k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
