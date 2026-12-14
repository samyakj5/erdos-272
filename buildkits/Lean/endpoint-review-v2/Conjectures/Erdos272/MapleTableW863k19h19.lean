module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 863 to 874, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW863k19h19 : Mid.Policy := ⟨863, 874, 7, 5, 7708, 96868, false⟩

private theorem gainW863k19h19 : WorstPoint.Gram.checkGain false 19 43196 863 12 = true := by
  decide +kernel

private theorem tollW863k19h19 : WorstPoint.hitToll policyW863k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW863k19h19_0 : entry false policyW863k19h19 19 19 254000 119515 4 999 = true := by
  decide +kernel

private theorem partW863k19h19_1 : entry false policyW863k19h19 19 19 119515 87808 4 999 = true := by
  decide +kernel

private theorem partW863k19h19_2 : entry false policyW863k19h19 19 19 87808 69003 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_3 : entry false policyW863k19h19 19 19 69003 57776 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_4 : entry false policyW863k19h19 19 19 57776 50767 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_5 : entry false policyW863k19h19 19 19 50767 46362 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_6 : entry false policyW863k19h19 19 19 46362 43505 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_7 : entry false policyW863k19h19 19 19 43505 41469 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_8 : entry false policyW863k19h19 19 19 41469 40250 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_9 : entry false policyW863k19h19 19 19 40250 39491 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_10 : entry false policyW863k19h19 19 19 39491 38833 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_11 : entry false policyW863k19h19 19 19 38833 38463 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_12 : entry false policyW863k19h19 19 19 38463 38242 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_13 : entry false policyW863k19h19 19 19 38242 37940 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_14 : entry false policyW863k19h19 19 19 37940 37763 5 999 = true := by
  decide +kernel

private theorem partW863k19h19_15 : entry false policyW863k19h19 19 19 37763 37508 5 0 = true := by
  decide +kernel

private theorem partW863k19h19_16 : entry false policyW863k19h19 19 19 37508 37041 5 0 = true := by
  decide +kernel

private theorem partW863k19h19_17 : entry false policyW863k19h19 19 19 37041 36225 5 0 = true := by
  decide +kernel

private theorem partW863k19h19_18 : entry false policyW863k19h19 19 19 36225 34696 5 0 = true := by
  decide +kernel

private theorem partW863k19h19_19 : entry false policyW863k19h19 19 19 34696 31795 5 0 = true := by
  decide +kernel

private theorem partW863k19h19_20 : entry false policyW863k19h19 19 19 31795 25871 4 0 = true := by
  decide +kernel

private theorem partW863k19h19_21 : entry false policyW863k19h19 19 19 25871 12641 4 0 = true := by
  decide +kernel

private theorem partW863k19h19_22 : entry false policyW863k19h19 19 19 12641 0 2 0 = true := by
  decide +kernel

private theorem coverW863k19h19 : Covers false policyW863k19h19 19 19 :=
  ChainAt.cons partW863k19h19_0 (ChainAt.cons partW863k19h19_1 (ChainAt.cons partW863k19h19_2 (ChainAt.cons partW863k19h19_3 (ChainAt.cons partW863k19h19_4 (ChainAt.cons partW863k19h19_5 (ChainAt.cons partW863k19h19_6 (ChainAt.cons partW863k19h19_7 (ChainAt.cons partW863k19h19_8 (ChainAt.cons partW863k19h19_9 (ChainAt.cons partW863k19h19_10 (ChainAt.cons partW863k19h19_11 (ChainAt.cons partW863k19h19_12 (ChainAt.cons partW863k19h19_13 (ChainAt.cons partW863k19h19_14 (ChainAt.cons partW863k19h19_15 (ChainAt.cons partW863k19h19_16 (ChainAt.cons partW863k19h19_17 (ChainAt.cons partW863k19h19_18 (ChainAt.cons partW863k19h19_19 (ChainAt.cons partW863k19h19_20 (ChainAt.cons partW863k19h19_21 (ChainAt.endAt partW863k19h19_22))))))))))))))))))))))

theorem rangeW863k19h19 : Section false 863 874 19 19 :=
  section_of (p:=7708) (u:=96868) (P:=43196) coverW863k19h19 tollW863k19h19 gainW863k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
