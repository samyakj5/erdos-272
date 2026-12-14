module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 851, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k19h19 : Mid.Policy := ⟨850, 851, 7, 5, 7791, 97302, false⟩

private theorem gainW850k19h19 : WorstPoint.Gram.checkGain false 19 43674 850 2 = true := by
  decide +kernel

private theorem tollW850k19h19 : WorstPoint.hitToll policyW850k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k19h19_0 : entry false policyW850k19h19 19 19 254000 119298 4 999 = true := by
  decide +kernel

private theorem partW850k19h19_1 : entry false policyW850k19h19 19 19 119298 87992 4 999 = true := by
  decide +kernel

private theorem partW850k19h19_2 : entry false policyW850k19h19 19 19 87992 69363 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_3 : entry false policyW850k19h19 19 19 69363 58362 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_4 : entry false policyW850k19h19 19 19 58362 51698 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_5 : entry false policyW850k19h19 19 19 51698 47553 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_6 : entry false policyW850k19h19 19 19 47553 44897 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_7 : entry false policyW850k19h19 19 19 44897 43220 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_8 : entry false policyW850k19h19 19 19 43220 41995 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_9 : entry false policyW850k19h19 19 19 41995 41273 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_10 : entry false policyW850k19h19 19 19 41273 40850 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_11 : entry false policyW850k19h19 19 19 40850 40626 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_12 : entry false policyW850k19h19 19 19 40626 40483 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_13 : entry false policyW850k19h19 19 19 40483 40206 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_14 : entry false policyW850k19h19 19 19 40206 40029 5 999 = true := by
  decide +kernel

private theorem partW850k19h19_15 : entry false policyW850k19h19 19 19 40029 39875 5 0 = true := by
  decide +kernel

private theorem partW850k19h19_16 : entry false policyW850k19h19 19 19 39875 39612 5 0 = true := by
  decide +kernel

private theorem partW850k19h19_17 : entry false policyW850k19h19 19 19 39612 39135 5 0 = true := by
  decide +kernel

private theorem partW850k19h19_18 : entry false policyW850k19h19 19 19 39135 38144 5 0 = true := by
  decide +kernel

private theorem partW850k19h19_19 : entry false policyW850k19h19 19 19 38144 36381 5 0 = true := by
  decide +kernel

private theorem partW850k19h19_20 : entry false policyW850k19h19 19 19 36381 33163 5 0 = true := by
  decide +kernel

private theorem partW850k19h19_21 : entry false policyW850k19h19 19 19 33163 26791 4 0 = true := by
  decide +kernel

private theorem partW850k19h19_22 : entry false policyW850k19h19 19 19 26791 12971 4 0 = true := by
  decide +kernel

private theorem partW850k19h19_23 : entry false policyW850k19h19 19 19 12971 0 2 0 = true := by
  decide +kernel

private theorem coverW850k19h19 : Covers false policyW850k19h19 19 19 :=
  ChainAt.cons partW850k19h19_0 (ChainAt.cons partW850k19h19_1 (ChainAt.cons partW850k19h19_2 (ChainAt.cons partW850k19h19_3 (ChainAt.cons partW850k19h19_4 (ChainAt.cons partW850k19h19_5 (ChainAt.cons partW850k19h19_6 (ChainAt.cons partW850k19h19_7 (ChainAt.cons partW850k19h19_8 (ChainAt.cons partW850k19h19_9 (ChainAt.cons partW850k19h19_10 (ChainAt.cons partW850k19h19_11 (ChainAt.cons partW850k19h19_12 (ChainAt.cons partW850k19h19_13 (ChainAt.cons partW850k19h19_14 (ChainAt.cons partW850k19h19_15 (ChainAt.cons partW850k19h19_16 (ChainAt.cons partW850k19h19_17 (ChainAt.cons partW850k19h19_18 (ChainAt.cons partW850k19h19_19 (ChainAt.cons partW850k19h19_20 (ChainAt.cons partW850k19h19_21 (ChainAt.cons partW850k19h19_22 (ChainAt.endAt partW850k19h19_23)))))))))))))))))))))))

theorem rangeW850k19h19 : Section false 850 851 19 19 :=
  section_of (p:=7791) (u:=97302) (P:=43674) coverW850k19h19 tollW850k19h19 gainW850k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
