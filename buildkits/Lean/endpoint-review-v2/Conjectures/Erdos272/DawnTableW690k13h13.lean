module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 702, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW690k13h13 : Mid.Policy := ⟨690, 702, 8, 5, 7564, 93959, false⟩

private theorem gainW690k13h13 : WorstPoint.Gram.checkGain false 13 27549 690 13 = true := by
  decide +kernel

private theorem tollW690k13h13 : WorstPoint.hitToll policyW690k13h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW690k13h13_0 : entry false policyW690k13h13 13 13 254000 112864 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_1 : entry false policyW690k13h13 13 13 112864 80846 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_2 : entry false policyW690k13h13 13 13 80846 62890 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_3 : entry false policyW690k13h13 13 13 62890 50505 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_4 : entry false policyW690k13h13 13 13 50505 42113 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_5 : entry false policyW690k13h13 13 13 42113 36275 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_6 : entry false policyW690k13h13 13 13 36275 32040 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_7 : entry false policyW690k13h13 13 13 32040 28903 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_8 : entry false policyW690k13h13 13 13 28903 26598 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_9 : entry false policyW690k13h13 13 13 26598 24921 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_10 : entry false policyW690k13h13 13 13 24921 23587 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_11 : entry false policyW690k13h13 13 13 23587 22676 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_12 : entry false policyW690k13h13 13 13 22676 22089 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_13 : entry false policyW690k13h13 13 13 22089 20814 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_14 : entry false policyW690k13h13 13 13 20814 18988 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_15 : entry false policyW690k13h13 13 13 18988 17642 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_16 : entry false policyW690k13h13 13 13 17642 16665 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_17 : entry false policyW690k13h13 13 13 16665 14119 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_18 : entry false policyW690k13h13 13 13 14119 11980 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_19 : entry false policyW690k13h13 13 13 11980 8169 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW690k13h13_20 : entry false policyW690k13h13 13 13 8169 0 4 999 0 1000000 = true := by
  decide +kernel

private theorem chainW690k13h13_13 : ChainAt false policyW690k13h13 13 13 22089 0 1000000 :=
  ChainAt.cons partW690k13h13_13 (ChainAt.cons partW690k13h13_14 (ChainAt.cons partW690k13h13_15 (ChainAt.cons partW690k13h13_16 (ChainAt.cons partW690k13h13_17 (ChainAt.cons partW690k13h13_18 (ChainAt.cons partW690k13h13_19 (ChainAt.endAt partW690k13h13_20)))))))

private theorem coverW690k13h13 : Covers false policyW690k13h13 13 13 :=
  ChainAt.cons partW690k13h13_0 (ChainAt.cons partW690k13h13_1 (ChainAt.cons partW690k13h13_2 (ChainAt.cons partW690k13h13_3 (ChainAt.cons partW690k13h13_4 (ChainAt.cons partW690k13h13_5 (ChainAt.cons partW690k13h13_6 (ChainAt.cons partW690k13h13_7 (ChainAt.cons partW690k13h13_8 (ChainAt.cons partW690k13h13_9 (ChainAt.cons partW690k13h13_10 (ChainAt.cons partW690k13h13_11 (ChainAt.cons partW690k13h13_12 (chainW690k13h13_13)))))))))))))

theorem rangeW690k13h13 : Section false 690 702 13 13 :=
  section_of (p:=7564) (u:=93959) (P:=27549) coverW690k13h13 tollW690k13h13 gainW690k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
