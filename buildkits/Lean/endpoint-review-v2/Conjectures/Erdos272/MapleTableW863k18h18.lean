module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 863 to 874, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW863k18h18 : Mid.Policy := ⟨863, 874, 7, 5, 7340, 96260, false⟩

private theorem gainW863k18h18 : WorstPoint.Gram.checkGain false 18 41072 863 12 = true := by
  decide +kernel

private theorem tollW863k18h18 : WorstPoint.hitToll policyW863k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW863k18h18_0 : entry false policyW863k18h18 18 18 254000 116384 4 999 = true := by
  decide +kernel

private theorem partW863k18h18_1 : entry false policyW863k18h18 18 18 116384 81206 4 999 = true := by
  decide +kernel

private theorem partW863k18h18_2 : entry false policyW863k18h18 18 18 81206 61426 4 999 = true := by
  decide +kernel

private theorem partW863k18h18_3 : entry false policyW863k18h18 18 18 61426 50433 5 999 = true := by
  decide +kernel

private theorem partW863k18h18_4 : entry false policyW863k18h18 18 18 50433 42925 5 999 = true := by
  decide +kernel

private theorem partW863k18h18_5 : entry false policyW863k18h18 18 18 42925 37618 5 999 = true := by
  decide +kernel

private theorem partW863k18h18_6 : entry false policyW863k18h18 18 18 37618 33581 5 999 = true := by
  decide +kernel

private theorem partW863k18h18_7 : entry false policyW863k18h18 18 18 33581 30439 5 999 = true := by
  decide +kernel

private theorem partW863k18h18_8 : entry false policyW863k18h18 18 18 30439 27928 5 999 = true := by
  decide +kernel

private theorem partW863k18h18_9 : entry false policyW863k18h18 18 18 27928 25947 5 999 = true := by
  decide +kernel

private theorem partW863k18h18_10 : entry false policyW863k18h18 18 18 25947 21804 4 0 = true := by
  decide +kernel

private theorem partW863k18h18_11 : entry false policyW863k18h18 18 18 21804 10629 4 0 = true := by
  decide +kernel

private theorem partW863k18h18_12 : entry false policyW863k18h18 18 18 10629 0 2 0 = true := by
  decide +kernel

private theorem coverW863k18h18 : Covers false policyW863k18h18 18 18 :=
  ChainAt.cons partW863k18h18_0 (ChainAt.cons partW863k18h18_1 (ChainAt.cons partW863k18h18_2 (ChainAt.cons partW863k18h18_3 (ChainAt.cons partW863k18h18_4 (ChainAt.cons partW863k18h18_5 (ChainAt.cons partW863k18h18_6 (ChainAt.cons partW863k18h18_7 (ChainAt.cons partW863k18h18_8 (ChainAt.cons partW863k18h18_9 (ChainAt.cons partW863k18h18_10 (ChainAt.cons partW863k18h18_11 (ChainAt.endAt partW863k18h18_12))))))))))))

theorem rangeW863k18h18 : Section false 863 874 18 18 :=
  section_of (p:=7340) (u:=96260) (P:=41072) coverW863k18h18 tollW863k18h18 gainW863k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
