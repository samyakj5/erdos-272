module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 715 to 739, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW715k13h13 : Mid.Policy := ⟨715, 739, 8, 5, 7355, 93466, false⟩

private theorem gainW715k13h13 : WorstPoint.Gram.checkGain false 13 27272 715 25 = true := by
  decide +kernel

private theorem tollW715k13h13 : WorstPoint.hitToll policyW715k13h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW715k13h13_0 : entry false policyW715k13h13 13 13 254000 111607 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_1 : entry false policyW715k13h13 13 13 111607 77519 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_2 : entry false policyW715k13h13 13 13 77519 58853 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_3 : entry false policyW715k13h13 13 13 58853 45819 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_4 : entry false policyW715k13h13 13 13 45819 36741 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_5 : entry false policyW715k13h13 13 13 36741 30524 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_6 : entry false policyW715k13h13 13 13 30524 25934 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_7 : entry false policyW715k13h13 13 13 25934 22586 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_8 : entry false policyW715k13h13 13 13 22586 19431 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_9 : entry false policyW715k13h13 13 13 19431 15474 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_10 : entry false policyW715k13h13 13 13 15474 10687 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_11 : entry false policyW715k13h13 13 13 10687 2806 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW715k13h13_12 : entry false policyW715k13h13 13 13 2806 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW715k13h13 : Covers false policyW715k13h13 13 13 :=
  ChainAt.cons partW715k13h13_0 (ChainAt.cons partW715k13h13_1 (ChainAt.cons partW715k13h13_2 (ChainAt.cons partW715k13h13_3 (ChainAt.cons partW715k13h13_4 (ChainAt.cons partW715k13h13_5 (ChainAt.cons partW715k13h13_6 (ChainAt.cons partW715k13h13_7 (ChainAt.cons partW715k13h13_8 (ChainAt.cons partW715k13h13_9 (ChainAt.cons partW715k13h13_10 (ChainAt.cons partW715k13h13_11 (ChainAt.endAt partW715k13h13_12))))))))))))

theorem rangeW715k13h13 : Section false 715 739 13 13 :=
  section_of (p:=7355) (u:=93466) (P:=27272) coverW715k13h13 tollW715k13h13 gainW715k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
