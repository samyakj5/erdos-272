module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 703 to 714, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW703k13h13 : Mid.Policy := ⟨703, 714, 8, 5, 7415, 93897, false⟩

private theorem gainW703k13h13 : WorstPoint.Gram.checkGain false 13 27754 703 12 = true := by
  decide +kernel

private theorem tollW703k13h13 : WorstPoint.hitToll policyW703k13h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW703k13h13_0 : entry false policyW703k13h13 13 13 254000 111046 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_1 : entry false policyW703k13h13 13 13 111046 77935 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_2 : entry false policyW703k13h13 13 13 77935 59176 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_3 : entry false policyW703k13h13 13 13 59176 46303 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_4 : entry false policyW703k13h13 13 13 46303 37486 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_5 : entry false policyW703k13h13 13 13 37486 31064 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_6 : entry false policyW703k13h13 13 13 31064 26369 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_7 : entry false policyW703k13h13 13 13 26369 22908 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_8 : entry false policyW703k13h13 13 13 22908 20404 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_9 : entry false policyW703k13h13 13 13 20404 16899 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_10 : entry false policyW703k13h13 13 13 16899 14303 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_11 : entry false policyW703k13h13 13 13 14303 10410 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_12 : entry false policyW703k13h13 13 13 10410 2753 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW703k13h13_13 : entry false policyW703k13h13 13 13 2753 0 2 0 0 1000000 = true := by
  decide +kernel

private theorem coverW703k13h13 : Covers false policyW703k13h13 13 13 :=
  ChainAt.cons partW703k13h13_0 (ChainAt.cons partW703k13h13_1 (ChainAt.cons partW703k13h13_2 (ChainAt.cons partW703k13h13_3 (ChainAt.cons partW703k13h13_4 (ChainAt.cons partW703k13h13_5 (ChainAt.cons partW703k13h13_6 (ChainAt.cons partW703k13h13_7 (ChainAt.cons partW703k13h13_8 (ChainAt.cons partW703k13h13_9 (ChainAt.cons partW703k13h13_10 (ChainAt.cons partW703k13h13_11 (ChainAt.cons partW703k13h13_12 (ChainAt.endAt partW703k13h13_13)))))))))))))

theorem rangeW703k13h13 : Section false 703 714 13 13 :=
  section_of (p:=7415) (u:=93897) (P:=27754) coverW703k13h13 tollW703k13h13 gainW703k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
