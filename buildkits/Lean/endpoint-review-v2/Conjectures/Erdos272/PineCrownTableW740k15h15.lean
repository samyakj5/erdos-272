module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 799, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k15h15 : Mid.Policy := ⟨740, 799, 8, 5, 7988, 94578, false⟩

private theorem gainW740k15h15 : WorstPoint.Gram.checkGain false 15 32617 740 60 = true := by
  decide +kernel

private theorem tollW740k15h15 : WorstPoint.hitToll policyW740k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k15h15_0 : entry false policyW740k15h15 15 15 254000 131311 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_1 : entry false policyW740k15h15 15 15 131311 104508 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_2 : entry false policyW740k15h15 15 15 104508 82896 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_3 : entry false policyW740k15h15 15 15 82896 70380 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_4 : entry false policyW740k15h15 15 15 70380 57046 3 1074881 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_5 : entry false policyW740k15h15 15 15 57046 47177 4 958175 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_6 : entry false policyW740k15h15 15 15 47177 38201 4 871613 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_7 : entry false policyW740k15h15 15 15 38201 29969 4 784605 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_8 : entry false policyW740k15h15 15 15 29969 22066 4 695265 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_9 : entry false policyW740k15h15 15 15 22066 14197 4 596987 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_10 : entry false policyW740k15h15 15 15 14197 6303 4 479407 0 1000000 = true := by
  decide +kernel

private theorem partW740k15h15_11 : entry false policyW740k15h15 15 15 6303 0 2 320366 0 1000000 = true := by
  decide +kernel

private theorem coverW740k15h15 : Covers false policyW740k15h15 15 15 :=
  ChainAt.cons partW740k15h15_0 (ChainAt.cons partW740k15h15_1 (ChainAt.cons partW740k15h15_2 (ChainAt.cons partW740k15h15_3 (ChainAt.cons partW740k15h15_4 (ChainAt.cons partW740k15h15_5 (ChainAt.cons partW740k15h15_6 (ChainAt.cons partW740k15h15_7 (ChainAt.cons partW740k15h15_8 (ChainAt.cons partW740k15h15_9 (ChainAt.cons partW740k15h15_10 (ChainAt.endAt partW740k15h15_11)))))))))))

theorem rangeW740k15h15 : Section false 740 799 15 15 :=
  section_of (p:=7988) (u:=94578) (P:=32617) coverW740k15h15 tollW740k15h15 gainW740k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
