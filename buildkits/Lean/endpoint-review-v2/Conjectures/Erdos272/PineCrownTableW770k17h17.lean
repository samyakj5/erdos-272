module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 799, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW770k17h17 : Mid.Policy := ⟨770, 799, 8, 5, 8111, 96182, false⟩

private theorem gainW770k17h17 : WorstPoint.Gram.checkGain false 17 37744 770 30 = true := by
  decide +kernel

private theorem tollW770k17h17 : WorstPoint.hitToll policyW770k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW770k17h17_0 : entry false policyW770k17h17 17 17 254000 131415 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_1 : entry false policyW770k17h17 17 17 131415 106336 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_2 : entry false policyW770k17h17 17 17 106336 85448 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_3 : entry false policyW770k17h17 17 17 85448 72934 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_4 : entry false policyW770k17h17 17 17 72934 61612 4 1103077 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_5 : entry false policyW770k17h17 17 17 61612 52949 4 995673 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_6 : entry false policyW770k17h17 17 17 52949 46844 4 923227 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_7 : entry false policyW770k17h17 17 17 46844 42390 4 868541 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_8 : entry false policyW770k17h17 17 17 42390 39146 4 826355 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_9 : entry false policyW770k17h17 17 17 39146 36802 4 794215 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_10 : entry false policyW770k17h17 17 17 36802 34851 5 770155 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_11 : entry false policyW770k17h17 17 17 34851 32737 5 749539 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_12 : entry false policyW770k17h17 17 17 32737 30538 5 726537 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_13 : entry false policyW770k17h17 17 17 30538 28195 5 701807 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_14 : entry false policyW770k17h17 17 17 28195 25565 5 674457 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_15 : entry false policyW770k17h17 17 17 25565 21181 4 642364 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_16 : entry false policyW770k17h17 17 17 21181 9832 4 584948 0 1000000 = true := by
  decide +kernel

private theorem partW770k17h17_17 : entry false policyW770k17h17 17 17 9832 0 2 399426 0 1000000 = true := by
  decide +kernel

private theorem chainW770k17h17_13 : ChainAt false policyW770k17h17 17 17 30538 0 1000000 :=
  ChainAt.cons partW770k17h17_13 (ChainAt.cons partW770k17h17_14 (ChainAt.cons partW770k17h17_15 (ChainAt.cons partW770k17h17_16 (ChainAt.endAt partW770k17h17_17))))

private theorem coverW770k17h17 : Covers false policyW770k17h17 17 17 :=
  ChainAt.cons partW770k17h17_0 (ChainAt.cons partW770k17h17_1 (ChainAt.cons partW770k17h17_2 (ChainAt.cons partW770k17h17_3 (ChainAt.cons partW770k17h17_4 (ChainAt.cons partW770k17h17_5 (ChainAt.cons partW770k17h17_6 (ChainAt.cons partW770k17h17_7 (ChainAt.cons partW770k17h17_8 (ChainAt.cons partW770k17h17_9 (ChainAt.cons partW770k17h17_10 (ChainAt.cons partW770k17h17_11 (ChainAt.cons partW770k17h17_12 (chainW770k17h17_13)))))))))))))

theorem rangeW770k17h17 : Section false 770 799 17 17 :=
  section_of (p:=8111) (u:=96182) (P:=37744) coverW770k17h17 tollW770k17h17 gainW770k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
