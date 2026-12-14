module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 874, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k17h17 : Mid.Policy := ⟨850, 874, 7, 5, 7327, 95625, false⟩

private theorem gainW850k17h17 : WorstPoint.Gram.checkGain false 17 38852 850 25 = true := by
  decide +kernel

private theorem tollW850k17h17 : WorstPoint.hitToll policyW850k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k17h17_0 : entry false policyW850k17h17 17 17 254000 116488 3 999 = true := by
  decide +kernel

private theorem partW850k17h17_1 : entry false policyW850k17h17 17 17 116488 80668 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_2 : entry false policyW850k17h17 17 17 80668 59160 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_3 : entry false policyW850k17h17 17 17 59160 46231 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_4 : entry false policyW850k17h17 17 17 46231 38592 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_5 : entry false policyW850k17h17 17 17 38592 33638 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_6 : entry false policyW850k17h17 17 17 33638 30482 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_7 : entry false policyW850k17h17 17 17 30482 28143 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_8 : entry false policyW850k17h17 17 17 28143 26676 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_9 : entry false policyW850k17h17 17 17 26676 24759 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_10 : entry false policyW850k17h17 17 17 24759 23566 4 999 = true := by
  decide +kernel

private theorem partW850k17h17_11 : entry false policyW850k17h17 17 17 23566 22846 5 999 = true := by
  decide +kernel

private theorem partW850k17h17_12 : entry false policyW850k17h17 17 17 22846 21680 5 999 = true := by
  decide +kernel

private theorem partW850k17h17_13 : entry false policyW850k17h17 17 17 21680 19809 5 999 = true := by
  decide +kernel

private theorem partW850k17h17_14 : entry false policyW850k17h17 17 17 19809 15438 4 0 = true := by
  decide +kernel

private theorem partW850k17h17_15 : entry false policyW850k17h17 17 17 15438 2204 4 0 = true := by
  decide +kernel

private theorem partW850k17h17_16 : entry false policyW850k17h17 17 17 2204 0 1 1 = true := by
  decide +kernel

private theorem coverW850k17h17 : Covers false policyW850k17h17 17 17 :=
  ChainAt.cons partW850k17h17_0 (ChainAt.cons partW850k17h17_1 (ChainAt.cons partW850k17h17_2 (ChainAt.cons partW850k17h17_3 (ChainAt.cons partW850k17h17_4 (ChainAt.cons partW850k17h17_5 (ChainAt.cons partW850k17h17_6 (ChainAt.cons partW850k17h17_7 (ChainAt.cons partW850k17h17_8 (ChainAt.cons partW850k17h17_9 (ChainAt.cons partW850k17h17_10 (ChainAt.cons partW850k17h17_11 (ChainAt.cons partW850k17h17_12 (ChainAt.cons partW850k17h17_13 (ChainAt.cons partW850k17h17_14 (ChainAt.cons partW850k17h17_15 (ChainAt.endAt partW850k17h17_16))))))))))))))))

theorem rangeW850k17h17 : Section false 850 874 17 17 :=
  section_of (p:=7327) (u:=95625) (P:=38852) coverW850k17h17 tollW850k17h17 gainW850k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
