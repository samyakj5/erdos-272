module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k19h19 : Mid.Policy := ⟨850, 899, 7, 5, 8130, 98595, false⟩

private theorem gainS850k19h19 : WorstPoint.Gram.checkGain true 19 50493 850 50 = true := by
  decide +kernel

private theorem tollS850k19h19 : WorstPoint.hitToll policyS850k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k19h19_0 : entry true policyS850k19h19 19 19 254000 122938 4 999 = true := by
  decide +kernel

private theorem partS850k19h19_1 : entry true policyS850k19h19 19 19 122938 92153 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_2 : entry true policyS850k19h19 19 19 92153 72440 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_3 : entry true policyS850k19h19 19 19 72440 61147 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_4 : entry true policyS850k19h19 19 19 61147 54527 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_5 : entry true policyS850k19h19 19 19 54527 50570 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_6 : entry true policyS850k19h19 19 19 50570 48096 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_7 : entry true policyS850k19h19 19 19 48096 46643 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_8 : entry true policyS850k19h19 19 19 46643 45623 5 999 = true := by
  decide +kernel

private theorem partS850k19h19_9 : entry true policyS850k19h19 19 19 45623 44410 5 0 = true := by
  decide +kernel

private theorem partS850k19h19_10 : entry true policyS850k19h19 19 19 44410 42355 5 0 = true := by
  decide +kernel

private theorem partS850k19h19_11 : entry true policyS850k19h19 19 19 42355 38787 5 0 = true := by
  decide +kernel

private theorem partS850k19h19_12 : entry true policyS850k19h19 19 19 38787 32433 5 0 = true := by
  decide +kernel

private theorem partS850k19h19_13 : entry true policyS850k19h19 19 19 32433 20736 5 0 = true := by
  decide +kernel

private theorem partS850k19h19_14 : entry true policyS850k19h19 19 19 20736 0 4 0 = true := by
  decide +kernel

private theorem coverS850k19h19 : Covers true policyS850k19h19 19 19 :=
  ChainAt.cons partS850k19h19_0 (ChainAt.cons partS850k19h19_1 (ChainAt.cons partS850k19h19_2 (ChainAt.cons partS850k19h19_3 (ChainAt.cons partS850k19h19_4 (ChainAt.cons partS850k19h19_5 (ChainAt.cons partS850k19h19_6 (ChainAt.cons partS850k19h19_7 (ChainAt.cons partS850k19h19_8 (ChainAt.cons partS850k19h19_9 (ChainAt.cons partS850k19h19_10 (ChainAt.cons partS850k19h19_11 (ChainAt.cons partS850k19h19_12 (ChainAt.cons partS850k19h19_13 (ChainAt.endAt partS850k19h19_14))))))))))))))

theorem rangeS850k19h19 : Section true 850 899 19 19 :=
  section_of (p:=8130) (u:=98595) (P:=50493) coverS850k19h19 tollS850k19h19 gainS850k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
