module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k21h21 : Mid.Policy := ⟨850, 899, 7, 5, 8600, 100147, false⟩

private theorem gainS850k21h21 : WorstPoint.Gram.checkGain true 21 56076 850 50 = true := by
  decide +kernel

private theorem tollS850k21h21 : WorstPoint.hitToll policyS850k21h21 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k21h21_0 : entry true policyS850k21h21 21 21 254000 128122 5 999 = true := by
  decide +kernel

private theorem partS850k21h21_1 : entry true policyS850k21h21 21 21 128122 106362 5 999 = true := by
  decide +kernel

private theorem partS850k21h21_2 : entry true policyS850k21h21 21 21 106362 88399 5 999 = true := by
  decide +kernel

private theorem partS850k21h21_3 : entry true policyS850k21h21 21 21 88399 79211 6 999 = true := by
  decide +kernel

private theorem partS850k21h21_4 : entry true policyS850k21h21 21 21 79211 73901 6 999 = true := by
  decide +kernel

private theorem partS850k21h21_5 : entry true policyS850k21h21 21 21 73901 67173 5 0 = true := by
  decide +kernel

private theorem partS850k21h21_6 : entry true policyS850k21h21 21 21 67173 57674 5 0 = true := by
  decide +kernel

private theorem partS850k21h21_7 : entry true policyS850k21h21 21 21 57674 44116 5 0 = true := by
  decide +kernel

private theorem partS850k21h21_8 : entry true policyS850k21h21 21 21 44116 23968 5 0 = true := by
  decide +kernel

private theorem partS850k21h21_9 : entry true policyS850k21h21 21 21 23968 0 3 0 = true := by
  decide +kernel

private theorem coverS850k21h21 : Covers true policyS850k21h21 21 21 :=
  ChainAt.cons partS850k21h21_0 (ChainAt.cons partS850k21h21_1 (ChainAt.cons partS850k21h21_2 (ChainAt.cons partS850k21h21_3 (ChainAt.cons partS850k21h21_4 (ChainAt.cons partS850k21h21_5 (ChainAt.cons partS850k21h21_6 (ChainAt.cons partS850k21h21_7 (ChainAt.cons partS850k21h21_8 (ChainAt.endAt partS850k21h21_9)))))))))

theorem rangeS850k21h21 : Section true 850 899 21 21 :=
  section_of (p:=8600) (u:=100147) (P:=56076) coverS850k21h21 tollS850k21h21 gainS850k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
