module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k17h17 : Mid.Policy := ⟨850, 899, 7, 5, 7578, 97024, false⟩

private theorem gainS850k17h17 : WorstPoint.Gram.checkGain true 17 44845 850 50 = true := by
  decide +kernel

private theorem tollS850k17h17 : WorstPoint.hitToll policyS850k17h17 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k17h17_0 : entry true policyS850k17h17 17 17 254000 116378 4 999 = true := by
  decide +kernel

private theorem partS850k17h17_1 : entry true policyS850k17h17 17 17 116378 78682 4 999 = true := by
  decide +kernel

private theorem partS850k17h17_2 : entry true policyS850k17h17 17 17 78682 57005 4 999 = true := by
  decide +kernel

private theorem partS850k17h17_3 : entry true policyS850k17h17 17 17 57005 44955 4 999 = true := by
  decide +kernel

private theorem partS850k17h17_4 : entry true policyS850k17h17 17 17 44955 36673 5 999 = true := by
  decide +kernel

private theorem partS850k17h17_5 : entry true policyS850k17h17 17 17 36673 30375 5 999 = true := by
  decide +kernel

private theorem partS850k17h17_6 : entry true policyS850k17h17 17 17 30375 25432 5 999 = true := by
  decide +kernel

private theorem partS850k17h17_7 : entry true policyS850k17h17 17 17 25432 20649 5 999 = true := by
  decide +kernel

private theorem partS850k17h17_8 : entry true policyS850k17h17 17 17 20649 9900 4 0 = true := by
  decide +kernel

private theorem partS850k17h17_9 : entry true policyS850k17h17 17 17 9900 0 2 0 = true := by
  decide +kernel

private theorem coverS850k17h17 : Covers true policyS850k17h17 17 17 :=
  ChainAt.cons partS850k17h17_0 (ChainAt.cons partS850k17h17_1 (ChainAt.cons partS850k17h17_2 (ChainAt.cons partS850k17h17_3 (ChainAt.cons partS850k17h17_4 (ChainAt.cons partS850k17h17_5 (ChainAt.cons partS850k17h17_6 (ChainAt.cons partS850k17h17_7 (ChainAt.cons partS850k17h17_8 (ChainAt.endAt partS850k17h17_9)))))))))

theorem rangeS850k17h17 : Section true 850 899 17 17 :=
  section_of (p:=7578) (u:=97024) (P:=44845) coverS850k17h17 tollS850k17h17 gainS850k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
