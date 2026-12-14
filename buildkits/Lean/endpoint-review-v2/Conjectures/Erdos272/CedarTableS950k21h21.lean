module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS950k21h21 : Mid.Policy := ⟨950, 999, 8, 5, 7697, 98865, false⟩

private theorem gainS950k21h21 : WorstPoint.Gram.checkGain true 21 56611 950 50 = true := by
  decide +kernel

private theorem tollS950k21h21 : WorstPoint.hitToll policyS950k21h21 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS950k21h21_0 : entry true policyS950k21h21 21 21 254000 131932 4 1 = true := by
  decide +kernel

private theorem partS950k21h21_1 : entry true policyS950k21h21 21 21 131932 112793 5 1 = true := by
  decide +kernel

private theorem partS950k21h21_2 : entry true policyS950k21h21 21 21 112793 94794 5 1 = true := by
  decide +kernel

private theorem partS950k21h21_3 : entry true policyS950k21h21 21 21 94794 71610 5 999 = true := by
  decide +kernel

private theorem partS950k21h21_4 : entry true policyS950k21h21 21 21 71610 59796 6 999 = true := by
  decide +kernel

private theorem partS950k21h21_5 : entry true policyS950k21h21 21 21 59796 50923 5 0 = true := by
  decide +kernel

private theorem partS950k21h21_6 : entry true policyS950k21h21 21 21 50923 37500 5 0 = true := by
  decide +kernel

private theorem partS950k21h21_7 : entry true policyS950k21h21 21 21 37500 16248 5 0 = true := by
  decide +kernel

private theorem partS950k21h21_8 : entry true policyS950k21h21 21 21 16248 0 2 0 = true := by
  decide +kernel

private theorem coverS950k21h21 : Covers true policyS950k21h21 21 21 :=
  ChainAt.cons partS950k21h21_0 (ChainAt.cons partS950k21h21_1 (ChainAt.cons partS950k21h21_2 (ChainAt.cons partS950k21h21_3 (ChainAt.cons partS950k21h21_4 (ChainAt.cons partS950k21h21_5 (ChainAt.cons partS950k21h21_6 (ChainAt.cons partS950k21h21_7 (ChainAt.endAt partS950k21h21_8))))))))

theorem rangeS950k21h21 : Section true 950 999 21 21 :=
  section_of (p:=7697) (u:=98865) (P:=56611) coverS950k21h21 tollS950k21h21 gainS950k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
