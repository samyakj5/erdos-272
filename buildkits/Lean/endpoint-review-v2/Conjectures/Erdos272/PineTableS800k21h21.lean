module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS800k21h21 : Mid.Policy := ⟨800, 849, 3, 2, 9147, 100710, false⟩

private theorem gainS800k21h21 : WorstPoint.Gram.checkGain true 21 55156 800 50 = true := by
  decide +kernel

private theorem tollS800k21h21 : WorstPoint.hitToll policyS800k21h21 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS800k21h21_0 : entry true policyS800k21h21 21 21 254000 137684 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_1 : entry true policyS800k21h21 21 21 137684 119295 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_2 : entry true policyS800k21h21 21 21 119295 105128 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_3 : entry true policyS800k21h21 21 21 105128 95154 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_4 : entry true policyS800k21h21 21 21 95154 89858 6 1999 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_5 : entry true policyS800k21h21 21 21 89858 85674 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_6 : entry true policyS800k21h21 21 21 85674 80029 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_7 : entry true policyS800k21h21 21 21 80029 72359 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_8 : entry true policyS800k21h21 21 21 72359 61705 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_9 : entry true policyS800k21h21 21 21 61705 46917 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_10 : entry true policyS800k21h21 21 21 46917 25076 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS800k21h21_11 : entry true policyS800k21h21 21 21 25076 0 3 1000 0 1000000 = true := by
  decide +kernel

private theorem coverS800k21h21 : Covers true policyS800k21h21 21 21 :=
  ChainAt.cons partS800k21h21_0 (ChainAt.cons partS800k21h21_1 (ChainAt.cons partS800k21h21_2 (ChainAt.cons partS800k21h21_3 (ChainAt.cons partS800k21h21_4 (ChainAt.cons partS800k21h21_5 (ChainAt.cons partS800k21h21_6 (ChainAt.cons partS800k21h21_7 (ChainAt.cons partS800k21h21_8 (ChainAt.cons partS800k21h21_9 (ChainAt.cons partS800k21h21_10 (ChainAt.endAt partS800k21h21_11)))))))))))

theorem rangeS800k21h21 : Section true 800 849 21 21 :=
  section_of (p:=9147) (u:=100710) (P:=55156) coverS800k21h21 tollS800k21h21 gainS800k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
