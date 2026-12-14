module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k21h21 : Mid.Policy := ⟨900, 949, 8, 5, 8128, 99400, false⟩

private theorem gainS900k21h21 : WorstPoint.Gram.checkGain true 21 56067 900 50 = true := by
  decide +kernel

private theorem tollS900k21h21 : WorstPoint.hitToll policyS900k21h21 22 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k21h21_0 : entry true policyS900k21h21 21 21 254000 137375 5 1 = true := by
  decide +kernel

private theorem partS900k21h21_1 : entry true policyS900k21h21 21 21 137375 120292 5 1 = true := by
  decide +kernel

private theorem partS900k21h21_2 : entry true policyS900k21h21 21 21 120292 107302 5 1 = true := by
  decide +kernel

private theorem partS900k21h21_3 : entry true policyS900k21h21 21 21 107302 84213 5 999 = true := by
  decide +kernel

private theorem partS900k21h21_4 : entry true policyS900k21h21 21 21 84213 72926 5 999 = true := by
  decide +kernel

private theorem partS900k21h21_5 : entry true policyS900k21h21 21 21 72926 66491 6 999 = true := by
  decide +kernel

private theorem partS900k21h21_6 : entry true policyS900k21h21 21 21 66491 59034 5 0 = true := by
  decide +kernel

private theorem partS900k21h21_7 : entry true policyS900k21h21 21 21 59034 48194 5 0 = true := by
  decide +kernel

private theorem partS900k21h21_8 : entry true policyS900k21h21 21 21 48194 31937 5 0 = true := by
  decide +kernel

private theorem partS900k21h21_9 : entry true policyS900k21h21 21 21 31937 5490 5 0 = true := by
  decide +kernel

private theorem partS900k21h21_10 : entry true policyS900k21h21 21 21 5490 0 1 1 = true := by
  decide +kernel

private theorem coverS900k21h21 : Covers true policyS900k21h21 21 21 :=
  ChainAt.cons partS900k21h21_0 (ChainAt.cons partS900k21h21_1 (ChainAt.cons partS900k21h21_2 (ChainAt.cons partS900k21h21_3 (ChainAt.cons partS900k21h21_4 (ChainAt.cons partS900k21h21_5 (ChainAt.cons partS900k21h21_6 (ChainAt.cons partS900k21h21_7 (ChainAt.cons partS900k21h21_8 (ChainAt.cons partS900k21h21_9 (ChainAt.endAt partS900k21h21_10))))))))))

theorem rangeS900k21h21 : Section true 900 949 21 21 :=
  section_of (p:=8128) (u:=99400) (P:=56067) coverS900k21h21 tollS900k21h21 gainS900k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
