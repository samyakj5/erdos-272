module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k18h18 : Mid.Policy := ⟨850, 899, 7, 5, 7953, 97812, false⟩

private theorem gainS850k18h18 : WorstPoint.Gram.checkGain true 18 47676 850 50 = true := by
  decide +kernel

private theorem tollS850k18h18 : WorstPoint.hitToll policyS850k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k18h18_0 : entry true policyS850k18h18 18 18 254000 118636 4 999 = true := by
  decide +kernel

private theorem partS850k18h18_1 : entry true policyS850k18h18 18 18 118636 84312 4 999 = true := by
  decide +kernel

private theorem partS850k18h18_2 : entry true policyS850k18h18 18 18 84312 65293 5 999 = true := by
  decide +kernel

private theorem partS850k18h18_3 : entry true policyS850k18h18 18 18 65293 53485 5 999 = true := by
  decide +kernel

private theorem partS850k18h18_4 : entry true policyS850k18h18 18 18 53485 45924 5 999 = true := by
  decide +kernel

private theorem partS850k18h18_5 : entry true policyS850k18h18 18 18 45924 40799 5 999 = true := by
  decide +kernel

private theorem partS850k18h18_6 : entry true policyS850k18h18 18 18 40799 37228 5 999 = true := by
  decide +kernel

private theorem partS850k18h18_7 : entry true policyS850k18h18 18 18 37228 34611 5 999 = true := by
  decide +kernel

private theorem partS850k18h18_8 : entry true policyS850k18h18 18 18 34611 33013 5 999 = true := by
  decide +kernel

private theorem partS850k18h18_9 : entry true policyS850k18h18 18 18 33013 30955 4 0 = true := by
  decide +kernel

private theorem partS850k18h18_10 : entry true policyS850k18h18 18 18 30955 26443 4 0 = true := by
  decide +kernel

private theorem partS850k18h18_11 : entry true policyS850k18h18 18 18 26443 16423 4 0 = true := by
  decide +kernel

private theorem partS850k18h18_12 : entry true policyS850k18h18 18 18 16423 0 3 0 = true := by
  decide +kernel

private theorem coverS850k18h18 : Covers true policyS850k18h18 18 18 :=
  ChainAt.cons partS850k18h18_0 (ChainAt.cons partS850k18h18_1 (ChainAt.cons partS850k18h18_2 (ChainAt.cons partS850k18h18_3 (ChainAt.cons partS850k18h18_4 (ChainAt.cons partS850k18h18_5 (ChainAt.cons partS850k18h18_6 (ChainAt.cons partS850k18h18_7 (ChainAt.cons partS850k18h18_8 (ChainAt.cons partS850k18h18_9 (ChainAt.cons partS850k18h18_10 (ChainAt.cons partS850k18h18_11 (ChainAt.endAt partS850k18h18_12))))))))))))

theorem rangeS850k18h18 : Section true 850 899 18 18 :=
  section_of (p:=7953) (u:=97812) (P:=47676) coverS850k18h18 tollS850k18h18 gainS850k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
