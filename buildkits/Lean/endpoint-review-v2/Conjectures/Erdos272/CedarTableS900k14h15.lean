module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 14 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k14h15 : Mid.Policy := ⟨900, 999, 8, 5, 6821, 93745, false⟩

private theorem gainS900k14h15 : WorstPoint.Gram.checkGain true 14 36153 900 100 = true := by
  decide +kernel

private theorem tollS900k14h15 : WorstPoint.hitToll policyS900k14h15 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k14h15_0 : entry true policyS900k14h15 14 15 254000 120070 2 1 = true := by
  decide +kernel

private theorem partS900k14h15_1 : entry true policyS900k14h15 14 15 120070 101942 2 1 = true := by
  decide +kernel

private theorem partS900k14h15_2 : entry true policyS900k14h15 14 15 101942 69794 3 999 = true := by
  decide +kernel

private theorem partS900k14h15_3 : entry true policyS900k14h15 14 15 69794 51471 3 999 = true := by
  decide +kernel

private theorem partS900k14h15_4 : entry true policyS900k14h15 14 15 51471 40841 4 999 = true := by
  decide +kernel

private theorem partS900k14h15_5 : entry true policyS900k14h15 14 15 40841 32520 4 999 = true := by
  decide +kernel

private theorem partS900k14h15_6 : entry true policyS900k14h15 14 15 32520 25763 4 999 = true := by
  decide +kernel

private theorem partS900k14h15_7 : entry true policyS900k14h15 14 15 25763 19990 4 999 = true := by
  decide +kernel

private theorem partS900k14h15_8 : entry true policyS900k14h15 14 15 19990 13278 4 999 = true := by
  decide +kernel

private theorem partS900k14h15_9 : entry true policyS900k14h15 14 15 13278 3896 4 999 = true := by
  decide +kernel

private theorem partS900k14h15_10 : entry true policyS900k14h15 14 15 3896 0 2 0 = true := by
  decide +kernel

private theorem coverS900k14h15 : Covers true policyS900k14h15 14 15 :=
  ChainAt.cons partS900k14h15_0 (ChainAt.cons partS900k14h15_1 (ChainAt.cons partS900k14h15_2 (ChainAt.cons partS900k14h15_3 (ChainAt.cons partS900k14h15_4 (ChainAt.cons partS900k14h15_5 (ChainAt.cons partS900k14h15_6 (ChainAt.cons partS900k14h15_7 (ChainAt.cons partS900k14h15_8 (ChainAt.cons partS900k14h15_9 (ChainAt.endAt partS900k14h15_10))))))))))

theorem rangeS900k14h15 : Section true 900 999 14 15 :=
  section_of (p:=6821) (u:=93745) (P:=36153) coverS900k14h15 tollS900k14h15 gainS900k14h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
