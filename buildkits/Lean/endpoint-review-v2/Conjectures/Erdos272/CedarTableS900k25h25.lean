module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k25h25 : Mid.Policy := ⟨900, 999, 8, 5, 9031, 101493, false⟩

private theorem gainS900k25h25 : WorstPoint.Gram.checkGain true 25 67114 900 100 = true := by
  decide +kernel

private theorem tollS900k25h25 : WorstPoint.hitToll policyS900k25h25 26 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k25h25_0 : entry true policyS900k25h25 25 25 254000 150556 6 1 = true := by
  decide +kernel

private theorem partS900k25h25_1 : entry true policyS900k25h25 25 25 150556 137631 6 0 = true := by
  decide +kernel

private theorem partS900k25h25_2 : entry true policyS900k25h25 25 25 137631 127549 6 0 = true := by
  decide +kernel

private theorem partS900k25h25_3 : entry true policyS900k25h25 25 25 127549 119589 6 0 = true := by
  decide +kernel

private theorem partS900k25h25_4 : entry true policyS900k25h25 25 25 119589 102594 6 0 = true := by
  decide +kernel

private theorem partS900k25h25_5 : entry true policyS900k25h25 25 25 102594 72639 6 0 = true := by
  decide +kernel

private theorem partS900k25h25_6 : entry true policyS900k25h25 25 25 72639 39474 6 0 = true := by
  decide +kernel

private theorem partS900k25h25_7 : entry true policyS900k25h25 25 25 39474 0 5 0 = true := by
  decide +kernel

private theorem coverS900k25h25 : Covers true policyS900k25h25 25 25 :=
  ChainAt.cons partS900k25h25_0 (ChainAt.cons partS900k25h25_1 (ChainAt.cons partS900k25h25_2 (ChainAt.cons partS900k25h25_3 (ChainAt.cons partS900k25h25_4 (ChainAt.cons partS900k25h25_5 (ChainAt.cons partS900k25h25_6 (ChainAt.endAt partS900k25h25_7)))))))

theorem rangeS900k25h25 : Section true 900 999 25 25 :=
  section_of (p:=9031) (u:=101493) (P:=67114) coverS900k25h25 tollS900k25h25 gainS900k25h25
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
