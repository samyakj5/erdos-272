module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 7 to 8. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k7h8 : Mid.Policy := ⟨575, 631, 8, 5, 7082, 88923, false⟩

private theorem gainS575k7h8 : WorstPoint.Gram.checkGain true 7 12579 575 57 = true := by
  decide +kernel

private theorem tollS575k7h8 : WorstPoint.crestToll policyS575k7h8 9 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k7h8_0 : entry true policyS575k7h8 7 8 254000 17164 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS575k7h8_1 : entry true policyS575k7h8 7 8 17164 10819 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k7h8_2 : entry true policyS575k7h8 7 8 10819 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverS575k7h8 : Covers true policyS575k7h8 7 8 :=
  ChainAt.cons partS575k7h8_0 (ChainAt.cons partS575k7h8_1 (ChainAt.endAt partS575k7h8_2))

theorem rangeS575k7h8 : Section true 575 631 7 8 :=
  section_of (p:=7082) (u:=88923) (P:=12579) coverS575k7h8 tollS575k7h8 gainS575k7h8
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
