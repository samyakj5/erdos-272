module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 9 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k9h9 : Mid.Policy := ⟨575, 631, 8, 5, 7339, 91385, false⟩

private theorem gainS575k9h9 : WorstPoint.Gram.checkGain true 9 18792 575 57 = true := by
  decide +kernel

private theorem tollS575k9h9 : WorstPoint.crestToll policyS575k9h9 10 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k9h9_0 : entry true policyS575k9h9 9 9 254000 44268 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS575k9h9_1 : entry true policyS575k9h9 9 9 44268 26961 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k9h9_2 : entry true policyS575k9h9 9 9 26961 15435 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k9h9_3 : entry true policyS575k9h9 9 9 15435 4338 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k9h9_4 : entry true policyS575k9h9 9 9 4338 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverS575k9h9 : Covers true policyS575k9h9 9 9 :=
  ChainAt.cons partS575k9h9_0 (ChainAt.cons partS575k9h9_1 (ChainAt.cons partS575k9h9_2 (ChainAt.cons partS575k9h9_3 (ChainAt.endAt partS575k9h9_4))))

theorem rangeS575k9h9 : Section true 575 631 9 9 :=
  section_of (p:=7339) (u:=91385) (P:=18792) coverS575k9h9 tollS575k9h9 gainS575k9h9
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
