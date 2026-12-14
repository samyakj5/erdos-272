module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k27h31 : Mid.Policy := ⟨575, 631, 8, 5, 15176, 111251, false⟩

private theorem gainS575k27h31 : WorstPoint.Gram.checkGain true 27 68936 575 57 = true := by
  decide +kernel

private theorem tollS575k27h31 : WorstPoint.crestToll policyS575k27h31 32 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k27h31_0 : entry true policyS575k27h31 27 31 254000 115555 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS575k27h31_1 : entry true policyS575k27h31 27 31 115555 52956 5 0 0 1000000 = true := by
  decide +kernel

private theorem partS575k27h31_2 : entry true policyS575k27h31 27 31 52956 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem coverS575k27h31 : Covers true policyS575k27h31 27 31 :=
  ChainAt.cons partS575k27h31_0 (ChainAt.cons partS575k27h31_1 (ChainAt.endAt partS575k27h31_2))

theorem rangeS575k27h31 : Section true 575 631 27 31 :=
  section_of (p:=15176) (u:=111251) (P:=68936) coverS575k27h31 tollS575k27h31 gainS575k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
