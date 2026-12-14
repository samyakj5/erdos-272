module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 32 to 41. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k32h41 : Mid.Policy := ⟨575, 631, 8, 5, 16946, 116347, false⟩

private theorem gainS575k32h41 : WorstPoint.Gram.checkGain true 32 81797 575 57 = true := by
  decide +kernel

private theorem tollS575k32h41 : WorstPoint.crestToll policyS575k32h41 42 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k32h41_0 : entry true policyS575k32h41 32 41 254000 71659 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS575k32h41_1 : entry true policyS575k32h41 32 41 71659 0 3 0 0 1000000 = true := by
  decide +kernel

private theorem coverS575k32h41 : Covers true policyS575k32h41 32 41 :=
  ChainAt.cons partS575k32h41_0 (ChainAt.endAt partS575k32h41_1)

theorem rangeS575k32h41 : Section true 575 631 32 41 :=
  section_of (p:=16946) (u:=116347) (P:=81797) coverS575k32h41 tollS575k32h41 gainS575k32h41
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
