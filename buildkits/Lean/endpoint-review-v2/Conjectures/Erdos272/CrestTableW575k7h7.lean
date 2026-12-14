module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 7 to 7. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k7h7 : Mid.Policy := ⟨575, 631, 8, 5, 5622, 87550, false⟩

private theorem gainW575k7h7 : WorstPoint.Gram.checkGain false 7 9113 575 57 = true := by
  decide +kernel

private theorem tollW575k7h7 : WorstPoint.crestToll policyW575k7h7 7 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k7h7_0 : entry false policyW575k7h7 7 7 254000 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverW575k7h7 : Covers false policyW575k7h7 7 7 :=
  ChainAt.endAt partW575k7h7_0

theorem rangeW575k7h7 : Section false 575 631 7 7 :=
  section_of (p:=5622) (u:=87550) (P:=9113) coverW575k7h7 tollW575k7h7 gainW575k7h7
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
