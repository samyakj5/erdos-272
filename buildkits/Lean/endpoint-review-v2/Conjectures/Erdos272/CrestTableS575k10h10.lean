module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k10h10 : Mid.Policy := ⟨575, 631, 8, 5, 8098, 92580, false⟩

private theorem gainS575k10h10 : WorstPoint.Gram.checkGain true 10 21810 575 57 = true := by
  decide +kernel

private theorem tollS575k10h10 : WorstPoint.crestToll policyS575k10h10 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k10h10_0 : entry true policyS575k10h10 10 10 254000 76116 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS575k10h10_1 : entry true policyS575k10h10 10 10 76116 46120 2 1107077 0 1000000 = true := by
  decide +kernel

private theorem partS575k10h10_2 : entry true policyS575k10h10 10 10 46120 27540 2 862535 0 1000000 = true := by
  decide +kernel

private theorem partS575k10h10_3 : entry true policyS575k10h10 10 10 27540 7843 3 667319 0 1000000 = true := by
  decide +kernel

private theorem partS575k10h10_4 : entry true policyS575k10h10 10 10 7843 0 3 357755 0 1000000 = true := by
  decide +kernel

private theorem coverS575k10h10 : Covers true policyS575k10h10 10 10 :=
  ChainAt.cons partS575k10h10_0 (ChainAt.cons partS575k10h10_1 (ChainAt.cons partS575k10h10_2 (ChainAt.cons partS575k10h10_3 (ChainAt.endAt partS575k10h10_4))))

theorem rangeS575k10h10 : Section true 575 631 10 10 :=
  section_of (p:=8098) (u:=92580) (P:=21810) coverS575k10h10 tollS575k10h10 gainS575k10h10
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
