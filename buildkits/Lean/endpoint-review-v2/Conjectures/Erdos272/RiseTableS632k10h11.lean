module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 10 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k10h11 : Mid.Policy := ⟨632, 689, 8, 5, 7821, 92299, false⟩

private theorem gainS632k10h11 : WorstPoint.Gram.checkGain true 10 22561 632 58 = true := by
  decide +kernel

private theorem tollS632k10h11 : WorstPoint.hitToll policyS632k10h11 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k10h11_0 : entry true policyS632k10h11 10 11 254000 92828 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS632k10h11_1 : entry true policyS632k10h11 10 11 92828 63804 2 1221909 0 1000000 = true := by
  decide +kernel

private theorem partS632k10h11_2 : entry true policyS632k10h11 10 11 63804 46099 2 1013581 0 1000000 = true := by
  decide +kernel

private theorem partS632k10h11_3 : entry true policyS632k10h11 10 11 46099 33749 3 862029 0 1000000 = true := by
  decide +kernel

private theorem partS632k10h11_4 : entry true policyS632k10h11 10 11 33749 20841 3 738039 0 1000000 = true := by
  decide +kernel

private theorem partS632k10h11_5 : entry true policyS632k10h11 10 11 20841 6573 3 580659 0 1000000 = true := by
  decide +kernel

private theorem partS632k10h11_6 : entry true policyS632k10h11 10 11 6573 0 3 327499 0 1000000 = true := by
  decide +kernel

private theorem coverS632k10h11 : Covers true policyS632k10h11 10 11 :=
  ChainAt.cons partS632k10h11_0 (ChainAt.cons partS632k10h11_1 (ChainAt.cons partS632k10h11_2 (ChainAt.cons partS632k10h11_3 (ChainAt.cons partS632k10h11_4 (ChainAt.cons partS632k10h11_5 (ChainAt.endAt partS632k10h11_6))))))

theorem rangeS632k10h11 : Section true 632 689 10 11 :=
  section_of (p:=7821) (u:=92299) (P:=22561) coverS632k10h11 tollS632k10h11 gainS632k10h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
