module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k10h10 : Mid.Policy := ⟨690, 739, 8, 5, 6818, 91988, false⟩

private theorem gainS690k10h10 : WorstPoint.Gram.checkGain true 10 22902 690 50 = true := by
  decide +kernel

private theorem tollS690k10h10 : WorstPoint.hitToll policyS690k10h10 11 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k10h10_0 : entry true policyS690k10h10 10 10 254000 48592 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS690k10h10_1 : entry true policyS690k10h10 10 10 48592 23735 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k10h10_2 : entry true policyS690k10h10 10 10 23735 9350 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k10h10_3 : entry true policyS690k10h10 10 10 9350 0 2 999 0 1000000 = true := by
  decide +kernel

private theorem coverS690k10h10 : Covers true policyS690k10h10 10 10 :=
  ChainAt.cons partS690k10h10_0 (ChainAt.cons partS690k10h10_1 (ChainAt.cons partS690k10h10_2 (ChainAt.endAt partS690k10h10_3)))

theorem rangeS690k10h10 : Section true 690 739 10 10 :=
  section_of (p:=6818) (u:=91988) (P:=22902) coverS690k10h10 tollS690k10h10 gainS690k10h10
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
