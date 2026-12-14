module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k27h31 : Mid.Policy := ⟨690, 739, 8, 5, 12774, 108103, false⟩

private theorem gainS690k27h31 : WorstPoint.Gram.checkGain true 27 70539 690 50 = true := by
  decide +kernel

private theorem tollS690k27h31 : WorstPoint.hitToll policyS690k27h31 32 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k27h31_0 : entry true policyS690k27h31 27 31 254000 118755 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS690k27h31_1 : entry true policyS690k27h31 27 31 118755 59457 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS690k27h31_2 : entry true policyS690k27h31 27 31 59457 1124 5 0 0 1000000 = true := by
  decide +kernel

private theorem partS690k27h31_3 : entry true policyS690k27h31 27 31 1124 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverS690k27h31 : Covers true policyS690k27h31 27 31 :=
  ChainAt.cons partS690k27h31_0 (ChainAt.cons partS690k27h31_1 (ChainAt.cons partS690k27h31_2 (ChainAt.endAt partS690k27h31_3)))

theorem rangeS690k27h31 : Section true 690 739 27 31 :=
  section_of (p:=12774) (u:=108103) (P:=70539) coverS690k27h31 tollS690k27h31 gainS690k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
