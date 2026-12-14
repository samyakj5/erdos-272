module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k11h11 : Mid.Policy := ⟨690, 739, 8, 5, 7117, 93002, false⟩

private theorem gainS690k11h11 : WorstPoint.Gram.checkGain true 11 25899 690 50 = true := by
  decide +kernel

private theorem tollS690k11h11 : WorstPoint.hitToll policyS690k11h11 12 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k11h11_0 : entry true policyS690k11h11 11 11 254000 76564 1 1 0 1000000 = true := by
  decide +kernel

private theorem partS690k11h11_1 : entry true policyS690k11h11 11 11 76564 45387 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k11h11_2 : entry true policyS690k11h11 11 11 45387 30448 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k11h11_3 : entry true policyS690k11h11 11 11 30448 18011 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k11h11_4 : entry true policyS690k11h11 11 11 18011 4611 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS690k11h11_5 : entry true policyS690k11h11 11 11 4611 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverS690k11h11 : Covers true policyS690k11h11 11 11 :=
  ChainAt.cons partS690k11h11_0 (ChainAt.cons partS690k11h11_1 (ChainAt.cons partS690k11h11_2 (ChainAt.cons partS690k11h11_3 (ChainAt.cons partS690k11h11_4 (ChainAt.endAt partS690k11h11_5)))))

theorem rangeS690k11h11 : Section true 690 739 11 11 :=
  section_of (p:=7117) (u:=93002) (P:=25899) coverS690k11h11 tollS690k11h11 gainS690k11h11
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
