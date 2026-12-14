module

public import Conjectures.Erdos272.DawnChain

/-! Refined column bounds for boards 690 to 739, witness sizes 23 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS690k23h26 : Mid.Policy := ⟨690, 739, 8, 5, 11862, 104465, false⟩

private theorem gainS690k23h26 : WorstPoint.Gram.checkGain true 23 59784 690 50 = true := by
  decide +kernel

private theorem tollS690k23h26 : WorstPoint.hitToll policyS690k23h26 27 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS690k23h26_0 : entry true policyS690k23h26 23 26 254000 167553 6 0 0 1000000 = true := by
  decide +kernel

private theorem partS690k23h26_1 : entry true policyS690k23h26 23 26 167553 148683 6 1640530 0 1000000 = true := by
  decide +kernel

private theorem partS690k23h26_2 : entry true policyS690k23h26 23 26 148683 130701 6 1545578 0 1000000 = true := by
  decide +kernel

private theorem partS690k23h26_3 : entry true policyS690k23h26 23 26 130701 112730 5 1449304 0 1000000 = true := by
  decide +kernel

private theorem partS690k23h26_4 : entry true policyS690k23h26 23 26 112730 85933 5 1346212 0 1000000 = true := by
  decide +kernel

private theorem partS690k23h26_5 : entry true policyS690k23h26 23 26 85933 52414 5 1175774 0 1000000 = true := by
  decide +kernel

private theorem partS690k23h26_6 : entry true policyS690k23h26 23 26 52414 11544 5 918966 0 1000000 = true := by
  decide +kernel

private theorem partS690k23h26_7 : entry true policyS690k23h26 23 26 11544 0 2 432974 0 1000000 = true := by
  decide +kernel

private theorem coverS690k23h26 : Covers true policyS690k23h26 23 26 :=
  ChainAt.cons partS690k23h26_0 (ChainAt.cons partS690k23h26_1 (ChainAt.cons partS690k23h26_2 (ChainAt.cons partS690k23h26_3 (ChainAt.cons partS690k23h26_4 (ChainAt.cons partS690k23h26_5 (ChainAt.cons partS690k23h26_6 (ChainAt.endAt partS690k23h26_7)))))))

theorem rangeS690k23h26 : Section true 690 739 23 26 :=
  section_of (p:=11862) (u:=104465) (P:=59784) coverS690k23h26 tollS690k23h26 gainS690k23h26
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnCheck
